/-
A block of round kernels at a seam surface integrates to zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OddKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RoundCluster
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumBlocks

/-!
# Round blocks

At a seam surface the relative positions of a block have as coordinates two horizontal components
of the differences to the root and the heights of its points.  A product of round kernels on the
pairs of the block is there the integrand of a seam cluster.  If the incidence matrix of the pairs
is injective this integrates to zero as soon as there is a cycle; otherwise some horizontal
translation is read by no pair and the product is zero.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_roundBlock_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function BVBFV AngularForm Matrix
open QuantisationTheory.BVBFV.SeamCluster
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {E V Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype V] {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)}
  {cls : V → Q} {z : (V → Coord (n + 2)) × E} {v₀ : V}

open Classical in
/-- The points of a block other than its root. -/
abbrev BlockRest (l : Coord (n + 2) →L[ℝ] ℝ) (cls : V → Q) (z : (V → Coord (n + 2)) × E)
    (v₀ : V) : Type _ :=
  ↥((blockSet l cls z v₀).erase (blockRoot cls z v₀))

open Classical in
/-- The row of the incidence matrix of a pair: the first point minus the second, the root not
counted. -/
def pairRow (u v : V) (a : BlockRest l cls z v₀) : ℝ :=
  (if u = a.1 then 1 else 0) - if v = a.1 then 1 else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
open Classical in
/-- A row reads the difference of the two points. -/
theorem sum_pairRow_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (φ : Coord (n + 2) →ₗ[ℝ] W) (d : BlockDifferences l cls z v₀) {u v : V}
    (hu : u ∈ blockSet l cls z v₀) (hv : v ∈ blockSet l cls z v₀) :
    ∑ a, pairRow u v a • φ (d a) = φ (differenceAt d u - differenceAt d v) := by
  have h : ∀ w ∈ blockSet l cls z v₀,
      ∑ a : BlockRest l cls z v₀, (if w = a.1 then (1 : ℝ) else 0) • φ (d a) =
        φ (differenceAt d w) := fun w hw => by
    by_cases hm : w ∈ (blockSet l cls z v₀).erase (blockRoot cls z v₀)
    · rw [differenceAt, dif_pos hm, Finset.sum_eq_single ⟨w, hm⟩]
      · simp
      · exact fun a _ ha => by rw [if_neg fun h => ha (Subtype.ext h.symm), zero_smul]
      · simp
    · rw [differenceAt, dif_neg hm, map_zero]
      exact Finset.sum_eq_zero fun a _ => by
        rw [if_neg fun h : w = a.1 => hm (by rw [h]; exact a.2), zero_smul]
  simp only [pairRow, sub_smul, Finset.sum_sub_distrib, map_sub, h u hu, h v hv]

/-- The coordinates of a block: horizontal components of the differences and heights. -/
abbrev BlockIndex (l : Coord (n + 2) →L[ℝ] ℝ) (cls : V → Q) (z : (V → Coord (n + 2)) × E)
    (v₀ : V) (m : ℕ) : Type _ :=
  (Fin (n + 1) × Fin m) ⊕ ↥(blockSet l cls z v₀)

/-- **The coordinates of a block in horizontal axes.** -/
theorem exists_blockFrame (he : l e = 1) (hv₀ : v₀ ∈ seamSet l z)
    {A : Coord (n + 2) →L[ℝ] Coord N} {ax : Fin (n + 1) → Coord (n + 2)}
    (hax : ∀ i, l (ax i) = 0) (haxA : Orthonormal ℝ fun i => A (ax i)) {m : ℕ}
    (eS : Fin m ≃ BlockRest l cls z v₀) :
    ∃ Θ : LinearMap.range (blockRel l e cls z v₀).toLinearMap ≃L[ℝ]
        (BlockIndex l cls z v₀ m → ℝ),
      (∀ y c a, Θ y (Sum.inl (c, a)) =
        ⟪A (ax c), A ((blockCoords he hv₀ y).2 (eS a))⟫) ∧
      ∀ (y : LinearMap.range (blockRel l e cls z v₀).toLinearMap)
        (w : ↥(blockSet l cls z v₀)), Θ y (Sum.inr w) = l (y.1.1 w.1) := by
  classical
  have hl : l ≠ 0 := fun h => by simp [h] at he
  set C := blockCoords (cls := cls) he hv₀
  let T : LinearMap.range (blockRel l e cls z v₀).toLinearMap →ₗ[ℝ]
      (BlockIndex l cls z v₀ m → ℝ) :=
    { toFun := fun y => Sum.elim (fun p => ⟪A (ax p.1), A ((C y).2 (eS p.2))⟫)
        fun w => l (y.1.1 w.1)
      map_add' := fun y y' => funext fun k => by rcases k with p | w <;> simp [inner_add_right]
      map_smul' := fun r y => funext fun k => by rcases k with p | w <;> simp [inner_smul_right] }
  have hinj : Injective T := (injective_iff_map_eq_zero T).2 fun y hy => by
    have hh : ∀ w ∈ blockSet l cls z v₀, l (y.1.1 w) = 0 := fun w hw =>
      congrFun hy (Sum.inr ⟨w, hw⟩)
    have hroot : (C y).1 = 0 := by
      have h := hh _ (blockRoot_mem_blockSet hv₀)
      rw [apply_eq_blockCoords he hv₀ y (blockRoot_mem_blockSet hv₀)] at h
      simpa [differenceAt, he, C] using h
    have hd : ∀ a, (C y).2 a = 0 := fun a => by
      have hla : l ((C y).2 a) = 0 := by
        have h := hh _ (Finset.mem_erase.1 a.2).2
        rw [apply_eq_blockCoords he hv₀ y (Finset.mem_erase.1 a.2).2, differenceAt,
          dif_pos a.2] at h
        simpa [hroot, he, C] using h
      obtain ⟨a', rfl⟩ := eS.surjective a
      rw [sum_axis_of_horizontal hl hax haxA hla]
      exact Finset.sum_eq_zero fun c _ => by
        rw [show ⟪A (ax c), A ((C y).2 (eS a'))⟫ = 0 from congrFun hy (Sum.inl (c, a')), zero_smul]
    exact C.map_eq_zero_iff.1 (Prod.ext hroot (funext hd))
  have hdim : finrank ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap) =
      finrank ℝ (BlockIndex l cls z v₀ m → ℝ) := by
    have hm : m = (blockSet l cls z v₀).card - 1 := by
      rw [← Fintype.card_fin m, Fintype.card_congr eS, Fintype.card_coe,
        Finset.card_erase_of_mem (blockRoot_mem_blockSet hv₀)]
    have hpos : 1 ≤ (blockSet l cls z v₀).card :=
      Finset.card_pos.2 ⟨_, blockRoot_mem_blockSet hv₀⟩
    rw [C.finrank_eq, finrank_prod, finrank_pi_fintype, finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (blockRoot_mem_blockSet hv₀),
      finrank_euclideanSpace_fin, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, ← hm, smul_eq_mul]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hpos
    rw [hm', show m = m' by omega]
    ring
  exact ⟨(LinearMap.linearEquivOfInjective T hinj hdim).toContinuousLinearEquiv,
    fun y c a => rfl, fun y w => rfl⟩

section Edge

variable {m k : ℕ} {H : Type*} [Fintype H] [DecidableEq H] {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A round kernel on a pair is the round two-form in the coordinates of a cluster. -/
theorem roundKernel_eq_clusterTerm {A : Coord (1 + 2) →L[ℝ] Coord N}
    {l : Coord (1 + 2) →L[ℝ] ℝ} {ax : Fin 2 → Coord (1 + 2)} {F : PairKernel 1 N}
    (B : Matrix (Fin (m + k)) (Fin m) ℝ) (pu pv : Fin (m + k) → H)
    (τ : Fin (m + k) → ℝ × ℝ → ℝ) (τ' : Fin (m + k) → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (i : Fin (m + k)) (Θ : Y ≃L[ℝ] (ClusterIndex m H → ℝ)) (p : Y →L[ℝ] PairSpace 1) {c : ℝ}
    (hround : ∀ (q : PairSpace 1) (β : Fin (1 + 1) → PairSpace 1) (a b : Fin (1 + 1)),
      (a : ℕ) = 0 → (b : ℕ) = 1 →
        F q (fun r => (0, β r)) =
          c / √(∑ r, roundVector A l (ax 0) (ax 1) (τ i) q r ^ 2) ^ 3 *
            Matrix.det (Matrix.of ![roundVector A l (ax 0) (ax 1) (τ i) q,
              ![⟪A (ax 0), A (β a).1⟫, ⟪A (ax 1), A (β a).1⟫,
                τ' i (l q.1 + q.2, q.2) (l (β a).1 + (β a).2, (β a).2)],
              ![⟪A (ax 0), A (β b).1⟫, ⟪A (ax 1), A (β b).1⟫,
                τ' i (l q.1 + q.2, q.2) (l (β b).1 + (β b).2, (β b).2)]]))
    (hhor : ∀ (r : Fin 2) y, ⟪A (ax r), A (p y).1⟫ = (B *ᵥ horizontalPart r (Θ y)) i)
    (hnor : ∀ y, (l (p y).1 + (p y).2, (p y).2) =
      (heightPart (Θ y) (pu i), heightPart (Θ y) (pv i))) (y : Y) :
    (F (p y)).compContinuousLinearMap ((0 : Y →L[ℝ] NormalMotions 1 N).prod p) =
      ((c * (clusterLength B pu pv τ (Θ y) i)⁻¹ ^ 3) •
        pairSumForm (clusterTerms B pu pv τ τ' (Θ y) i)).compContinuousLinearMap
          (Θ : Y →L[ℝ] ClusterIndex m H → ℝ) := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  show F (p y) (fun r => (0, p (w r))) = c * (clusterLength B pu pv τ (Θ y) i)⁻¹ ^ 3 *
    pairSumForm (clusterTerms B pu pv τ τ' (Θ y) i) fun r => Θ (w r)
  rw [hround _ _ 0 1 rfl rfl, clusterTerms, pairSumForm_roundTerms]
  simp only [roundVector, hhor, hnor, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, horizontalRow_dotProduct, normalRows,
    normalRow_dotProduct, clusterLength, edgeLength, clusterVector, normalFunctions]
  rw [div_eq_mul_inv, ← inv_pow]

end Edge

variable [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- **Round blocks integrate to zero.**  The integrand is the product of round kernels on the
pairs `(u j, v j)` of a block, on motions equal to zero, of top degree and with no fewer pairs than
points. -/
theorem integral_roundBlock_eq_zero (he : l e = 1) (cls : V → Q)
    (z : (V → Coord (n + 2)) × E) {v₀ : V} (hv₀ : v₀ ∈ seamSet l z) (hn : n = 1)
    {A : Coord (n + 2) →L[ℝ] Coord N} (hA : A ∈ immersive)
    (ν₁ : Measure (LinearMap.range (blockRel l e cls z v₀).toLinearMap)) [ν₁.IsAddHaarMeasure]
    (b₁ : Basis (Fin d) ℝ (LinearMap.range (blockRel l e cls z v₀).toLinearMap))
    {J : Type} (L : List J) (u v : J → V)
    (hL : ∀ j ∈ L, u j ∈ blockSet l cls z v₀ ∧ v j ∈ blockSet l cls z v₀ ∧ u j ≠ v j)
    (hloop : (blockSet l cls z v₀).card ≤ L.length) (hdeg : L.length * (n + 1) = d)
    (F : J → PairKernel n N) (hF : ∀ j ∈ L, IsRoundKernel A l (F j))
    (hint : Integrable (fun y => wedgeValue (L.map fun j => (⟨n + 1,
      (F j (seamPairMap l (u j) (v j) y.1)).compContinuousLinearMap
        ((0 : _ →L[ℝ] NormalMotions n N).prod ((seamPairMap l (u j) (v j)).comp
          (LinearMap.range (blockRel l e cls z v₀).toLinearMap).subtypeL))⟩ :
        HomForm (LinearMap.range (blockRel l e cls z v₀).toLinearMap))) b₁) ν₁) :
    ∫ y, wedgeValue (L.map fun j => (⟨n + 1,
      (F j (seamPairMap l (u j) (v j) y.1)).compContinuousLinearMap
        ((0 : _ →L[ℝ] NormalMotions n N).prod ((seamPairMap l (u j) (v j)).comp
          (LinearMap.range (blockRel l e cls z v₀).toLinearMap).subtypeL))⟩ :
        HomForm (LinearMap.range (blockRel l e cls z v₀).toLinearMap))) b₁ ∂ν₁ = 0 := by
  classical
  subst hn
  have hl : l ≠ 0 := fun h => by simp [h] at he
  obtain ⟨ax, hax, haxA⟩ := exists_horizontal_axes hA hl
  set m := Fintype.card (BlockRest l cls z v₀)
  let eS : Fin m ≃ BlockRest l cls z v₀ := (Fintype.equivFin _).symm
  obtain ⟨Θ, hΘ₁, hΘ₂⟩ := exists_blockFrame (cls := cls) he hv₀ hax haxA eS
  have hm : m + 1 = (blockSet l cls z v₀).card := by
    have hpos : 0 < (blockSet l cls z v₀).card :=
      Finset.card_pos.2 ⟨_, blockRoot_mem_blockSet hv₀⟩
    rw [show m = Fintype.card (BlockRest l cls z v₀) from rfl, Fintype.card_coe,
      Finset.card_erase_of_mem (blockRoot_mem_blockSet hv₀)]
    omega
  obtain ⟨l', hℓ, hl'⟩ : ∃ l', L.length = m + l' ∧ 0 < l' :=
    ⟨L.length - m, by omega, by omega⟩
  let edge : Fin (m + l') → J := fun i => L.get (Fin.cast hℓ.symm i)
  have hLe : L = List.ofFn edge := by
    refine List.ext_getElem (by simp [hℓ]) fun i h₁ h₂ => ?_
    simp [edge]
  have hedge : ∀ i, u (edge i) ∈ blockSet l cls z v₀ ∧ v (edge i) ∈ blockSet l cls z v₀ ∧
      u (edge i) ≠ v (edge i) := fun i => hL _ (List.get_mem _ _)
  choose c τ τ' hτ hround using fun i => hF (edge i) (List.get_mem _ _) rfl (ax 0) (ax 1) (hax 0)
    (hax 1) (haxA.norm_eq_one 0) (haxA.norm_eq_one 1) (haxA.2 (by decide))
  -- the data of the cluster
  let H := ↥(blockSet l cls z v₀)
  let pu : Fin (m + l') → H := fun i => ⟨u (edge i), (hedge i).1⟩
  let pv : Fin (m + l') → H := fun i => ⟨v (edge i), (hedge i).2.1⟩
  let B : Matrix (Fin (m + l')) (Fin m) ℝ := fun i a => pairRow (u (edge i)) (v (edge i)) (eS a)
  let Θ' : LinearMap.range (blockRel l e cls z v₀).toLinearMap ≃L[ℝ] (ClusterIndex m H → ℝ) := Θ
  have hhor : ∀ (k : Fin 2) i (y : LinearMap.range (blockRel l e cls z v₀).toLinearMap),
      ⟪A (ax k), A (y.1.1 (u (edge i)) - y.1.1 (v (edge i)))⟫ =
        (B *ᵥ horizontalPart k (Θ' y)) i := fun k i y => by
    obtain ⟨hu, hv, -⟩ := hedge i
    rw [apply_eq_blockCoords he hv₀ y hu, apply_eq_blockCoords he hv₀ y hv,
      add_sub_add_right_eq_sub]
    refine Eq.trans (sum_pairRow_smul ((innerSL ℝ (A (ax k))).comp A).toLinearMap
      (blockCoords he hv₀ y).2 hu hv).symm ?_
    rw [← Equiv.sum_comp eS]
    exact Finset.sum_congr rfl fun a _ => by
      show pairRow _ _ (eS a) * ⟪A (ax k), A ((blockCoords he hv₀ y).2 (eS a))⟫ = _
      rw [← hΘ₁ y k a]
      rfl
  have hnor : ∀ i (y : LinearMap.range (blockRel l e cls z v₀).toLinearMap),
      (l (y.1.1 (u (edge i)) - y.1.1 (v (edge i))) + l (y.1.1 (v (edge i))),
        l (y.1.1 (v (edge i)))) = (heightPart (Θ' y) (pu i), heightPart (Θ' y) (pv i)) :=
      fun i y => by
    show _ = (Θ y (Sum.inr (pu i)), Θ y (Sum.inr (pv i)))
    rw [hΘ₂, hΘ₂, map_sub, sub_add_cancel]
  by_cases hB : Injective B.mulVec
  swap
  · -- a translation which no pair reads
    obtain ⟨w, hw, hw0⟩ : ∃ w, B *ᵥ w = 0 ∧ w ≠ 0 := by
      by_contra! h
      exact hB ((injective_iff_map_eq_zero B.mulVecLin).2 fun x hx => h x hx)
    obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := Function.ne_iff.1 hw0
    let x₀ : ClusterIndex m H → ℝ := Sum.elim (fun p => if p.1 = 0 then w p.2 else 0) 0
    let y₀ : LinearMap.range (blockRel l e cls z v₀).toLinearMap := Θ'.symm x₀
    have hx₀ : Θ' y₀ = x₀ := Θ'.apply_symm_apply x₀
    let φ : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ] ℝ := (w a)⁻¹ •
      (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ClusterIndex m H => ℝ) (Sum.inl ((0 : Fin 2), a))).comp
      (Θ' : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ] ClusterIndex m H → ℝ)
    have hφ : φ y₀ = 1 := by simp [φ, hx₀, x₀, ha]
    have hp : ∀ i, seamPairMap l (u (edge i)) (v (edge i)) y₀.1 = 0 := fun i => by
      have hh : ∀ k : Fin 2, (B *ᵥ horizontalPart k (Θ' y₀)) i = 0 := fun k => by
        rw [hx₀]
        fin_cases k
        · exact congrFun hw i
        · simp [horizontalPart, x₀, Matrix.mulVec, dotProduct]
      have hn := hnor i y₀
      simp only [hx₀, heightPart, x₀, Sum.elim_inr, Pi.zero_apply, Prod.mk.injEq] at hn
      have hhl : l (y₀.1.1 (u (edge i)) - y₀.1.1 (v (edge i))) = 0 := by linarith [hn.1, hn.2]
      refine Prod.ext ?_ hn.2
      show y₀.1.1 (u (edge i)) - y₀.1.1 (v (edge i)) = 0
      rw [sum_axis_of_horizontal hl hax haxA hhl]
      exact Finset.sum_eq_zero fun k _ => by rw [hhor, hh, zero_smul]
    let π : LinearMap.range (blockRel l e cls z v₀).toLinearMap →L[ℝ]
        LinearMap.range (blockRel l e cls z v₀).toLinearMap :=
      ContinuousLinearMap.id ℝ _ - φ.smulRight y₀
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y =>
      wedgeValue_eq_zero_of_kills b₁ π (y := y₀) (fun h => by simp [h] at hφ)
        (by simp [π, hφ]) _ ?_)
    rw [List.map_map]
    refine List.map_congr_left fun j hj => congrArg (Sigma.mk (1 + 1))
      (ContinuousAlternatingMap.ext fun w => ?_)
    obtain ⟨i, rfl⟩ : ∃ i, edge i = j := List.mem_ofFn.1 (hLe ▸ hj)
    show F (edge i) _ _ = F (edge i) _ _
    refine congrArg _ (funext fun k => Prod.ext rfl ?_)
    show seamPairMap l (u (edge i)) (v (edge i))
      (π (w k)).1 = seamPairMap l (u (edge i)) (v (edge i)) (w k).1
    simp [π, hp i]
  refine integral_clusterForms_eq_zero B pu pv τ τ' hB (fun i => ?_) hl' hτ c Θ' b₁ _
    (fun y => ?_) hint
  · obtain ⟨hu, hv, huv⟩ := hedge i
    by_cases hur : u (edge i) = blockRoot cls z v₀
    · refine ⟨eS.symm ⟨v (edge i), Finset.mem_erase.2 ⟨fun h => huv (hur.trans h.symm), hv⟩⟩, ?_⟩
      simp [B, pairRow, huv]
    · refine ⟨eS.symm ⟨u (edge i), Finset.mem_erase.2 ⟨hur, hu⟩⟩, ?_⟩
      simp [B, pairRow, Ne.symm huv]
  · rw [show L.map _ = (List.ofFn edge).map _ from congrArg _ hLe, List.map_ofFn, List.map_map,
      List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => congrArg (Sigma.mk 2) ?_
    let pe := (seamPairMap l (u (edge i)) (v (edge i))).comp
      (LinearMap.range (blockRel l e cls z v₀).toLinearMap).subtypeL
    have h1 : ∀ (r : Fin 2) y', ⟪A (ax r), A (pe y').1⟫ = (B *ᵥ horizontalPart r (Θ' y')) i :=
      fun r y' => hhor r i y'
    have h2 : ∀ y', (l (pe y').1 + (pe y').2, (pe y').2) =
        (heightPart (Θ' y') (pu i), heightPart (Θ' y') (pv i)) := fun y' => hnor i y'
    have h3 := roundKernel_eq_clusterTerm (c := c i) B pu pv τ τ' i Θ' pe (hround i) h1 h2 y
    exact h3

end QuantisationTheory.BVBFV.ClusterLimit

end
