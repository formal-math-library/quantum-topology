/-
A cube model over two elements bounds homology by reduced Khovanov homology, without gradings.
-/
import Canon.Lemmas.Dowlin.FilteredRank
import Canon.Lemmas.Dowlin.ModelPage
import Canon.Lemmas.TopologicalTheories.KH.Endgame.Page
import Canon.Lemmas.TopologicalTheories.KH.Endgame.Vertex
import Canon.Lemmas.Khovanov.ReducedRank

/-!
# The bound of a cube model over two elements

Modulo a marked variable the vertices of a cube model cancel to a differential on the reduced
states which raises the height, and whose entries of height one are Khovanov's or lower the
quantum degree.  Ordered by height and then by falling quantum degree, its rank is at least that
of Khovanov's differential, so its homology is at most reduced Khovanov homology over two
elements; the other variables at most double this each.

## Main results

* `FarTopology.KH.CubeModel.exists_stateMatrix`: the differential on the reduced states.
* `FarTopology.KH.CubeModel.finrank_freeMap_le`: the bound modulo the marked variable.
* `FarTopology.KH.CubeModel.finrank_constant_le`: the bound with every variable put to zero.
-/

open MvPolynomial Finset Function Matrix KhovanovB KhovanovB.CubeCommutes
open scoped DirectSum

namespace FarTopology.KH

/-- The homology of an endomorphism of a finite-dimensional space, by ranks. -/
theorem finrank_homology_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (d : V →ₗ[K] V) (hd : ∀ v, d (d v) = 0) :
    Module.finrank K (Homology d) + 2 * Module.finrank K (LinearMap.range d) =
      Module.finrank K V := by
  have hle : LinearMap.range d ≤ LinearMap.ker d := by
    rintro _ ⟨v, rfl⟩
    exact hd v
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have h2 := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have h3 := d.finrank_range_add_finrank_ker
  have h4 : Module.finrank K (Homology d) + Module.finrank K (LinearMap.range d) =
      Module.finrank K (LinearMap.ker d) := by
    rw [← h2]
    exact h1
  omega

/-- The quantum degree from the number of circles and of labels `x`. -/
theorem qDegree_eq {D : Diagram.PD} (x : EnhancedState D) :
    x.qDegree = (Fintype.card (D.Circle x.state) : ℤ) -
      2 * ((∑ C, (x.label C).toNat : ℕ) : ℤ) + x.height := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _))
    (fun C => x.label C = true)
  have htrue : ∑ C, (x.label C).toNat = (Finset.univ.filter fun C => x.label C = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun C _ => by cases x.label C <;> rfl
  simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
  unfold EnhancedState.qDegree
  omega

/-- A unit vector of the families over the states is one of the reduced states. -/
theorem single_reducedState {D : Diagram.PD} {p : D.Edge} [DecidableEq (ReducedState D p)]
    [∀ s : D.State, DecidableEq {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false}]
    [DecidableEq D.State] {R : Type*} [Zero R] [One R] (x : ReducedState D p) (s : D.State)
    (ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false}) :
    (Pi.single x.1.state (Pi.single ⟨x.1.label, x.2⟩ 1) :
      ∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → R) s ℓ =
      (Pi.single x 1 : ReducedState D p → R) ⟨⟨s, ℓ.1⟩, ℓ.2⟩ := by
  rcases eq_or_ne (⟨⟨s, ℓ.1⟩, ℓ.2⟩ : ReducedState D p) x with h | h
  · subst h
    exact ((congrFun (Pi.single_eq_same s _) ℓ).trans (Pi.single_eq_same ℓ (1 : R))).trans
      (Pi.single_eq_same (M := fun _ : ReducedState D p => R)
        (⟨⟨s, ℓ.1⟩, ℓ.2⟩ : ReducedState D p) (1 : R)).symm
  · refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ : ReducedState D p => R) h (1 : R)).symm
    obtain ⟨⟨s₀, ℓ₀⟩, h₀⟩ := x
    rcases eq_or_ne s s₀ with rfl | hs
    · refine (congrFun (Pi.single_eq_same s _) ℓ).trans (Pi.single_eq_of_ne (fun e => h ?_) _)
      subst e
      rfl
    · exact congrFun (Pi.single_eq_of_ne
        (M := fun s : D.State => {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → R) hs _) ℓ

namespace CubeModel

open Dowlin (labelExp monomial_labelExp)

variable {D : Diagram.PD} {ι σ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
  (M : CubeModel D ι σ) (i : ι) {p : D.Edge}

/-- **The cancelled complex** of a model modulo the marked variable. -/
theorem exists_cancelled (hp : M.arcs (X i) = X p) :
    ∃ (Ψ : ∀ s, LinearMap.ker (M.killedBlock i s s) →ₗ[ZMod 2]
        ({ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2))
      (δ : (∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2)
        →ₗ[ZMod 2] ∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2),
      (∀ s, Surjective (Ψ s)) ∧
      (∀ s (v : LinearMap.ker (M.killedBlock i s s)) (r : MvPolynomial ι (ZMod 2)),
        v.1.1 - r • M.gen s ∈
            LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s →
          Ψ s v = circleCoeff s p (M.arcs r)) ∧
      (∀ e, δ (δ e) = 0) ∧
      (∀ s t : D.State, (univ.filter fun c => t c = true).card ≤
        (univ.filter fun c => s c = true).card → ∀ e, δ (Pi.single s e) t = 0) ∧
      (∀ s t : D.State, (univ.filter fun c => t c = true).card =
        (univ.filter fun c => s c = true).card + 1 → ∀ z : LinearMap.ker (M.killedBlock i s s),
          ∃ h : M.killedBlock i s t z ∈ LinearMap.ker (M.killedBlock i t t),
            δ (Pi.single s (Ψ s z)) t = Ψ t ⟨M.killedBlock i s t z, h⟩) ∧
      Nonempty (Homology (freeMap M.matrix {i}) ≃ₗ[ZMod 2] Homology δ) := by
  classical
  let ht : D.State → ℕ := fun s => (univ.filter fun c => s c = true).card
  let d := M.killedBlock i
  obtain ⟨Ψ, hsurj, hker, hval⟩ := M.exists_vertexHomology i hp
  -- the vectors as families over the states
  let e : freeVectors (ZMod 2) σ {i} ≃ₗ[ZMod 2]
      (∀ s, freeVectors (ZMod 2) {x // M.vertex x = s} {i}) :=
    { toFun := fun v s => ⟨fun x => v.1 x.1, fun x => v.2 x.1⟩
      invFun := fun w => ⟨fun y => (w (M.vertex y)).1 ⟨y, rfl⟩, fun y => (w _).2 _⟩
      left_inv := fun v => rfl
      right_inv := fun w => funext fun s => Subtype.ext (funext fun ⟨y, hy⟩ => by subst hy; rfl)
      map_add' := fun v w => rfl
      map_smul' := fun a v => rfl }
  have he : ∀ v, e (freeMap M.matrix {i} v) = blockMap d (e v) := fun v => by
    refine funext fun t => Subtype.ext (funext fun y => ?_)
    rw [blockMap_apply, Submodule.coe_sum, Finset.sum_apply]
    show ∑ x, v.1 x * killHom {i} (M.matrix x y.1) = _
    rw [← Fintype.sum_fiberwise M.vertex]
    rfl
  have hD : ∀ w, blockMap d (blockMap d w) = 0 := fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← he, ← he, freeMap_freeMap M.matrix_mul_self, map_zero]
  have hnle : ∀ s t, ¬ s ≤ t → d s t = 0 := fun s t h => LinearMap.ext fun v => Subtype.ext (by
    rw [coe_killedBlock, M.block_eq_zero h, Matrix.map_zero _ (map_zero _), vecMul_zero]
    rfl)
  have hup : ∀ s t, s ≠ t → ¬ ht s < ht t → d s t = 0 := fun s t hne hlt => by
    refine hnle s t fun hle => hlt (Finset.card_lt_card ?_)
    refine ⟨fun c hc => mem_filter.2 ⟨mem_univ c, hle c (mem_filter.1 hc).2⟩, fun hsub => hne ?_⟩
    refine le_antisymm hle fun c hc => ?_
    exact (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ c, hc⟩))).2
  obtain ⟨δ, hδ2, hlow, hfirst, ⟨eH⟩⟩ :=
    exists_reduced_differential ht d hup hD Ψ hsurj hker
  obtain ⟨e₁⟩ := nonempty_homology_congr e he
  exact ⟨Ψ, δ, hsurj, hval, hδ2, hlow, hfirst, ⟨e₁.trans eH⟩⟩

/-- **The entries of height one** of the cancelled complex: Khovanov's, or to lower quantum
degree. -/
theorem cancelled_entry
    (Ψ : ∀ s, LinearMap.ker (M.killedBlock i s s) →ₗ[ZMod 2]
      ({ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2))
    (hsurj : ∀ s, Surjective (Ψ s))
    (hval : ∀ s (v : LinearMap.ker (M.killedBlock i s s)) (r : MvPolynomial ι (ZMod 2)),
      v.1.1 - r • M.gen s ∈
          LinearMap.range (M.block s s).vecMulLinear ⊔ M.markedRange i s →
        Ψ s v = circleCoeff s p (M.arcs r))
    (δ : (∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2)
      →ₗ[ZMod 2] ∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2)
    (hfirst : ∀ s t : D.State, (univ.filter fun c => t c = true).card =
      (univ.filter fun c => s c = true).card + 1 → ∀ z : LinearMap.ker (M.killedBlock i s s),
        ∃ h : M.killedBlock i s t z ∈ LinearMap.ker (M.killedBlock i t t),
          δ (Pi.single s (Ψ s z)) t = Ψ t ⟨M.killedBlock i s t z, h⟩)
    {s t : D.State} (hst : (univ.filter fun c => t c = true).card =
      (univ.filter fun c => s c = true).card + 1)
    (ℓ : D.Circle s → Bool) (hℓ : ℓ (D.circleOf s p) = false)
    (ℓ' : D.Circle t → Bool) (hℓ' : ℓ' (D.circleOf t p) = false) :
    ((⟨s, ℓ⟩ : EnhancedState D).qDegree < (⟨t, ℓ'⟩ : EnhancedState D).qDegree →
      δ (Pi.single s (Pi.single ⟨ℓ, hℓ⟩ 1)) t ⟨ℓ', hℓ'⟩ = 0) ∧
    ((⟨t, ℓ'⟩ : EnhancedState D).qDegree = (⟨s, ℓ⟩ : EnhancedState D).qDegree →
      δ (Pi.single s (Pi.single ⟨ℓ, hℓ⟩ 1)) t ⟨ℓ', hℓ'⟩ =
        (incidence D ⟨s, ℓ⟩ ⟨t, ℓ'⟩ : ZMod 2)) := by
  classical
  have hheight : ∀ x : EnhancedState D,
      x.height = ((univ.filter fun c => x.state c = true).card : ℤ) := fun x => rfl
  by_cases hle : s ≤ t
  · obtain ⟨c, hc, rfl⟩ := (Dowlin.CubeModel.eq_or_update_of_le hle).2 hst
    have hMS := mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
      s _ c hc rfl
    obtain ⟨z, hz, hstd⟩ := M.exists_edgeElement s c hc
    -- the monomial of the label through the first slot of the crossing
    obtain ⟨e₀, he₀⟩ := (D.circleOf_surjective s).hasRightInverse
    let sec := Function.update e₀ (D.circleOf s (D.edgeOf (c, 0))) (D.edgeOf (c, 0))
    have hsec : ∀ a, D.circleOf s (sec a) = a := fun a => by
      rcases eq_or_ne a (D.circleOf s (D.edgeOf (c, 0))) with rfl | ha
      · simp [sec]
      · simpa [sec, Function.update_of_ne ha] using he₀ a
    obtain ⟨r, hr⟩ := M.arcs_surjective (∏ a, X (sec a) ^ (ℓ a).toNat)
    have hcyc : M.killedBlock i s s (M.killVector i s (r • M.gen s)) = 0 := by
      refine Subtype.ext (funext fun w => ?_)
      rw [coe_killedBlock]
      refine (RingHom.map_vecMul (killHom {i}) (M.block s s) (r • M.gen s) w).symm.trans ?_
      rw [smul_vecMul, M.gen_vecMul, smul_zero, Pi.zero_apply, map_zero]
      rfl
    let v : LinearMap.ker (M.killedBlock i s s) := ⟨M.killVector i s (r • M.gen s), hcyc⟩
    have hv : Ψ s v = Pi.single ⟨ℓ, hℓ⟩ 1 := by
      rw [hval s v r (Submodule.mem_sup_right (M.killVector_sub_mem i s (r • M.gen s)))]
      funext ℓ₂
      rw [circleCoeff_apply, hr, map_prod]
      have hmon : ∏ a, rename (D.circleOf s) (X (sec a) ^ (ℓ a).toNat) =
          (monomial (labelExp ℓ) 1 : MvPolynomial (D.Circle s) (ZMod 2)) := by
        rw [monomial_labelExp]
        exact Finset.prod_congr rfl fun a _ => by rw [map_pow, rename_X, hsec]
      rw [hmon, coeff_monomial, Pi.single_apply]
      refine if_congr ⟨fun h => Subtype.ext (Dowlin.labelExp_injective h).symm,
        fun h => by rw [h]⟩ rfl rfl
    obtain ⟨hmem, hδt⟩ := hfirst s _ hst v
    rw [← hv, hδt, M.killedBlock_killVector i hz (Ψ _) (hval _) r v.1
      (M.killVector_sub_mem i s (r • M.gen s)) hmem, hr, circleCoeff_apply]
    obtain ⟨hlt, heq⟩ := hstd.coeff_monomial_mul hMS (D.circleOf_surjective _) hsec
      (fun _ => Function.update_self ..) ℓ ℓ'
    rw [incidence_update_cast s c hc ℓ ℓ', qDegree_eq, qDegree_eq]
    simp only [hheight, hst, Nat.cast_add, Nat.cast_one]
    rcases PlanarCube.card_circle_update D.isPlanar s c hc with ⟨hne, hcard⟩ | ⟨heq', hcard⟩
    · rw [if_neg hne] at hlt heq
      exact ⟨fun h => hlt (by omega), fun h => heq (by omega)⟩
    · rw [if_pos heq'] at hlt heq
      exact ⟨fun h => hlt (by omega), fun h => heq (by omega)⟩
  · obtain ⟨z, hz⟩ := hsurj s (Pi.single ⟨ℓ, hℓ⟩ 1)
    obtain ⟨hmem, hδt⟩ := hfirst s t hst z
    rw [← hz, hδt, incidence_eq_zero (x := ⟨s, ℓ⟩) (y := ⟨t, ℓ'⟩) hle, Int.cast_zero]
    have h0 : (⟨M.killedBlock i s t z.1, hmem⟩ : LinearMap.ker (M.killedBlock i t t)) = 0 := by
      refine Subtype.ext (Subtype.ext (_root_.funext fun y => ?_))
      show (z.1.1 ᵥ* (M.block s t).map (killHom {i})) y = 0
      rw [M.block_eq_zero hle, Matrix.map_zero _ (map_zero _), vecMul_zero, Pi.zero_apply]
    rw [h0, map_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The differential on the reduced states**: it raises the height, and by one with Khovanov's
entries or to lower quantum degree. -/
theorem exists_stateMatrix (hp : M.arcs (X i) = X p) :
    ∃ A : Matrix (ReducedState D p) (ReducedState D p) (ZMod 2),
      (∀ v, A.vecMulLinear (A.vecMulLinear v) = 0) ∧
      (∀ x y, y.1.height ≤ x.1.height → A x y = 0) ∧
      (∀ x y, y.1.height = x.1.height + 1 →
        (x.1.qDegree < y.1.qDegree → A x y = 0) ∧
          (y.1.qDegree = x.1.qDegree → A x y = (incidence D x.1 y.1 : ZMod 2))) ∧
      Nonempty (Homology (freeMap M.matrix {i}) ≃ₗ[ZMod 2] Homology A.vecMulLinear) := by
  classical
  let ht : D.State → ℕ := fun s => (univ.filter fun c => s c = true).card
  obtain ⟨Ψ, δ, hsurj, hval, hδ2, hlow, hfirst, ⟨e₁⟩⟩ := M.exists_cancelled i hp
  let L : (∀ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s p) = false} → ZMod 2)
      ≃ₗ[ZMod 2] (ReducedState D p → ZMod 2) :=
    { toFun := fun v x => v x.1.state ⟨x.1.label, x.2⟩
      invFun := fun f s ℓ => f ⟨⟨s, ℓ.1⟩, ℓ.2⟩
      left_inv := fun v => rfl
      right_inv := fun f => rfl
      map_add' := fun v w => rfl
      map_smul' := fun a v => rfl }
  let δ' : (ReducedState D p → ZMod 2) →ₗ[ZMod 2] (ReducedState D p → ZMod 2) :=
    L.toLinearMap ∘ₗ δ ∘ₗ L.symm.toLinearMap
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (ReducedState D p) (ReducedState D p) (ZMod 2),
      ∀ x y, A x y = δ' (Pi.single x 1) y :=
    ⟨Matrix.of fun x y => δ' (Pi.single x 1) y, fun _ _ => rfl⟩
  have hA : A.vecMulLinear = δ' := LinearMap.pi_ext' fun x => LinearMap.ext_ring (by
    funext y
    simp [Matrix.vecMul, dotProduct, Pi.single_apply, hAdef])
  have hsingle : ∀ x : ReducedState D p,
      L.symm (Pi.single x 1) = Pi.single x.1.state (Pi.single ⟨x.1.label, x.2⟩ 1) := fun x =>
      funext fun s => funext fun ℓ => (single_reducedState x s ℓ).symm
  have hAδ : ∀ x y, A x y = δ (Pi.single x.1.state (Pi.single ⟨x.1.label, x.2⟩ 1)) y.1.state
      ⟨y.1.label, y.2⟩ := fun x y => by
    rw [hAdef]
    show δ (L.symm (Pi.single x 1)) y.1.state ⟨y.1.label, y.2⟩ = _
    rw [hsingle]
  have hheight : ∀ x : EnhancedState D, x.height = (ht x.state : ℤ) := fun x => rfl
  refine ⟨A, fun v => ?_, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
  · rw [hA]
    show L (δ (L.symm (L (δ (L.symm v))))) = 0
    rw [L.symm_apply_apply, hδ2, map_zero]
  · rw [hheight, hheight, Nat.cast_le] at hxy
    rw [hAδ, hlow _ _ hxy]
    rfl
  · rw [hAδ]
    obtain ⟨⟨s, ℓ⟩, hℓ⟩ := x
    obtain ⟨⟨t, ℓ'⟩, hℓ'⟩ := y
    rw [hheight, hheight] at hxy
    have hst : ht t = ht s + 1 := by exact_mod_cast hxy
    exact M.cancelled_entry i Ψ hsurj hval δ hfirst hst ℓ hℓ ℓ' hℓ'
  · obtain ⟨e₂⟩ := nonempty_homology_congr (d := δ) (d' := δ') L fun v => by
      show L (δ v) = L (δ (L.symm (L v)))
      rw [L.symm_apply_apply]
    rw [hA]
    exact ⟨e₁.trans e₂⟩

/-- **The bound modulo the marked variable.** -/
theorem finrank_freeMap_le (o : D.Orientation) (hp : M.arcs (X i) = X p) :
    Module.Finite (ZMod 2) (Homology (freeMap M.matrix {i})) ∧
      Module.finrank (ZMod 2) (Homology (freeMap M.matrix {i})) ≤
        Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) := by
  classical
  obtain ⟨A, hA2, hlow, hfirst, ⟨e⟩⟩ := M.exists_stateMatrix i hp
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  -- the height and then the falling quantum degree in one weight
  let B : ℕ := univ.sup fun x : ReducedState D p => x.1.qDegree.natAbs
  let N : ℕ := 2 * B + 1
  let w : ReducedState D p → ℕ := fun x => ((N : ℤ) * x.1.height + B - x.1.qDegree).toNat
  have hB : ∀ x : ReducedState D p, -(B : ℤ) ≤ x.1.qDegree ∧ x.1.qDegree ≤ B := fun x => by
    have := le_sup (f := fun x : ReducedState D p => x.1.qDegree.natAbs) (mem_univ x)
    change x.1.qDegree.natAbs ≤ B at this
    omega
  have hw : ∀ x : ReducedState D p, (w x : ℤ) = (N : ℤ) * x.1.height + B - x.1.qDegree :=
    fun x => Int.toNat_of_nonneg (by
      have := hB x
      have : 0 ≤ (N : ℤ) * x.1.height :=
        mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      omega)
  have hnon : ∀ x y, A x y ≠ 0 → w x + N ≤ w y := fun x y hxy => by
    have h1 : x.1.height < y.1.height := not_le.1 fun h => hxy (hlow x y h)
    have := hw x
    have := hw y
    have := hB x
    have := hB y
    rcases (show y.1.height = x.1.height + 1 ∨ x.1.height + 2 ≤ y.1.height by omega) with h | h
    · have hq : y.1.qDegree ≤ x.1.qDegree := not_lt.1 fun hq => hxy ((hfirst x y h).1 hq)
      have h2 : (N : ℤ) * y.1.height = N * x.1.height + N := by rw [h, mul_add, mul_one]
      omega
    · have h2 : (N : ℤ) * x.1.height + 2 * N ≤ N * y.1.height := by
        have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg N)
        rwa [mul_add, mul_comm (N : ℤ) 2] at this
      omega
  -- the part of least weight is Khovanov's differential
  have hpart : heightPart (fun x => w x + N) w 0 A =
      (Matrix.of (reducedIncidence D p)).map fun z => (z : ZMod 2) := by
    ext x y
    rw [heightPart_apply, Matrix.map_apply, Matrix.of_apply,
      show reducedIncidence D p x y = incidence D x.1 y.1 from rfl]
    by_cases hinc : y.1.height = x.1.height + 1 ∧ y.1.qDegree = x.1.qDegree
    · rw [if_pos, (hfirst x y hinc.1).2 hinc.2]
      have := hw x
      have := hw y
      have := hinc.2
      have h2 : (N : ℤ) * y.1.height = N * x.1.height + N := by rw [hinc.1, mul_add, mul_one]
      omega
    · have h0 : incidence D x.1 y.1 = 0 :=
        by_contra fun h => hinc (incidence_ne_zero D.isPlanar h)
      rw [h0, Int.cast_zero]
      split_ifs with h
      · by_contra hA
        have := hw x
        have := hw y
        have := hB x
        have := hB y
        have h1 : x.1.height < y.1.height := not_le.1 fun h' => hA (hlow x y h')
        rcases (show y.1.height = x.1.height + 1 ∨ x.1.height + 2 ≤ y.1.height by omega)
          with h' | h'
        · refine hinc ⟨h', ?_⟩
          have h2 : (N : ℤ) * y.1.height = N * x.1.height + N := by rw [h', mul_add, mul_one]
          omega
        · have h2 : (N : ℤ) * x.1.height + 2 * N ≤ N * y.1.height := by
            have := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg N)
            rwa [mul_add, mul_comm (N : ℤ) 2] at this
          omega
      · rfl
  have hrank := (Submodule.finrank_mono le_sup_left).trans
    (finrank_sup_map_ker_le (k := ZMod 2) (hI := fun x => w x + N) (hJ := w) hnon)
  rw [hpart] at hrank
  have h1 := finrank_homology_add A.vecMulLinear hA2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_directSum_reducedHomology_add p (ZMod 2) o
  rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose] at h2
  rw [e.finrank_eq]
  omega

/-- **The bound of a cube model**: with every variable put to zero the homology is at most `2` to
the number of the other variables times reduced Khovanov homology over two elements. -/
theorem finrank_constant_le [Fintype ι] (o : D.Orientation) (hp : M.arcs (X i) = X p) :
    Module.finrank (ZMod 2) (Homology (M.matrix.map constantCoeff).vecMulLinear) ≤
      2 ^ (Fintype.card ι - 1) *
        Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) := by
  obtain ⟨hfin, hle⟩ := M.finrank_freeMap_le i o hp
  refine (FarTopology.KH.finrank_constant_le (K := ZMod 2) M.matrix_mul_self {i}
    (hfin := hfin)).trans ?_
  rw [Finset.card_singleton]
  exact Nat.mul_le_mul_left _ hle

end CubeModel

end FarTopology.KH
