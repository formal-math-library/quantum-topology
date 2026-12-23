/-
The characteristic of an orbifold group with an infinite cyclic normal subgroup.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CharTrace
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldComplex

/-!
# Infinite cyclic normal subgroups and the orbifold characteristic

Over the rationals the chain complex of an infinite orbifold group is a resolution by matrices,
the faces of a cone being the image of the mean of its powers. An infinite cyclic normal subgroup
makes its characteristic vanish: `1 + 1 + ∑ 1 / α_i` is the number of generators.

## Main results

* `NormalSurfaces.SeifertClass.IsOrbifoldSystem.char_eq_zero_of_normal_zpowers`: the
  characteristic is zero.
-/

open Finset MonoidAlgebra

namespace NormalSurfaces.SeifertClass

variable {Q : Type} [Group Q] {n r : ℕ}

/-- A row over the group ring as a chain of edges. -/
noncomputable def rowChain (v : Fin n → MonoidAlgebra ℚ Q) : Edge Q n →₀ ℚ :=
  ∑ j, (v j).coeff.mapDomain fun q => ⟨j, q⟩

/-- A chain of edges as a row over the group ring. -/
noncomputable def chainRow (x : Edge Q n →₀ ℚ) (j : Fin n) : MonoidAlgebra ℚ Q :=
  ofCoeff (x.comapDomain (fun q => ⟨j, q⟩)
    ((sigma_mk_injective (β := fun _ : Fin n => Q)).injOn))

omit [Group Q] in
/-- The value of the chain of a row. -/
theorem rowChain_apply (v : Fin n → MonoidAlgebra ℚ Q) (j : Fin n) (q : Q) :
    rowChain v ⟨j, q⟩ = (v j).coeff q := by
  rw [rowChain, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · exact Finsupp.mapDomain_apply sigma_mk_injective _ _
  · intro i _ hij
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ => hij (Sigma.mk.inj hp).1
  · simp

/-- The element at the faces of one orbit. -/
noncomputable def orbitFaces {X : Type*} [MulAction Q X] (F : X) (a : MonoidAlgebra ℚ Q) :
    X →₀ ℚ :=
  a.coeff.mapDomain (· • F)

/-- A combination of translates of one element that is zero dies on an element the stabiliser
fixes. -/
theorem mul_eq_zero_of_orbitFaces {X : Type*} [MulAction Q X] {F : X} {a e : MonoidAlgebra ℚ Q}
    (he : ∀ s : Q, s • F = F → single s 1 * e = e) (ha : orbitFaces F a = 0) : a * e = 0 := by
  classical
  let ψ : (X →₀ ℚ) →ₗ[ℚ] MonoidAlgebra ℚ Q := Finsupp.linearCombination ℚ fun x =>
    if h : ∃ g : Q, g • F = x then single h.choose 1 * e else 0
  suffices ψ (orbitFaces F a) = a * e by rw [← this, ha, map_zero]
  clear ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [orbitFaces]
  | add a b iha ihb => simp only [orbitFaces, coeff_add, Finsupp.mapDomain_add, map_add] at *
                       rw [iha, ihb, add_mul]
  | single g c =>
    have hg : ∃ g' : Q, g' • F = g • F := ⟨g, rfl⟩
    have hs : single (g⁻¹ * hg.choose) 1 * e = e :=
      he _ (by rw [mul_smul, hg.choose_spec, inv_smul_smul])
    have e₁ : single hg.choose (1 : ℚ) * e = single g 1 * e := by
      conv_rhs => rw [← hs, ← mul_assoc, single_mul_single, mul_inv_cancel_left, one_mul]
    simp only [orbitFaces, coeff_single, Finsupp.mapDomain_single, ψ,
      Finsupp.linearCombination_single, dif_pos hg]
    rw [e₁, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The mean of the powers of an element. -/
noncomputable def powerMean (c : Q) : MonoidAlgebra ℚ Q :=
  (orderOf c : ℚ)⁻¹ • ∑ l ∈ range (orderOf c), single (c ^ l) 1

/-- Powers fix the mean. -/
theorem single_mul_powerMean {c s : Q} (hc : IsOfFinOrder c) (hs : s ∈ Subgroup.zpowers c) :
    single s 1 * powerMean c = powerMean c := by
  obtain ⟨N, hN⟩ : ∃ N, orderOf c = N + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hc.orderOf_pos).symm⟩
  have h1 : single c (1 : ℚ) * powerMean c = powerMean c := by
    rw [powerMean, Algebra.mul_smul_comm, Finset.mul_sum, hN]
    simp only [single_mul_single, mul_one, ← pow_succ']
    rw [sum_range_succ, sum_range_succ' (fun l => single (c ^ l) (1 : ℚ)), ← hN, pow_orderOf_eq_one,
      pow_zero]
  rw [← hc.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hs
  obtain ⟨m, rfl⟩ := hs
  induction m with
  | zero => simp [← one_def]
  | succ m ih => rw [pow_succ, ← mul_one (1 : ℚ), ← single_mul_single, mul_assoc, h1, ih]

/-- The mean is supported on powers. -/
theorem mem_zpowers_of_powerMean {c g : Q} (h : (powerMean c).coeff g ≠ 0) :
    g ∈ Subgroup.zpowers c := by
  classical
  by_contra hg
  refine h ?_
  rw [powerMean, coeff_smul, coeff_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero fun l _ => ?_, smul_zero]
  rw [coeff_single, Finsupp.single_eq_of_ne]
  exact fun e => hg (e ▸ Subgroup.npow_mem_zpowers c l)

/-- The mean is idempotent. -/
theorem powerMean_mul_self {c : Q} (hc : IsOfFinOrder c) :
    powerMean c * powerMean c = powerMean c := by
  conv_lhs => arg 1; rw [powerMean]
  rw [smul_mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl fun l _ => single_mul_powerMean hc (Subgroup.npow_mem_zpowers c l),
    Finset.sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hc.orderOf_pos.ne'), one_smul]

/-- The coefficient of the mean at one. -/
theorem powerMean_coeff_one {c : Q} (hc : IsOfFinOrder c) :
    (powerMean c).coeff 1 = (orderOf c : ℚ)⁻¹ := by
  classical
  rw [powerMean, coeff_smul, coeff_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 0 (fun l hl hl0 => ?_) (fun h => absurd (mem_range.2 hc.orderOf_pos) h)]
  · simp
  · rw [coeff_single, Finsupp.single_eq_of_ne]
    exact fun e => pow_ne_one_of_lt_orderOf hl0 (mem_range.1 hl) e.symm

variable {gen : Fin n → Q} {cone : Fin r → Fin n} {L : List (Fin n × Bool)}

/-- The boundary of the edges of a row. -/
theorem edgeBoundary_rowChain (v : Fin n → MonoidAlgebra ℚ Q) :
    edgeBoundary ℚ gen (rowChain v) = (∑ j, v j * (single (gen j) 1 - 1)).coeff := by
  rw [rowChain, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize v j = a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [coeff_add, Finsupp.mapDomain_add, map_add, ha, hb, add_mul]
  | single q c =>
    rw [coeff_single, Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul,
      edgeBoundary_single, mul_sub, single_mul_single, mul_one, mul_one, coeff_sub, coeff_single,
      coeff_single, smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one]

/-- The standard faces: the relator at the identity and the cones. -/
def baseFace (gen : Fin n → Q) (cone : Fin r → Fin n) : Unit ⊕ Fin r → Face gen cone :=
  Sum.elim (fun _ => Sum.inl 1) fun i => Sum.inr ⟨i, QuotientGroup.mk 1⟩

/-- The idempotents of the faces. -/
noncomputable def faceIdem (gen : Fin n → Q) (cone : Fin r → Fin n) :
    Unit ⊕ Fin r → MonoidAlgebra ℚ Q :=
  Sum.elim (fun _ => 1) fun i => powerMean (gen (cone i))

/-- What fixes a standard face fixes its idempotent. -/
theorem single_mul_faceIdem (hfin : ∀ i, IsOfFinOrder (gen (cone i))) (i : Unit ⊕ Fin r) (s : Q)
    (hs : s • baseFace gen cone i = baseFace gen cone i) :
    single s 1 * faceIdem gen cone i = faceIdem gen cone i := by
  rcases i with _ | i
  · have : s = 1 := by simpa [baseFace] using hs
    simp [this, faceIdem, one_def]
  · refine single_mul_powerMean (hfin i) ?_
    simpa [baseFace, QuotientGroup.eq] using hs.symm

/-- The idempotent of a face moves it onto itself. -/
theorem orbitFaces_faceIdem (hfin : ∀ i, IsOfFinOrder (gen (cone i))) : ∀ i : Unit ⊕ Fin r,
    orbitFaces (baseFace gen cone i) (faceIdem gen cone i) =
      Finsupp.single (baseFace gen cone i) 1 := by
  rintro (_ | i)
  · simp [orbitFaces, faceIdem, one_def]
  · have hl : ∀ l : ℕ, gen (cone i) ^ l • baseFace gen cone (Sum.inr i) =
        baseFace gen cone (Sum.inr i) := fun l => by
      simp [baseFace, QuotientGroup.eq, Subgroup.npow_mem_zpowers]
    simp only [orbitFaces, faceIdem, Sum.elim_inr, powerMean, coeff_smul, coeff_sum,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum, coeff_single,
      Finsupp.mapDomain_single, hl, Finset.sum_const, card_range]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (hfin i).orderOf_pos.ne'), one_smul]

/-- Every chain of faces is a combination of translates of the standard ones. -/
theorem exists_sum_orbitFaces (c : Face gen cone →₀ ℚ) :
    ∃ w : Unit ⊕ Fin r → MonoidAlgebra ℚ Q,
      ∑ i, orbitFaces (baseFace gen cone i) (w i) = c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [orbitFaces]⟩
  | add x y hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', by simp [orbitFaces, Finsupp.mapDomain_add, Finset.sum_add_distrib]⟩
  | single F a =>
    obtain ⟨i, q, rfl⟩ : ∃ i q, q • baseFace gen cone i = F := by
      rcases F with q | ⟨i, C⟩
      · exact ⟨Sum.inl (), q, by simp [baseFace]⟩
      · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective C
        exact ⟨Sum.inr i, q, by simp [baseFace]⟩
    refine ⟨Pi.single i (single q a), ?_⟩
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk, orbitFaces]) (by simp)]
    simp [orbitFaces]

/-- The translates of the boundary of a face. -/
theorem rowChain_mul_chainRow (h : IsOrbifoldSystem gen cone L) (F : Face gen cone)
    (a : MonoidAlgebra ℚ Q) :
    rowChain (fun j => a * chainRow (faceBoundary ℚ gen cone L (Finsupp.single F 1)) j) =
      faceBoundary ℚ gen cone L (orbitFaces F a) := by
  classical
  ext ⟨j, g⟩
  rw [rowChain_apply]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [orbitFaces]
  | add a b ha hb =>
    simp only [orbitFaces, coeff_add, Finsupp.mapDomain_add, map_add, Finsupp.add_apply,
      add_mul] at *
    rw [ha, hb]
  | single q c =>
    rw [orbitFaces, coeff_single, Finsupp.mapDomain_single, ← Finsupp.smul_single_one (q • F) c,
      ← permute_single q F (1 : ℚ), map_smul, ← h.permute_faceBoundary, Finsupp.smul_apply,
      permute_apply, coeff_single_mul_apply, chainRow, coeff_ofCoeff, Finsupp.comapDomain_apply]
    rfl

/-- **An infinite orbifold group with an infinite cyclic normal subgroup has characteristic
zero.** -/
theorem IsOrbifoldSystem.char_eq_zero_of_normal_zpowers [Infinite Q]
    (h : IsOrbifoldSystem gen cone L) {t : Q} (ht : ¬ IsOfFinOrder t)
    (hN : (Subgroup.zpowers t).Normal) : ∑ i, (orderOf (gen (cone i)) : ℚ)⁻¹ + 2 = n := by
  classical
  let D₂ : Matrix (Unit ⊕ Fin r) (Fin n) (MonoidAlgebra ℚ Q) :=
    Matrix.of fun i j =>
      chainRow (faceBoundary ℚ gen cone L (Finsupp.single (baseFace gen cone i) 1)) j
  let D₁ : Matrix (Fin n) Unit (MonoidAlgebra ℚ Q) := Matrix.of fun j _ => single (gen j) 1 - 1
  have hinj : ∀ v v' : Fin n → MonoidAlgebra ℚ Q, rowChain v = rowChain v' → v = v' :=
    fun v v' e => funext fun j => MonoidAlgebra.ext <| Finsupp.ext fun q => by
      rw [← rowChain_apply v j q, e, rowChain_apply]
  have hfaces : ∀ w, rowChain (Matrix.vecMul w D₂) =
      faceBoundary ℚ gen cone L (∑ i, orbitFaces (baseFace gen cone i) (w i)) := fun w => by
    rw [map_sum]
    refine Finsupp.ext fun ⟨j, q⟩ => ?_
    rw [rowChain_apply, Finsupp.finsetSum_apply]
    simp only [Matrix.vecMul, dotProduct, coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← rowChain_mul_chainRow h, rowChain_apply]
    rfl
  have he : ∀ i, faceIdem gen cone i * faceIdem gen cone i = faceIdem gen cone i := by
    rintro (_ | i)
    · simp [faceIdem]
    · exact powerMean_mul_self (h.isOfFinOrder i)
  have heD : Matrix.diagonal (faceIdem gen cone) * D₂ = D₂ := by
    refine Matrix.ext fun i => congrFun (hinj _ _ ?_)
    rw [show (Matrix.diagonal (faceIdem gen cone) * D₂) i = fun j => faceIdem gen cone i *
      chainRow (faceBoundary ℚ gen cone L (Finsupp.single (baseFace gen cone i) 1)) j from
        funext fun j => Matrix.diagonal_mul _ _ _ _]
    rw [rowChain_mul_chainRow h, orbitFaces_faceIdem h.isOfFinOrder]
    refine Finsupp.ext fun ⟨j, q⟩ => ?_
    simp [rowChain_apply, D₂, chainRow]
  have hvD : ∀ v : Fin n → MonoidAlgebra ℚ Q,
      (Matrix.vecMul v D₁ ()).coeff = edgeBoundary ℚ gen (rowChain v) := fun v => by
    rw [edgeBoundary_rowChain]; rfl
  have hD : D₂ * D₁ = 0 := by
    refine Matrix.ext fun i _ => coeff_injective ?_
    show (Matrix.vecMul (D₂ i) D₁ ()).coeff = _
    rw [hvD, show rowChain (D₂ i) = faceBoundary ℚ gen cone L
      (Finsupp.single (baseFace gen cone i) 1) from
        Finsupp.ext fun ⟨j, q⟩ => by simp [rowChain_apply, D₂, chainRow],
      h.edgeBoundary_faceBoundary]
    rfl
  have hex₁ : ∀ v, Matrix.vecMul v D₁ = 0 → ∃ w, Matrix.vecMul w D₂ = v := fun v hv => by
    obtain ⟨c, hc⟩ := h.exists_faceBoundary_eq (y := rowChain v) (by rw [← hvD, hv]; rfl)
    suffices ∃ w : Unit ⊕ Fin r → MonoidAlgebra ℚ Q,
        ∑ i, orbitFaces (baseFace gen cone i) (w i) = c by
      obtain ⟨w, hw⟩ := this
      exact ⟨w, hinj _ _ (by rw [hfaces, hw, hc])⟩
    exact exists_sum_orbitFaces c
  have hex₂ : ∀ w : Unit ⊕ Fin r → MonoidAlgebra ℚ Q,
      (∀ i, w i * faceIdem gen cone i = w i) → Matrix.vecMul w D₂ = 0 → w = 0 := fun w hw hw0 => by
    have h0 : ∑ i, orbitFaces (baseFace gen cone i) (w i) = 0 :=
      h.faceBoundary_injective (by rw [← hfaces, hw0, map_zero]; simp [rowChain])
    refine funext fun i => (hw i).symm.trans
      (mul_eq_zero_of_orbitFaces (single_mul_faceIdem h.isOfFinOrder i) ?_)
    refine Finsupp.ext fun x => ?_
    by_cases hx : x ∈ Set.range fun q : Q => q • baseFace gen cone i
    · have hsum := DFunLike.congr_fun h0 x
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)] at hsum
      · exact hsum
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        obtain ⟨q, rfl⟩ := hx
        rintro ⟨q', e⟩
        rcases i with _ | i <;> rcases k with _ | k <;> simp [baseFace] at e hk
        exact hk e.1
    · exact Finsupp.mapDomain_of_notMem_range _ _ hx
  have hex₀ : ∀ a : MonoidAlgebra ℚ Q, (a.coeff.sum fun _ r => r) = 0 →
      ∃ v, Matrix.vecMul v D₁ = fun _ => a := fun a ha => by
    obtain ⟨y, hy⟩ := h.exists_edgeBoundary_eq ℚ (z := a.coeff) ha
    refine ⟨chainRow y, funext fun _ => coeff_injective ?_⟩
    rw [hvD, ← hy]
    congr 1
    exact Finsupp.ext fun ⟨j, q⟩ => by simp [rowChain_apply, chainRow]
  have hfin : ∀ i g, (faceIdem gen cone i).coeff g ≠ 0 → IsOfFinOrder g := fun i g hg => by
    rcases i with _ | i
    · obtain rfl : g = 1 := by
        by_contra hne
        exact hg (by simp [faceIdem, one_def, hne])
      exact IsOfFinOrder.one
    · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_powerMean hg)
      exact (h.isOfFinOrder i).zpow
  have key := NormalSurfaces.SeifertClass.char_eq_zero_of_normal_zpowers he heD hD hex₁ hex₂ hex₀
    hfin ht hN (by norm_num)
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, faceIdem,
    Sum.elim_inl, Sum.elim_inr, Fintype.card_fin] at key
  rw [Finset.sum_congr rfl fun i _ => powerMean_coeff_one (h.isOfFinOrder i)] at key
  rw [show ((1 : MonoidAlgebra ℚ Q)).coeff 1 = 1 by simp [one_def]] at key
  linear_combination key

end NormalSurfaces.SeifertClass
