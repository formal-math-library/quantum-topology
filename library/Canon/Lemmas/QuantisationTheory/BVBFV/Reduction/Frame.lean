/-
The frame of a fibre integral along a reduction of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Splitting
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Coordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-!
# Frames adapted to a splitting

On every component a splitting gives lines, the vectors of the complement among the `A`-fields
and the duals of their differentials among the `B`-fields, with their conjugates.  The residual
action restricted to the lines is nondegenerate and does not mix them with the image of the
smaller space, on which it is the residual action there.

## Main results

* `QuantisationTheory.BVBFV.actionValue_matrix`: the action on the image.
* `QuantisationTheory.BVBFV.Splitting.exists_frame`: the frame of a splitting.
* `QuantisationTheory.BVBFV.exists_frame`: the data of a fibre integral along a reduction.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type}

section Vectors

variable {ρ : Type}

/-- A vector of coefficients put into one kind of fields of one component. -/
def componentVector (k : Bool) (i : ι) : (ρ → ℝ) →ₗ[ℝ] Bool × ι × ρ → ℝ :=
  LinearMap.pi fun y => if y.1 = k ∧ y.2.1 = i then LinearMap.proj y.2.2 else 0

theorem componentVector_apply (k : Bool) (i : ι) (a : ρ → ℝ) (y : Bool × ι × ρ) :
    componentVector k i a y = if y.1 = k ∧ y.2.1 = i then a y.2.2 else 0 := by
  by_cases h : y.1 = k ∧ y.2.1 = i <;> simp [componentVector, h]

theorem componentMatrix_eq {ρ' : Type} (N : Bool → ρ' → ρ → ℝ) (x : Bool × ι × ρ') :
    componentMatrix ι N x = componentVector x.1 x.2.1 (N x.1 x.2.2) := by
  funext y
  rw [componentMatrix, componentVector_apply]
  by_cases h : x.1 = y.1 ∧ x.2.1 = y.2.1
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
  · rw [if_neg h, if_neg fun e => h ⟨e.1.symm, e.2.symm⟩]

variable [Fintype ι] [Fintype ρ]

theorem sum_componentVector_mul (k : Bool) (i : ι) (a : ρ → ℝ) (f : Bool × ι × ρ → ℝ) :
    ∑ y, componentVector k i a y * f y = ∑ r, a r * f (k, i, r) := by
  simp only [componentVector_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k
    (fun b _ hb => Finset.sum_eq_zero fun z _ => if_neg fun e => hb e.1)
    (fun h => absurd (Finset.mem_univ k) h), Fintype.sum_prod_type,
    Finset.sum_eq_single i
    (fun b _ hb => Finset.sum_eq_zero fun z _ => if_neg fun e => hb e.2)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- The sign of the pairing of the coordinates of one form degree. -/
def pairingSign (n p : ℕ) : ℝ :=
  koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (p : ℤ)))

theorem pairingSign_mul_self (n p : ℕ) : pairingSign n p * pairingSign n p = 1 :=
  coordinateSign_mul_self n p

/-- The pairing of two vectors in one kind each. -/
theorem coordinatePairing_componentVector (deg : ρ → ℕ) (k k' : Bool) (i j : ι)
    (a b : ρ → ℝ) :
    coordinatePairing n deg (componentVector k i a) (componentVector k' j b) =
      if k ≠ k' ∧ i = j then ∑ r, pairingSign n (deg r) * (a r * b r) else 0 := by
  rw [coordinatePairing, Finset.sum_eq_single i
    (fun l _ hl => Finset.sum_eq_zero fun r _ => by simp [componentVector_apply, hl])
    fun h => absurd (Finset.mem_univ i) h]
  cases k <;> cases k' <;> simp [componentVector_apply, pairingSign]

/-- A sum with the sign of a homogeneous vector. -/
theorem sum_pairingSign_mul {deg : ρ → ℕ} {p : ℕ} {a : ρ → ℝ}
    (ha : ∀ r, deg r ≠ p → a r = 0) (b : ρ → ℝ) :
    ∑ r, pairingSign n (deg r) * (a r * b r) = pairingSign n p * ∑ r, a r * b r := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : deg r = p
  · rw [hr]
  · simp [ha r hr]

end Vectors

section Action

/-- The sign of the residual action on two coordinates of form degrees `p + 1` and `p`. -/
def actionSign (n p : ℕ) : ℝ :=
  (((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow : ℤ)

theorem actionSign_mul_self (n p : ℕ) : actionSign n p * actionSign n p = 1 := by
  rw [actionSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one]

variable [DecidableEq ι]

/-- The coefficient is graded symmetric. -/
theorem actionCoefficient_symm (W : ResidualSpace P) (y z : Bool × ι × W.Res) :
    W.actionCoefficient y z = koszulSign ℝ (coordinateDegree W.deg y) (coordinateDegree W.deg z) *
      W.actionCoefficient z y := by
  rcases y with ⟨_ | _, i, r⟩ <;> rcases z with ⟨_ | _, j, s⟩ <;>
    simp only [ResidualSpace.actionCoefficient, mul_zero, coordinateDegree, if_true,
      Bool.false_eq_true, if_false]
  · by_cases h : i = j
    · rw [if_pos h, if_pos h, ← mul_assoc (koszulSign ℝ _ _) (koszulSign ℝ _ _),
        show koszulSign ℝ ((W.deg r : ℤ) - 2) (1 - (W.deg s : ℤ)) =
          koszulSign ℝ (1 - (W.deg s : ℤ)) ((W.deg r : ℤ) - 2) by
            rw [koszulSign, koszulSign, mul_comm],
        koszulSign_mul_self, one_mul]
    · simp [h]
  · by_cases h : j = i
    · rw [if_pos h, if_pos h]
    · simp [h]

/-- The coefficient has degree zero. -/
theorem actionCoefficient_eq_zero (W : ResidualSpace P) (y z : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0) :
    W.actionCoefficient y z = 0 := by
  rcases y with ⟨_ | _, i, r⟩ <;> rcases z with ⟨_ | _, j, s⟩ <;>
    simp only [ResidualSpace.actionCoefficient]
  · simp only [coordinateDegree, Bool.false_eq_true, if_false, if_true] at h
    rw [W.differential_eq_zero s r (by omega), mul_zero, ite_self]
  · simp only [coordinateDegree, Bool.false_eq_true, if_false, if_true] at h
    rw [W.differential_eq_zero r s (by omega), mul_zero, mul_zero, ite_self]

variable [Fintype ι]

/-- The residual action as a bilinear function of two vectors of coordinates. -/
def actionValue (W : ResidualSpace P) (v w : Bool × ι × W.Res → ℝ) : ℝ :=
  ∑ y, ∑ z, v y * w z * W.actionCoefficient y z

theorem actionValue_componentVector (W : ResidualSpace P) (k k' : Bool) (i j : ι)
    (a b : W.Res → ℝ) :
    actionValue W (componentVector k i a) (componentVector k' j b) =
      ∑ r, ∑ s, a r * b s * W.actionCoefficient (k, i, r) (k', j, s) := by
  simp only [actionValue, mul_assoc, ← Finset.mul_sum]
  rw [sum_componentVector_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [sum_componentVector_mul]

/-- Vectors of the same kind are not coupled. -/
theorem actionValue_same (W : ResidualSpace P) (k : Bool) (i j : ι) (a b : W.Res → ℝ) :
    actionValue W (componentVector k i a) (componentVector k j b) = 0 := by
  rw [actionValue_componentVector]
  exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
    cases k <;> simp [ResidualSpace.actionCoefficient]

/-- The coupling of a homogeneous vector of the `A`-fields. -/
theorem actionValue_false_true (W : ResidualSpace P) (i j : ι) {p : ℕ} {a : W.Res → ℝ}
    (ha : IsHomogeneous W p a) (b : W.Res → ℝ) :
    actionValue W (componentVector false i b) (componentVector true j a) =
      if i = j then actionSign n p * ∑ r, b r * differentialA W a r else 0 := by
  rw [actionValue_componentVector]
  by_cases h : i = j
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [differentialA_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ResidualSpace.actionCoefficient, if_pos h]
    by_cases hs : W.deg s = p
    · rw [hs, actionSign]; ring
    · simp [ha s hs]
  · rw [if_neg h]
    simp [ResidualSpace.actionCoefficient, h]

/-- The bilinear function is graded symmetric on homogeneous vectors. -/
theorem actionValue_symm (W : ResidualSpace P) (v w : Bool × ι × W.Res → ℝ) {c d : ℤ}
    (hv : ∀ y, coordinateDegree W.deg y ≠ c → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ d → w y = 0) :
    actionValue W v w = koszulSign ℝ c d * actionValue W w v := by
  simp only [actionValue, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Bool × ι × W.Res)
    (f := fun y z => koszulSign ℝ c d * (w y * v z * W.actionCoefficient y z))]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hy : coordinateDegree W.deg y = c
  · by_cases hz : coordinateDegree W.deg z = d
    · rw [actionCoefficient_symm W y z, hy, hz]; ring
    · simp [hw z hz]
  · simp [hv y hy]

/-- The bilinear function couples opposite degrees. -/
theorem actionValue_eq_zero (W : ResidualSpace P) (v w : Bool × ι × W.Res → ℝ) {c d : ℤ}
    (hv : ∀ y, coordinateDegree W.deg y ≠ c → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ d → w y = 0) (h : c + d ≠ 0) :
    actionValue W v w = 0 := by
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases hy : coordinateDegree W.deg y = c
  · by_cases hz : coordinateDegree W.deg z = d
    · rw [actionCoefficient_eq_zero W y z (by omega), mul_zero]
    · simp [hw z hz]
  · simp [hv y hy]

end Action

/-- A vector of one kind made of a homogeneous one is homogeneous. -/
theorem componentVector_eq_zero (k : Bool) (i : ι) {p : ℕ} {a : W.Res → ℝ}
    (ha : IsHomogeneous W p a) (y : Bool × ι × W.Res)
    (h : coordinateDegree W.deg y ≠ (if k then 1 - (p : ℤ) else (p : ℤ) - 2)) :
    componentVector k i a y = 0 := by
  rw [componentVector_apply]
  by_cases hy : y.1 = k ∧ y.2.1 = i
  · rw [if_pos hy]
    refine ha _ fun e => h ?_
    obtain ⟨b, j, r⟩ := y
    obtain ⟨rfl, -⟩ := hy
    simp only [coordinateDegree]
    rw [show W.deg r = p from e]
  · rw [if_neg hy]

section Dual

variable (S : Splitting W W' M)

/-- The dual basis of a splitting, in coefficients. -/
def Splitting.dual (g : W'.Res ⊕ S.Index ⊕ S.Index) : W.Res → ℝ :=
  fun r => S.basis.coord g (Pi.single r 1)

/-- The dual basis is dual. -/
theorem Splitting.sum_basis_mul_dual (g g' : W'.Res ⊕ S.Index ⊕ S.Index) :
    ∑ r, S.basis g r * S.dual g' r = if g = g' then 1 else 0 := by
  have h : S.basis.coord g' (S.basis g) = ∑ r, S.basis g r * S.dual g' r := by
    conv_lhs => rw [pi_eq_sum_univ' (S.basis g)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => map_smul (S.basis.coord g') _ _
  rw [← h, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

theorem Splitting.sum_dual_mul_basis (g g' : W'.Res ⊕ S.Index ⊕ S.Index) :
    ∑ r, S.dual g r * S.basis g' r = if g = g' then 1 else 0 := by
  simp only [mul_comm (S.dual g _)]
  rw [S.sum_basis_mul_dual]
  exact if_congr eq_comm rfl rfl

variable (hM : IsResidualReduction W W' M)

include hM

theorem Splitting.isHomogeneous_dual (g : W'.Res ⊕ S.Index ⊕ S.Index) :
    IsHomogeneous W (S.basisDegree g) (S.dual g) :=
  fun r hr => S.coord_eq_zero hM g r hr

/-- **As many basis vectors as coordinates in each degree.** -/
theorem Splitting.card_degree (p : ℕ) :
    Fintype.card {g // S.basisDegree g = p} = Fintype.card {r // W.deg r = p} := by
  have h₁ : LinearMap.trace ℝ _ (degreePart W p) =
      ∑ g, if S.basisDegree g = p then (1 : ℝ) else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ S.basis, Matrix.trace]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hg : degreePart W p (S.basis g) =
        if S.basisDegree g = p then S.basis g else 0 := funext fun r => by
      rw [degreePart_apply]
      by_cases hp : S.basisDegree g = p
      · rw [if_pos hp]
        by_cases hr : W.deg r = p
        · rw [if_pos hr]
        · rw [if_neg hr, S.isHomogeneous_basis hM g r (hp ▸ hr)]
      · rw [if_neg hp]
        by_cases hr : W.deg r = p
        · rw [if_pos hr, S.isHomogeneous_basis hM g r (fun e => hp (e.symm.trans hr))]
          rfl
        · rw [if_neg hr]; rfl
    rw [hg]
    by_cases hp : S.basisDegree g = p <;> simp [hp]
  have h₂ : LinearMap.trace ℝ _ (degreePart W p) =
      ∑ r, if W.deg r = p then (1 : ℝ) else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ W.Res), Matrix.trace]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [degreePart_apply]
  have h := h₁.symm.trans h₂
  rw [Finset.sum_boole, Finset.sum_boole] at h
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast h

/-- A matching of basis vectors and coordinates keeping the degree. -/
theorem Splitting.exists_matching :
    ∃ τ : W'.Res ⊕ S.Index ⊕ S.Index ≃ W.Res, ∀ g, W.deg (τ g) = S.basisDegree g :=
  ⟨Equiv.ofFiberEquiv fun p => Fintype.equivOfCardEq (S.card_degree hM p),
    fun g => Equiv.ofFiberEquiv_map _ g⟩

end Dual

variable [Fintype ι] [DecidableEq ι]

/-- **The action on the image is that of the smaller space.** -/
theorem actionValue_matrix (hM : IsResidualReduction W W' M) (x x' : Bool × ι × W'.Res) :
    actionValue W (componentMatrix ι M x) (componentMatrix ι M x') =
      W'.actionCoefficient x x' := by
  have key : ∀ i j u t, actionValue W (componentMatrix ι M (false, i, u))
      (componentMatrix ι M (true, j, t)) = W'.actionCoefficient (false, i, u) (true, j, t) := by
    intro i j u t
    rw [componentMatrix_eq, componentMatrix_eq,
      actionValue_false_true W i j (fun r hr => hM.1 true t r hr)]
    simp only [ResidualSpace.actionCoefficient]
    refine if_congr Iff.rfl ?_ rfl
    refine congrArg₂ (· * ·) rfl ?_
    simp only [differentialA_apply, hM.2.2.1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (M false u _), ← Finset.mul_sum]
    simp only [mul_comm (M false u _), hM.2.1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hdeg : ∀ (z : Bool × ι × W'.Res) y,
      coordinateDegree W.deg y ≠ coordinateDegree W'.deg z → componentMatrix ι M z y = 0 := by
    rintro ⟨k, i, t⟩ y hy
    rw [componentMatrix_eq]
    exact componentVector_eq_zero k i (fun r hr => hM.1 k t r hr) y hy
  obtain ⟨_ | _, i, u⟩ := x <;> obtain ⟨_ | _, j, t⟩ := x'
  · rw [componentMatrix_eq, componentMatrix_eq, actionValue_same]; rfl
  · exact key i j u t
  · rw [actionValue_symm W _ _ (hdeg _) (hdeg _), key, ← actionCoefficient_symm]
  · rw [componentMatrix_eq, componentMatrix_eq, actionValue_same]; rfl

/-- The lines of a splitting: on every component the vectors of the complement and the duals of
their differentials. -/
def Splitting.line (S : Splitting W W' M) : Bool × ι × S.Index → Bool × ι × W.Res → ℝ
  | (true, i, u) => componentVector true i (S.basis (Sum.inr (Sum.inl u)))
  | (false, i, u) => componentVector false i (S.dual (Sum.inr (Sum.inr u)))

/-- The conjugates of the lines. -/
def Splitting.conjugate (S : Splitting W W' M) : Bool × ι × S.Index → Bool × ι × W.Res → ℝ
  | (true, i, u) => pairingSign n (S.degree u) •
      componentVector false i (S.dual (Sum.inr (Sum.inl u)))
  | (false, i, u) => pairingSign n (S.degree u + 1) •
      componentVector true i (S.basis (Sum.inr (Sum.inr u)))

/-- The degrees of the lines. -/
def Splitting.lineDegree (S : Splitting W W' M) : Bool × ι × S.Index → ℤ
  | (true, _, u) => 1 - (S.degree u : ℤ)
  | (false, _, u) => (S.degree u : ℤ) - 1

/-- The lines, numbered. -/
def Splitting.lineEquiv (S : Splitting W W' M) :
    Fin (Fintype.card (Bool × ι × S.Index)) ≃ Bool × ι × S.Index :=
  (Fintype.equivFin _).symm

/-- **The lines of a splitting and their conjugates are the data of a fibre integral.** The matrix
of the action on the lines is orthogonal. -/
theorem Splitting.exists_frame (S : Splitting W W' M) (hM : IsResidualReduction W W' M) :
    ∃ σ : (Bool × ι × W'.Res) ⊕ Fin (Fintype.card (Bool × ι × S.Index)) ⊕
        Fin (Fintype.card (Bool × ι × S.Index)) ≃ Bool × ι × W.Res,
    (∀ r y, (coordinateDegree W.deg y ≠ S.lineDegree (S.lineEquiv (ι := ι) r) →
        S.line (S.lineEquiv r) y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - S.lineDegree (S.lineEquiv (ι := ι) r) →
        S.conjugate (S.lineEquiv r) y = 0)) ∧
    (∀ r x, coordinatePairing n W.deg (S.line (S.lineEquiv r)) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (S.conjugate (S.lineEquiv r)) (componentMatrix ι M x) = 0) ∧
    (∀ r s, coordinatePairing n W.deg (S.line (S.lineEquiv (ι := ι) r))
        (S.line (S.lineEquiv s)) = 0 ∧
      coordinatePairing n W.deg (S.line (S.lineEquiv (ι := ι) r)) (S.conjugate (S.lineEquiv s)) =
        if r = s then 1 else 0) ∧
    Submodule.span ℝ (Set.range (componentMatrix ι M) ∪
      Set.range (fun r => S.line (S.lineEquiv (ι := ι) r)) ∪
      Set.range fun r => S.conjugate (S.lineEquiv (ι := ι) r)) = ⊤ ∧
    (∀ x, Even (coordinateDegree W.deg (σ x)) ↔
      Even (frameDegree W'.deg (fun r => S.lineDegree (S.lineEquiv (ι := ι) r)) x)) ∧
    Even (Fintype.card {r // Even (S.lineDegree (S.lineEquiv (ι := ι) r))}) ∧
    ((Matrix.of fun r s => actionValue W (S.line (S.lineEquiv (ι := ι) r))
        (S.line (S.lineEquiv s))) *
      (Matrix.of fun r s => actionValue W (S.line (S.lineEquiv (ι := ι) r))
        (S.line (S.lineEquiv s))).transpose) = 1 ∧
    ∀ r x, actionValue W (componentMatrix ι M x) (S.line (S.lineEquiv r)) = 0 ∧
      actionValue W (S.line (S.lineEquiv r)) (componentMatrix ι M x) = 0 := by
  obtain ⟨τ, hτ⟩ := S.exists_matching hM
  let L := Bool × ι × S.Index
  let η : Fin (Fintype.card L) ≃ L := S.lineEquiv
  have hL : ∀ (k k' : Bool) (i j : ι) (u v : S.Index),
      ((k, i, u) : L) = (k', j, v) ↔ k = k' ∧ i = j ∧ u = v := fun k k' i j u v => by
    show ((k, i, u) : Bool × ι × S.Index) = (k', j, v) ↔ _
    simp only [Prod.mk.injEq]
  have hhe : ∀ (l : L) y, coordinateDegree W.deg y ≠ S.lineDegree l → S.line l y = 0 := by
    rintro ⟨_ | _, i, u⟩ y hy
    · refine componentVector_eq_zero false i (S.isHomogeneous_dual hM _) y ?_
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show (S.degree u : ℤ) + 1 - 2 = (S.degree u : ℤ) - 1 by ring] using hy
    · exact componentVector_eq_zero true i (S.homogeneous u) y (by
        simpa [Splitting.lineDegree] using hy)
  have hhf : ∀ (l : L) y, coordinateDegree W.deg y ≠ -1 - S.lineDegree l →
      S.conjugate l y = 0 := by
    rintro ⟨_ | _, i, u⟩ y hy
    · rw [Splitting.conjugate, Pi.smul_apply, componentVector_eq_zero true i
        (S.isHomogeneous_basis hM _) y ?_, smul_zero]
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show -1 - ((S.degree u : ℤ) - 1) = 1 - ((S.degree u : ℤ) + 1) by ring] using hy
    · rw [Splitting.conjugate, Pi.smul_apply, componentVector_eq_zero false i
        (S.isHomogeneous_dual hM _) y ?_, smul_zero]
      simpa [Splitting.lineDegree, Splitting.basisDegree,
        show -1 - (1 - (S.degree u : ℤ)) = (S.degree u : ℤ) - 2 by ring] using hy
  have hpairBD : ∀ (g g' : W'.Res ⊕ S.Index ⊕ S.Index) (i j : ι),
      coordinatePairing n W.deg (componentVector true i (S.basis g))
          (componentVector false j (S.dual g')) =
        if i = j ∧ g = g' then pairingSign n (S.basisDegree g) else 0 := fun g g' i j => by
    rw [coordinatePairing_componentVector, sum_pairingSign_mul (S.isHomogeneous_basis hM g),
      S.sum_basis_mul_dual]
    by_cases hij : i = j <;> by_cases hg : g = g' <;> simp [hij, hg]
  have hpairDB : ∀ (g g' : W'.Res ⊕ S.Index ⊕ S.Index) (i j : ι),
      coordinatePairing n W.deg (componentVector false i (S.dual g))
          (componentVector true j (S.basis g')) =
        if i = j ∧ g = g' then pairingSign n (S.basisDegree g) else 0 := fun g g' i j => by
    rw [coordinatePairing_componentVector, sum_pairingSign_mul (S.isHomogeneous_dual hM g),
      S.sum_dual_mul_basis]
    by_cases hij : i = j <;> by_cases hg : g = g' <;> simp [hij, hg]
  have hsame : ∀ k (a b : W.Res → ℝ) (i j : ι),
      coordinatePairing n W.deg (componentVector k i a) (componentVector k j b) = 0 :=
    fun k a b i j => by simp [coordinatePairing_componentVector]
  have hpsmul : ∀ (c : ℝ) (v w : Bool × ι × W.Res → ℝ),
      coordinatePairing n W.deg (c • v) w = c * coordinatePairing n W.deg v w ∧
      coordinatePairing n W.deg v (c • w) = c * coordinatePairing n W.deg v w := fun c v w => by
    simp only [coordinatePairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    constructor <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hMrow : ∀ x : Bool × ι × W'.Res, componentMatrix ι M x =
      componentVector x.1 x.2.1 (bif x.1 then S.basis (Sum.inl x.2.2)
        else S.dual (Sum.inl x.2.2)) := by
    rintro ⟨_ | _, i, t⟩ <;> rw [componentMatrix_eq]
    · exact congrArg _ (funext fun r => (S.coord_inl t r).symm)
    · exact congrArg _ (S.basis_inl t).symm
  have horth : ∀ (l : L) x, coordinatePairing n W.deg (S.line l) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (S.conjugate l) (componentMatrix ι M x) = 0 := by
    rintro ⟨_ | _, i, u⟩ ⟨_ | _, j, t⟩ <;>
      simp [Splitting.line, Splitting.conjugate, hMrow, hsame, hpairBD, hpairDB, hpsmul]
  have hdual : ∀ l l' : L, coordinatePairing n W.deg (S.line l) (S.line l') = 0 ∧
      coordinatePairing n W.deg (S.line l) (S.conjugate l') = if l = l' then 1 else 0 := by
    rintro ⟨_ | _, i, u⟩ ⟨_ | _, j, u'⟩ <;>
      refine ⟨by simp [Splitting.line, hsame, hpairBD, hpairDB], ?_⟩
    all_goals simp only [Splitting.line, Splitting.conjugate, hpsmul, hsame, hpairBD, hpairDB,
      mul_zero, Sum.inr.injEq, Sum.inl.injEq]
    all_goals
      by_cases h : i = j ∧ u = u'
      · obtain ⟨rfl, rfl⟩ := h
        simp [Splitting.basisDegree, pairingSign_mul_self, hL]
      · simp [h, hL]
  have hcouple : ∀ (g : W'.Res ⊕ S.Index ⊕ S.Index) (i j : ι) (u : S.Index),
      actionValue W (componentVector false i (S.dual g))
          (componentVector true j (S.basis (Sum.inr (Sum.inl u)))) =
        if i = j ∧ g = Sum.inr (Sum.inr u) then actionSign n (S.degree u) else 0 :=
      fun g i j u => by
    rw [actionValue_false_true W i j (S.homogeneous u), S.differential_basis,
      S.sum_dual_mul_basis]
    by_cases hij : i = j <;> by_cases hg : g = Sum.inr (Sum.inr u) <;> simp [hij, hg]
  have hdiag : ∀ l l' : L, actionValue W (S.line l) (S.line l') *
      actionValue W (S.line l) (S.line l') = if l' = (!l.1, l.2) then 1 else 0 := by
    have key : ∀ i j u u', actionValue W (S.line (false, i, u)) (S.line (true, j, u')) =
        if i = j ∧ u = u' then actionSign n (S.degree u) else 0 := fun i j u u' => by
      rw [Splitting.line, Splitting.line, hcouple]
      by_cases hu : u = u'
      · subst hu; simp
      · simp [hu]
    have key' : ∀ i j u u', actionValue W (S.line (true, i, u)) (S.line (false, j, u')) =
        koszulSign ℝ (S.lineDegree (true, i, u)) (S.lineDegree (false, j, u')) *
          if j = i ∧ u' = u then actionSign n (S.degree u') else 0 := fun i j u u' => by
      rw [actionValue_symm W _ _ (hhe _) (hhe _), key]
    rintro ⟨_ | _, i, u⟩ ⟨_ | _, j, u'⟩
    · rw [if_neg (by simp [hL]), Splitting.line, Splitting.line, actionValue_same, mul_zero]
    · rw [key]
      by_cases h : i = j ∧ u = u'
      · obtain ⟨rfl, rfl⟩ := h
        simp [actionSign_mul_self]
      · rw [if_neg h, if_neg, mul_zero]
        intro e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj e).2
        exact h ⟨rfl, rfl⟩
    · rw [key']
      by_cases h : j = i ∧ u' = u
      · obtain ⟨rfl, rfl⟩ := h
        rw [if_pos ⟨rfl, rfl⟩, mul_mul_mul_comm, koszulSign_mul_self,
          actionSign_mul_self, one_mul, if_pos]
        rfl
      · rw [if_neg h, if_neg, mul_zero, mul_zero]
        intro e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj e).2
        exact h ⟨rfl, rfl⟩
    · rw [if_neg (by simp [hL]), Splitting.line, Splitting.line, actionValue_same, mul_zero]
  have hrad : ∀ (l : L) x, actionValue W (componentMatrix ι M x) (S.line l) = 0 ∧
      actionValue W (S.line l) (componentMatrix ι M x) = 0 := by
    intro l x
    have hx : ∀ y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x →
        componentMatrix ι M x y = 0 := fun y hy => by
      rw [componentMatrix_eq]
      exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
    suffices h : actionValue W (componentMatrix ι M x) (S.line l) = 0 from
      ⟨h, by rw [actionValue_symm W _ _ (hhe l) hx, h, mul_zero]⟩
    obtain ⟨k, j, t⟩ := x
    obtain ⟨k', i, u⟩ := l
    cases k <;> cases k'
    · simp [Splitting.line, hMrow, actionValue_same]
    · simp [Splitting.line, hMrow, hcouple]
    · rw [actionValue_symm W _ _ hx (hhe _), Splitting.line, componentMatrix_eq,
        actionValue_false_true W i j (fun r hr => hM.1 true t r hr)]
      have h0 : ∑ r, S.dual (Sum.inr (Sum.inr u)) r * differentialA W (M true t) r = 0 := by
        have hd : differentialA W (M true t) =
            ∑ w, W'.differential t w • S.basis (Sum.inl w) := funext fun r => by
          rw [differentialA_apply, hM.2.2.1, Finset.sum_apply]
          simp [S.basis_inl]
        simp only [hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun w _ => ?_
        simp only [mul_left_comm (S.dual _ _), ← Finset.mul_sum, S.sum_dual_mul_basis]
        simp
      simp [h0]
    · simp [Splitting.line, hMrow, actionValue_same]
  let slot : (Bool × ι × W'.Res) ⊕ L ⊕ L ≃ Bool × ι × (W'.Res ⊕ S.Index ⊕ S.Index) :=
    { toFun := Sum.elim (fun x => (x.1, x.2.1, Sum.inl x.2.2))
        (Sum.elim (fun l => (l.1, l.2.1, Sum.inr (bif l.1 then Sum.inl l.2.2 else Sum.inr l.2.2)))
          fun l => (!l.1, l.2.1, Sum.inr (bif l.1 then Sum.inl l.2.2 else Sum.inr l.2.2)))
      invFun := fun y => match y with
        | (k, i, Sum.inl t) => Sum.inl (k, i, t)
        | (true, i, Sum.inr (Sum.inl u)) => Sum.inr (Sum.inl (true, i, u))
        | (false, i, Sum.inr (Sum.inr u)) => Sum.inr (Sum.inl (false, i, u))
        | (false, i, Sum.inr (Sum.inl u)) => Sum.inr (Sum.inr (true, i, u))
        | (true, i, Sum.inr (Sum.inr u)) => Sum.inr (Sum.inr (false, i, u))
      left_inv := by rintro (⟨_ | _, i, t⟩ | ⟨_ | _, i, u⟩ | ⟨_ | _, i, u⟩) <;> rfl
      right_inv := by rintro ⟨_ | _, i, t | u | u⟩ <;> rfl }
  let σ := (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr η η)).trans
    (slot.trans ((Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr τ)))
  refine ⟨σ, fun r y => ⟨hhe _ y, hhf _ y⟩, fun r x => horth _ x,
    fun r s => ⟨(hdual _ _).1, (hdual _ _).2.trans (if_congr η.injective.eq_iff rfl rfl)⟩,
    ?_, ?_, ?_, ?_, fun r x => hrad _ x⟩
  · set T := Submodule.span ℝ (Set.range (componentMatrix ι M) ∪
      Set.range (fun r => S.line (η r)) ∪ Set.range fun r => S.conjugate (η r))
    have hl : ∀ l, S.line l ∈ T := fun l =>
      Submodule.subset_span (Or.inl (Or.inr ⟨η.symm l, by simp⟩))
    have hc : ∀ (l : L) (p : ℕ) (v : Bool × ι × W.Res → ℝ),
        S.conjugate l = pairingSign n p • v → v ∈ T := fun l p v h => by
      have hv : v = pairingSign n p • S.conjugate l := by
        rw [h, smul_smul, pairingSign_mul_self, one_smul]
      rw [hv]
      exact T.smul_mem _ (Submodule.subset_span (Or.inr ⟨η.symm l, by simp⟩))
    have hm : ∀ k i t, componentVector k i (bif k then S.basis (Sum.inl t)
        else S.dual (Sum.inl t)) ∈ T := fun k i t =>
      Submodule.subset_span (Or.inl (Or.inl ⟨(k, i, t), hMrow (k, i, t)⟩))
    have hboth : ∀ (i : ι) g, componentVector true i (S.basis g) ∈ T ∧
        componentVector false i (S.dual g) ∈ T := by
      rintro i (t | u | u)
      · exact ⟨hm true i t, hm false i t⟩
      · exact ⟨hl (true, i, u), hc (true, i, u) _ _ rfl⟩
      · exact ⟨hc (false, i, u) _ _ rfl, hl (false, i, u)⟩
    have hA : ∀ i a, componentVector true i a ∈ T := fun i a => by
      rw [← S.basis.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun g _ => by rw [map_smul]; exact T.smul_mem _ (hboth i g).1
    have hB : ∀ i a, componentVector false i a ∈ T := fun i a => by
      have ha : a = ∑ g, (∑ s, a s * S.basis g s) • S.dual g := funext fun r => by
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        have : ∀ s, ∑ g, S.basis g s * S.dual g r = (Pi.single r (1 : ℝ) : W.Res → ℝ) s :=
            fun s => by
          conv_rhs => rw [← S.basis.sum_repr (Pi.single r (1 : ℝ))]
          simp [Splitting.dual, Finset.sum_apply, mul_comm]
        simp only [this, Pi.single_apply, mul_ite, mul_one, mul_zero]
        simp
      rw [ha, map_sum]
      exact Submodule.sum_mem _ fun g _ => by rw [map_smul]; exact T.smul_mem _ (hboth i g).2
    refine eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨⟨k, i, r⟩, rfl⟩
    rw [show Pi.basisFun ℝ _ (k, i, r) = componentVector k i (Pi.single r 1) from
      funext fun y => by
        obtain ⟨k', i', r'⟩ := y
        rw [Pi.basisFun_apply, componentVector_apply]
        by_cases h : k' = k ∧ i' = i
        · obtain ⟨rfl, rfl⟩ := h; simp [Pi.single_apply]
        · rw [if_neg h]
          exact Pi.single_eq_of_ne (fun e => h ⟨congrArg Prod.fst e,
            congrArg (fun z : Bool × ι × W.Res => z.2.1) e⟩) _]
    cases k
    exacts [hB i _, hA i _]
  · intro x
    refine iff_of_eq (congrArg Even ?_)
    rcases x with ⟨_ | _, i, t⟩ | r | r
    all_goals
      simp only [σ, slot, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
        Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Equiv.refl_apply,
        Prod.map, coordinateDegree, frameDegree, hτ]
    · rfl
    · rfl
    all_goals
      obtain ⟨_ | _, i, u⟩ := η r <;>
        simp [Splitting.lineDegree, Splitting.basisDegree] <;> ring
  · rw [Fintype.card_congr (η.subtypeEquiv
      (p := fun r => Even (S.lineDegree (η r))) (q := fun l => Even (S.lineDegree l))
      fun r => Iff.rfl)]
    have hiff : ∀ l : L, Even (S.lineDegree l) ↔ Odd (S.degree l.2.2) := by
      rintro ⟨_ | _, i, u⟩ <;> simp only [Splitting.lineDegree, Int.even_sub,
        Int.even_coe_nat, Int.not_even_one, ← Nat.not_even_iff_odd] <;> tauto
    let e₂ : {l : L // Odd (S.degree l.2.2)} ≃ Bool × {z : ι × S.Index // Odd (S.degree z.2)} :=
      ⟨fun l => (l.1.1, ⟨l.1.2, l.2⟩), fun z => ⟨(z.1, z.2.1), z.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr ((Equiv.subtypeEquivRight hiff).trans e₂), Fintype.card_prod,
      Fintype.card_bool]
    exact even_two_mul _
  · let π : Equiv.Perm (Fin (Fintype.card L)) := (η.trans
      (⟨fun l => (!l.1, l.2), fun l => (!l.1, l.2), fun l => by simp, fun l => by simp⟩ :
        L ≃ L)).trans η.symm
    let q : Matrix (Fin (Fintype.card L)) (Fin (Fintype.card L)) ℝ :=
      Matrix.of fun r s => actionValue W (S.line (η r)) (S.line (η s))
    have hq : ∀ r s, q r s * q r s = if s = π r then 1 else 0 := fun r s => by
      refine (hdiag (η r) (η s)).trans (if_congr ?_ rfl rfl)
      exact ⟨fun e => η.injective (e.trans (by simp [π])), fun e => by rw [e]; simp [π]⟩
    have hz : ∀ r s, s ≠ π r → q r s = 0 := fun r s h =>
      mul_self_eq_zero.1 ((hq r s).trans (if_neg h))
    show q * q.transpose = 1
    ext r r'
    rw [Matrix.mul_apply, Finset.sum_eq_single (π r)
      (fun s _ hs => by rw [hz r s hs, zero_mul]) fun h => absurd (Finset.mem_univ _) h,
      Matrix.one_apply, Matrix.transpose_apply]
    by_cases h : r = r'
    · subst h; rw [if_pos rfl, hq, if_pos rfl]
    · rw [if_neg h, hz r' (π r) (fun e => h (π.injective e)), mul_zero]

/-- **The data of a fibre integral along a reduction.** -/
theorem exists_frame (hM : IsResidualReduction W W' M) :
    ∃ (m : ℕ) (de : Fin m → ℤ) (e f : Fin m → Bool × ι × W.Res → ℝ)
      (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res),
    (∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0)) ∧
    (∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0) ∧
    (∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0) ∧
    Submodule.span ℝ (Set.range (componentMatrix ι M) ∪ Set.range e ∪ Set.range f) = ⊤ ∧
    (∀ x, Even (coordinateDegree W.deg (σ x)) ↔ Even (frameDegree W'.deg de x)) ∧
    Even (Fintype.card {r // Even (de r)}) ∧
    (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0 ∧
    ∀ r x, actionValue W (componentMatrix ι M x) (e r) = 0 ∧
      actionValue W (e r) (componentMatrix ι M x) = 0 := by
  obtain ⟨S⟩ := exists_splitting hM
  obtain ⟨σ, hdeg, horth, hdual, hspan, hpar, heven, hq, hrad⟩ := S.exists_frame (ι := ι) hM
  refine ⟨_, _, _, _, σ, hdeg, horth, hdual, hspan, hpar, heven, fun h0 => ?_, hrad⟩
  have h := congrArg Matrix.det hq
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
  exact zero_ne_one h

end QuantisationTheory.BVBFV
