/-
The Gaussian factor in two frames of a fibre.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Symplectic
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Normalisation

/-!
# A change of the frame of a fibre integral

A standard frame consists of vectors `M` that the action kills, lines `e₀` and isotropic
conjugates `f₀` that the action kills.  In another frame `M'`, `e`, `f` of the same kind of
fibre the lines are `A e₀` up to killed vectors and the rows of `M'` are `Θ M` up to conjugates.
So the Berezinian of the frame changes by the Berezinian of `Θ` times the square of that of `A`
and the Gaussian integral by the inverse of that of `A`: only that of `Θ` is left.

## Main results

* `QuantisationTheory.BVBFV.IsStandardFrame.exists_perm_degree`: the degrees of the lines are
  determined.
* `QuantisationTheory.BVBFV.gaussianFactor_frameChange`: the comparison.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Blocks

variable {α β T : Type} [Fintype α] [Fintype β] [Fintype T] [DecidableEq α] [DecidableEq β]
  [DecidableEq T]

/-- The absolute Berezinian of a matrix for a parity of its index. -/
def parityBerezinian (d : T → ℤ) (G : Matrix T T ℝ) : ℝ :=
  |(G.submatrix (fun x : {x // Even (d x)} => x.1) (fun x => x.1)).det| /
    |(G.submatrix (fun x : {x // Odd (d x)} => x.1) (fun x => x.1)).det|

/-- The absolute determinant does not see how rows and columns are numbered. -/
theorem abs_det_submatrix_equiv (A : Matrix T T ℝ) (a b : α ≃ T) :
    |(A.submatrix a b).det| = |A.det| := by
  rw [show A.submatrix a b = (A.submatrix a a).submatrix id (b.trans a.symm) from
      Matrix.ext fun x y => by simp, Matrix.det_permute', abs_mul, Matrix.det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (b.trans a.symm)) with h | h <;> simp [h]

/-- A part of a block triangular matrix. -/
theorem det_part_lowerTriangular (p : α ⊕ β → Prop) [DecidablePred p]
    (G : Matrix (α ⊕ β) (α ⊕ β) ℝ) (h : ∀ a b, G (Sum.inl a) (Sum.inr b) = 0) :
    (G.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det =
      (G.submatrix (fun a : {a // p (Sum.inl a)} => Sum.inl a.1) (fun a => Sum.inl a.1)).det *
        (G.submatrix (fun b : {b // p (Sum.inr b)} => Sum.inr b.1) (fun b => Sum.inr b.1)).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeSum (p := p)).symm,
    show (G.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).submatrix
        (Equiv.subtypeSum (p := p)).symm (Equiv.subtypeSum (p := p)).symm =
      Matrix.fromBlocks
        (G.submatrix (fun a : {a // p (Sum.inl a)} => Sum.inl a.1) (fun a => Sum.inl a.1)) 0
        (G.submatrix (fun b : {b // p (Sum.inr b)} => Sum.inr b.1) (fun a => Sum.inl a.1))
        (G.submatrix (fun b : {b // p (Sum.inr b)} => Sum.inr b.1) (fun b => Sum.inr b.1)) from ?_,
    Matrix.det_fromBlocks_zero₁₂]
  ext (a | a) (b | b) <;> simp [Equiv.subtypeSum, h]

/-- A part of a block triangular matrix, the other way. -/
theorem det_part_upperTriangular (p : α ⊕ β → Prop) [DecidablePred p]
    (G : Matrix (α ⊕ β) (α ⊕ β) ℝ) (h : ∀ b a, G (Sum.inr b) (Sum.inl a) = 0) :
    (G.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det =
      (G.submatrix (fun a : {a // p (Sum.inl a)} => Sum.inl a.1) (fun a => Sum.inl a.1)).det *
        (G.submatrix (fun b : {b // p (Sum.inr b)} => Sum.inr b.1) (fun b => Sum.inr b.1)).det := by
  have e := det_part_lowerTriangular p G.transpose fun a b => h b a
  rwa [← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix, ← Matrix.transpose_submatrix,
    Matrix.det_transpose, Matrix.det_transpose, Matrix.det_transpose] at e

/-- A part of the identity. -/
theorem det_part_one (q : α → Prop) [DecidablePred q] {G : Matrix α α ℝ} (h : G = 1) :
    (G.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)).det = 1 := by
  rw [h, Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]

end Blocks

variable {n : ℕ} {P : PolarisedManifold n}

section Forms

variable {ι : Type} [Fintype ι] [DecidableEq ι] (W : ResidualSpace P)

/-- The residual action as a bilinear form. -/
def actionForm : LinearMap.BilinForm ℝ (Bool × ι × W.Res → ℝ) :=
  LinearMap.mk₂ ℝ (actionValue W)
    (fun u v w => by
      simp only [actionValue, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun c v w => by
      simp only [actionValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun u v w => by
      simp only [actionValue, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)
    (fun c v w => by
      simp only [actionValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring)

theorem actionForm_apply (v w : Bool × ι × W.Res → ℝ) : actionForm W v w = actionValue W v w := rfl

omit [DecidableEq ι] in
theorem pairingForm_apply {ρ : Type} [Fintype ρ] (deg : ρ → ℕ) (v w : Bool × ι × ρ → ℝ) :
    pairingForm deg n v w = coordinatePairing n deg v w := rfl

omit [DecidableEq ι] in
/-- Homogeneous vectors pair only in degrees with sum `-1`. -/
theorem coordinatePairing_eq_zero_of_degree {v w : Bool × ι × W.Res → ℝ} {a b : ℤ}
    (hv : ∀ y, coordinateDegree W.deg y ≠ a → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ b → w y = 0) (h : a + b ≠ -1) :
    coordinatePairing n W.deg v w = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
  have key : ∀ k : Bool, v (k, i, r) * w (!k, i, r) = 0 := fun k => by
    by_cases hk : coordinateDegree W.deg (k, i, r) = a
    · rw [hw _ fun hk' => h ?_, mul_zero]
      rw [← hk, ← hk']
      cases k <;> simp [coordinateDegree]
    · rw [hv _ hk, zero_mul]
  rw [show v (false, i, r) * w (true, i, r) = 0 from key false,
    show v (true, i, r) * w (false, i, r) = 0 from key true, add_zero, mul_zero]

end Forms

/-- A **standard frame**: the rows of `M` pair by a signed involution, `e`, `f` are orthogonal to
them, isotropic and dual, everything is spanned, and the action kills `M` and `f`. -/
structure IsStandardFrame {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι]
    (W : ResidualSpace P) {m : ℕ} (d : X → ℤ) (de : Fin m → ℤ)
    (M : X → Bool × ι × W.Res → ℝ) (e f : Fin m → Bool × ι × W.Res → ℝ) (fl : X → X)
    (sg : X → ℝ) : Prop where
  degree_image : ∀ x y, coordinateDegree W.deg y ≠ d x → M x y = 0
  degree_line : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0
  degree_conjugate : ∀ r y, coordinateDegree W.deg y ≠ -1 - de r → f r y = 0
  degree_flip : ∀ x, d (fl x) = -1 - d x
  flip_bijective : Function.Bijective fl
  sign_ne_zero : ∀ x, sg x ≠ 0
  pairing_image : ∀ x y, coordinatePairing n W.deg (M x) (M y) = if y = fl x then sg x else 0
  orth : ∀ r x, coordinatePairing n W.deg (e r) (M x) = 0 ∧
    coordinatePairing n W.deg (f r) (M x) = 0
  dual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
    coordinatePairing n W.deg (e r) (f s) = (if r = s then 1 else 0) ∧
    coordinatePairing n W.deg (f r) (f s) = 0
  span_top : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤
  kills_image : ∀ x v, actionValue W (M x) v = 0 ∧ actionValue W v (M x) = 0
  kills_conjugate : ∀ r v, actionValue W (f r) v = 0 ∧ actionValue W v (f r) = 0

variable {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι] {W : ResidualSpace P} {m : ℕ}
  {d : X → ℤ} {de : Fin m → ℤ} {M : X → Bool × ι × W.Res → ℝ}
  {e f : Fin m → Bool × ι × W.Res → ℝ} {fl : X → X} {sg : X → ℝ}

/-- The coefficient on `M x` of a vector. -/
def imageCoefficient (M : X → Bool × ι × W.Res → ℝ) (fl : X → X) (sg : X → ℝ)
    (v : Bool × ι × W.Res → ℝ) (x : X) : ℝ :=
  coordinatePairing n W.deg v (M (fl x)) / sg x

variable (h : IsStandardFrame W d de M e f fl sg)

include h

/-- **Every vector in a standard frame.** -/
theorem IsStandardFrame.expansion (v : Bool × ι × W.Res → ℝ) :
    v = ∑ x, imageCoefficient M fl sg v x • M x +
      (∑ r, coordinatePairing n W.deg v (f r) • e r +
        ∑ r, coordinatePairing n W.deg v (e r) • f r) := by
  let F : (Bool × ι × W.Res → ℝ) →ₗ[ℝ] Bool × ι × W.Res → ℝ :=
    ∑ x, ((sg x)⁻¹ • (pairingForm W.deg n).flip (M (fl x))).smulRight (M x) +
      (∑ r, ((pairingForm W.deg n).flip (f r)).smulRight (e r) +
        ∑ r, ((pairingForm W.deg n).flip (e r)).smulRight (f r))
  have hF : ∀ w, F w = ∑ x, imageCoefficient M fl sg w x • M x +
      (∑ r, coordinatePairing n W.deg w (f r) • e r +
        ∑ r, coordinatePairing n W.deg w (e r) • f r) := fun w => by
    simp [F, imageCoefficient, pairingForm_apply, div_eq_inv_mul]
  suffices Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) ≤
      LinearMap.eqLocus F LinearMap.id from
    ((this (h.span_top ▸ Submodule.mem_top (x := v))).symm.trans (hF v))
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩) <;> show F _ = _ <;> rw [hF]
  · rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun r => coordinatePairing n W.deg (M x) (f r)
      • e r)
      fun r _ => by rw [coordinatePairing_symm, (h.orth r x).2, zero_smul],
      Finset.sum_eq_zero (s := Finset.univ) (f := fun r => coordinatePairing n W.deg (M x) (e r) •
          f r)
      fun r _ => by rw [coordinatePairing_symm, (h.orth r x).1, zero_smul], add_zero, add_zero,
      Finset.sum_eq_single x]
    · rw [imageCoefficient, h.pairing_image, if_pos rfl, div_self (h.sign_ne_zero x), one_smul]
      rfl
    · intro y _ hy
      rw [imageCoefficient, h.pairing_image, if_neg fun e => hy (h.flip_bijective.1 e), zero_div,
        zero_smul]
    · simp
  · rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun x => imageCoefficient M fl sg (e r) x • M x)
      fun x _ => by rw [imageCoefficient, (h.orth r _).1, zero_div, zero_smul]]
    simp [fun s => (h.dual r s).1, fun s => (h.dual r s).2.1]
  · rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun x => imageCoefficient M fl sg (f r) x • M x)
      fun x _ => by rw [imageCoefficient, (h.orth r _).2, zero_div, zero_smul]]
    simp [fun s => (h.dual r s).2.2, fun s => (coordinatePairing_symm (n := n) W.deg (f r) (e
        s)).trans
      (h.dual s r).2.1]

/-- The action sees only the parts along the lines. -/
theorem IsStandardFrame.actionValue_eq (v w : Bool × ι × W.Res → ℝ) :
    actionValue W v w = ∑ r, ∑ s, coordinatePairing n W.deg v (f r) *
      coordinatePairing n W.deg w (f s) * actionValue W (e r) (e s) := by
  conv_lhs => rw [← actionForm_apply, h.expansion v, h.expansion w]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, actionForm_apply, smul_eq_mul, fun x v => (h.kills_image x v).1,
    fun x v => (h.kills_image x v).2, fun r v => (h.kills_conjugate r v).1,
    fun r v => (h.kills_conjugate r v).2, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- **A vector that the action kills has no part along the lines.** -/
theorem IsStandardFrame.pairing_conjugate_eq_zero
    (hq : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0) {v : Bool × ι × W.Res → ℝ}
    (hv : ∀ w, actionValue W v w = 0) (r : Fin m) : coordinatePairing n W.deg v (f r) = 0 := by
  let a : Fin m → ℝ := fun r => coordinatePairing n W.deg v (f r)
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hq (v := a) (funext fun s => ?_)) r
  refine Eq.trans ?_ (hv (e s))
  rw [h.actionValue_eq v (e s)]
  simp [Matrix.vecMul, dotProduct, a, fun s' => (h.dual s s').2.1]

variable {m' : ℕ} {X' : Type} [Fintype X'] {de' : Fin m' → ℤ}
  {M' : X' → Bool × ι × W.Res → ℝ} {e' f' : Fin m' → Bool × ι × W.Res → ℝ}

/-- The action on other lines is a congruence. -/
theorem IsStandardFrame.actionMatrix_eq (e' : Fin m' → Bool × ι × W.Res → ℝ) :
    (Matrix.of fun r s => actionValue W (e' r) (e' s)) =
      (Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f s)) *
        (Matrix.of fun r s => actionValue W (e r) (e s)) *
        (Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f s)).transpose := by
  ext r s
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, h.actionValue_eq (e' r),
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **The lines of a fibre have determined degrees.** -/
theorem IsStandardFrame.exists_perm_degree {e' : Fin m → Bool × ι × W.Res → ℝ} {de' : Fin m → ℤ}
    (hdeg : ∀ r y, coordinateDegree W.deg y ≠ de' r → e' r y = 0)
    (hdet : (Matrix.of fun r s => actionValue W (e' r) (e' s)).det ≠ 0) :
    (∃ π : Fin m ≃ Fin m, ∀ r, de' r = de (π r)) ∧
      (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0 ∧
      (Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f s)).det ≠ 0 := by
  rw [h.actionMatrix_eq e', Matrix.det_mul, Matrix.det_mul] at hdet
  have hA := left_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  refine ⟨?_, right_ne_zero_of_mul (left_ne_zero_of_mul hdet), hA⟩
  rw [Matrix.det_apply] at hA
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  refine ⟨π.symm, fun r => by_contra fun hne => hπ ?_⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ (π.symm r)), smul_zero]
  rw [Equiv.apply_symm_apply, Matrix.of_apply,
    coordinatePairing_eq_zero_of_degree W (hdeg r) (h.degree_conjugate _) (by omega)]

variable (hq : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0) (ν : X' ≃ X)
  {d' : X' → ℤ} (hν : ∀ x, d (ν x) = d' x)
  (σ₀ : X ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
  (σ : X' ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)

include hq hν

/-- **Two frames give the same Gaussian factor up to the Berezinian of the images.** -/
theorem gaussianFactor_frameChange {de' : Fin m → ℤ} {e' f' : Fin m → Bool × ι × W.Res → ℝ}
    (π : Fin m ≃ Fin m) (hπ : ∀ r, de' r = de (π r))
    (hpar₀ : ∀ z, Even (coordinateDegree W.deg (σ₀ z)) ↔
      Even (Sum.elim d (Sum.elim de fun r => -1 - de r) z))
    (hpar : ∀ z, Even (coordinateDegree W.deg (σ z)) ↔
      Even (Sum.elim d' (Sum.elim de' fun r => -1 - de' r) z))
    (hdimg : ∀ x y, coordinateDegree W.deg y ≠ d' x → M' x y = 0)
    (hkills : ∀ x v, actionValue W (M' x) v = 0)
    (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de' r → e' r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de' r → f' r y = 0))
    (horth : ∀ r x, coordinatePairing n W.deg (e' r) (M' x) = 0 ∧
      coordinatePairing n W.deg (f' r) (M' x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e' r) (e' s) = 0 ∧
      coordinatePairing n W.deg (e' r) (f' s) = if r = s then 1 else 0)
    (hA : (Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f s)).det ≠ 0)
    (hΘ : (Matrix.of fun x x' => imageCoefficient M fl sg (M' x) (ν x')).det ≠ 0) :
    gaussianNormalisation de' (Matrix.of fun r s => actionValue W (e' r) (e' s)) 1 *
        (Real.sqrt (parityBerezinian (Sum.elim d' (Sum.elim de' fun r => -1 - de' r))
          (Matrix.of fun z z' => Sum.elim M' (Sum.elim e' f') z (σ z'))) : ℂ) =
      gaussianNormalisation de (Matrix.of fun r s => actionValue W (e r) (e s)) 1 *
        (Real.sqrt (parityBerezinian (Sum.elim d (Sum.elim de fun r => -1 - de r))
          (Matrix.of fun z z' => Sum.elim M (Sum.elim e f) z (σ₀ z'))) : ℂ) *
        (Real.sqrt (parityBerezinian d'
          (Matrix.of fun x x' => imageCoefficient M fl sg (M' x) (ν x'))) : ℂ) := by
  let R : X ⊕ Fin m ⊕ Fin m → Bool × ι × W.Res → ℝ := Sum.elim M (Sum.elim e f)
  let R' : X' ⊕ Fin m ⊕ Fin m → Bool × ι × W.Res → ℝ := Sum.elim M' (Sum.elim e' f')
  let deg' : X' ⊕ Fin m ⊕ Fin m → ℤ := Sum.elim d' (Sum.elim de' fun r => -1 - de' r)
  let τ : X' ⊕ Fin m ⊕ Fin m ≃ X ⊕ Fin m ⊕ Fin m := ν.sumCongr (π.sumCongr π)
  have hτ : ∀ z, Sum.elim d (Sum.elim de fun r => -1 - de r) (τ z) = deg' z := by
    rintro (x | r | r) <;> simp [τ, deg', hν, hπ]
  let co : (Bool × ι × W.Res → ℝ) → X' ⊕ Fin m ⊕ Fin m → ℝ := fun v =>
    Sum.elim (fun x => imageCoefficient M fl sg v (ν x))
      (Sum.elim (fun r => coordinatePairing n W.deg v (f (π r)))
        fun r => coordinatePairing n W.deg v (e (π r)))
  let G : Matrix (X' ⊕ Fin m ⊕ Fin m) (X' ⊕ Fin m ⊕ Fin m) ℝ := Matrix.of fun z => co (R' z)
  let A : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f (π s))
  have hAdet : A.det ≠ 0 := by
    rw [show A = (Matrix.of fun r s => coordinatePairing n W.deg (e' r) (f s)).submatrix id π from
      rfl, Matrix.det_permute']
    exact mul_ne_zero (by simp) hA
  have hR : Matrix.of (fun z z' => R' z (σ z')) =
      G * Matrix.of (fun z z' => R (τ z) (σ z')) := by
    ext z z'
    refine (congrFun (h.expansion (R' z)) (σ z')).trans ?_
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_sum_type, G, co, τ, R, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rw [ν.sum_comp fun x => imageCoefficient M fl sg (R' z) x * M x (σ z'),
      π.sum_comp fun r => coordinatePairing n W.deg (R' z) (f r) * e r (σ z'),
      π.sum_comp fun r => coordinatePairing n W.deg (R' z) (e r) * f r (σ z')]
  have hRdeg : ∀ z y, coordinateDegree W.deg y ≠ deg' z → R' z y = 0 := by
    rintro (x | r | r) y hy
    exacts [hdimg x y hy, (hdeg r y).1 hy, (hdeg r y).2 hy]
  have hG : ∀ z z', G z z' ≠ 0 → deg' z = deg' z' := by
    intro z z' hz
    by_contra hne
    apply hz
    rcases z' with x | r | r
    · show imageCoefficient M fl sg (R' z) (ν x) = 0
      rw [imageCoefficient, coordinatePairing_eq_zero_of_degree W (hRdeg z) (h.degree_image _) (by
        rw [h.degree_flip, hν]; simp [deg'] at hne ⊢; omega), zero_div]
    · show coordinatePairing n W.deg (R' z) (f (π r)) = 0
      exact coordinatePairing_eq_zero_of_degree W (hRdeg z) (h.degree_conjugate _) (by
        rw [← hπ]; simp [deg'] at hne ⊢; omega)
    · show coordinatePairing n W.deg (R' z) (e (π r)) = 0
      exact coordinatePairing_eq_zero_of_degree W (hRdeg z) (h.degree_line _) (by
        rw [← hπ]; simp [deg'] at hne ⊢; omega)
  have hM'f : ∀ x r, coordinatePairing n W.deg (M' x) (f r) = 0 :=
    fun x r => h.pairing_conjugate_eq_zero hq (hkills x) r
  -- a column operation makes the change triangular
  let Φ : Matrix (Fin m) X' ℝ := Matrix.of fun r x => imageCoefficient M fl sg (e' r) (ν x)
  let B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => coordinatePairing n W.deg (e' r) (e (π s))
  let C : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => coordinatePairing n W.deg (f' r) (f (π s))
  let K : Matrix (Fin m) (Fin m) ℝ := C * A⁻¹
  let w : Fin m → Bool × ι × W.Res → ℝ := fun r => f' r - ∑ s, K r s • e' s
  have hKA : K * A = C := Matrix.nonsing_inv_mul_cancel_right A C (isUnit_iff_ne_zero.2 hAdet)
  have hwf : ∀ r s, coordinatePairing n W.deg (w r) (f s) = 0 := fun r s => by
    obtain ⟨s, rfl⟩ := π.surjective s
    show pairingForm W.deg n (w r) (f (π s)) = 0
    simp only [w, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, pairingForm_apply]
    exact sub_eq_zero.2 (congrFun (congrFun hKA r) s).symm
  have hwM : ∀ r x, coordinatePairing n W.deg (w r) (M x) = 0 := by
    intro r
    let v : X' → ℝ := fun x' => coordinatePairing n W.deg (w r) (M (ν x'))
    have hv : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hΘ (funext fun x => by
      have h0 : pairingForm W.deg n (w r) (M' x) = 0 := by
        simp [w, pairingForm_apply, (horth r x).2, fun s => (horth s x).1]
      rw [h.expansion (M' x)] at h0
      simp only [map_add, map_sum, map_smul, pairingForm_apply, hM'f, hwf, smul_eq_mul,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
      rw [← ν.sum_comp] at h0
      simpa [Matrix.mulVec, dotProduct, v] using h0)
    intro x
    obtain ⟨x', rfl⟩ := ν.surjective x
    exact congrFun hv x'
  let U : Matrix (X' ⊕ Fin m ⊕ Fin m) (X' ⊕ Fin m ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 0
      (Matrix.of fun z x => Sum.elim (fun r => -(A⁻¹ * Φ) r x) (fun _ => 0) z)
      (Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1)
  have hU : ∀ (p : X' ⊕ Fin m ⊕ Fin m → Prop) [DecidablePred p],
      (U.submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det = 1 := fun p _ => by
    have h₁ : U.submatrix Sum.inl Sum.inl = 1 := rfl
    have h₂ : U.submatrix Sum.inr Sum.inr = Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 := rfl
    refine (det_part_lowerTriangular p U fun a b => rfl).trans ?_
    refine (congrArg₂ (· * ·) (det_part_one (fun a => p (Sum.inl a)) h₁) ?_).trans (one_mul 1)
    refine ((congrArg Matrix.det (congrArg (fun V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ =>
      V.submatrix (fun b : {b // p (Sum.inr b)} => b.1) (fun b => b.1)) h₂)).trans
        (det_part_upperTriangular (fun b => p (Sum.inr b)) _ fun a b => rfl)).trans ?_
    exact (congrArg₂ (· * ·) (det_part_one (fun a => p (Sum.inr (Sum.inl a))) rfl)
      (det_part_one (fun a => p (Sum.inr (Sum.inr a))) rfl)).trans (one_mul 1)
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hAdet)
  have hcoord : ∀ z, (∀ x, (G * U) z (Sum.inl x) =
      G z (Sum.inl x) - ∑ r, G z (Sum.inr (Sum.inl r)) * (A⁻¹ * Φ) r x) ∧
      (∀ s, (G * U) z (Sum.inr (Sum.inl s)) = G z (Sum.inr (Sum.inl s))) ∧
      ∀ s, (G * U) z (Sum.inr (Sum.inr s)) =
        G z (Sum.inr (Sum.inr s)) - ∑ r, G z (Sum.inr (Sum.inl r)) * (A⁻¹ * B) r s := fun z => by
    refine ⟨fun x => ?_, fun s => ?_, fun s => ?_⟩ <;>
      simp [Matrix.mul_apply, U, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg, add_comm]
  have hcancel : ∀ {β : Type} (Z : Matrix (Fin m) β ℝ) r x,
      ∑ u, A r u * (A⁻¹ * Z) u x = Z r x := fun Z r x => by
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
  have hrowK : ∀ {β : Type} (Z : Matrix (Fin m) β ℝ) r x,
      ∑ u, C r u * (A⁻¹ * Z) u x = ∑ u, K r u * Z u x := fun Z r x => by
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_assoc]
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => coordinatePairing n W.deg (w r) (e (π s))
  have hblocks : ∀ (p : X' ⊕ Fin m ⊕ Fin m → Prop) [DecidablePred p],
      ((G * U).submatrix (fun x : {x // p x} => x.1) (fun x => x.1)).det =
        ((Matrix.of fun x x' => imageCoefficient M fl sg (M' x) (ν x')).submatrix
          (fun a : {a // p (Sum.inl a)} => a.1) (fun a => a.1)).det *
        ((A.submatrix (fun a : {a // p (Sum.inr (Sum.inl a))} => a.1) (fun a => a.1)).det *
          (D.submatrix (fun a : {a // p (Sum.inr (Sum.inr a))} => a.1) (fun a => a.1)).det) := by
    intro p _
    rw [det_part_upperTriangular p (G * U),
      show ((G * U).submatrix (fun b : {b // p (Sum.inr b)} => Sum.inr b.1)
          fun b : {b // p (Sum.inr b)} => Sum.inr b.1) =
        ((G * U).submatrix Sum.inr Sum.inr).submatrix (fun b : {b // p (Sum.inr b)} => b.1)
          (fun b : {b // p (Sum.inr b)} => b.1) from rfl,
      det_part_lowerTriangular (fun b => p (Sum.inr b)) ((G * U).submatrix Sum.inr Sum.inr) ?_]
    · refine congrArg₂ (· * ·) (congrArg Matrix.det (Matrix.ext fun x x' => ?_))
        (congrArg₂ (· * ·) (congrArg Matrix.det (Matrix.ext fun r s => ?_))
          (congrArg Matrix.det (Matrix.ext fun r s => ?_)))
      · show (G * U) (Sum.inl x.1) (Sum.inl x'.1) = _
        rw [(hcoord _).1, Finset.sum_eq_zero fun r _ => by
          show coordinatePairing n W.deg (M' x.1) (f (π r)) * _ = 0
          rw [hM'f, zero_mul], sub_zero]
        rfl
      · show (G * U) (Sum.inr (Sum.inl r.1)) (Sum.inr (Sum.inl s.1)) = _
        rw [(hcoord _).2.1]; rfl
      · show (G * U) (Sum.inr (Sum.inr r.1)) (Sum.inr (Sum.inr s.1)) = _
        rw [(hcoord _).2.2]
        show coordinatePairing n W.deg (f' r.1) (e (π s.1)) -
          ∑ u, C r.1 u * (A⁻¹ * B) u s.1 = pairingForm W.deg n (w r.1) (e (π s.1))
        rw [hrowK]
        simp [w, pairingForm_apply, B]
    · intro r s
      show (G * U) (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inr s)) = 0
      rw [(hcoord _).2.2]
      exact sub_eq_zero.2 (hcancel B r s).symm
    · rintro (r | r) x
      · rw [(hcoord _).1]
        exact sub_eq_zero.2 (hcancel Φ r x).symm
      · rw [(hcoord _).1]
        show imageCoefficient M fl sg (f' r) (ν x) - ∑ u, C r u * (A⁻¹ * Φ) u x = 0
        rw [hrowK]
        refine Eq.trans ?_ (zero_div (sg (ν x)))
        rw [← hwM r (fl (ν x)), ← pairingForm_apply]
        simp [w, pairingForm_apply, Φ, imageCoefficient, sub_div, Finset.sum_div, mul_div_assoc]
  -- the conjugate block is inverse to the lines
  have hAD : A * D.transpose = 1 := by
    ext r s
    refine Eq.trans ?_ (show pairingForm W.deg n (e' r) (w s) = (1 : Matrix _ _ ℝ) r s from by
      simp only [w, map_sub, map_sum, map_smul]
      simp [pairingForm_apply, fun u => (hdual r u).1, (hdual r s).2, Matrix.one_apply])
    conv_rhs => rw [h.expansion (w s)]
    simp only [map_sum, map_smul, hwf, imageCoefficient, hwM,
      zero_div, zero_smul, Finset.sum_const_zero, zero_add]
    rw [← π.sum_comp fun u => coordinatePairing n W.deg (w s) (e u) • pairingForm W.deg n (e' r) (f
        u),
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hApres : ∀ r s, A r s ≠ 0 → de' r = de' s := fun r s hrs => by
    simpa [deg'] using hG (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s)) hrs
  have hDA : ∀ p : Fin m → Prop, [DecidablePred p] → (∀ r s, de' r = de' s → (p r ↔ p s)) →
      (A.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det *
        (D.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det = 1 := fun p _ hp => by
    rw [← Matrix.det_transpose (D.submatrix _ _), Matrix.transpose_submatrix, ← Matrix.det_mul,
      ← submatrix_mul_of_preserves_left A D.transpose p
        fun i k hi hik => (hp i k (hApres i k hik)).1 hi, hAD,
      Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
  -- the two parities
  set Θ : Matrix X' X' ℝ := Matrix.of fun x x' => imageCoefficient M fl sg (M' x) (ν x') with hΘdef
  let N₀ : Matrix (X ⊕ Fin m ⊕ Fin m) (X ⊕ Fin m ⊕ Fin m) ℝ := Matrix.of fun z z' => R z (σ₀ z')
  have hpart : ∀ Q : ℤ → Prop, [DecidablePred Q] →
      (∀ z, Q (Sum.elim d (Sum.elim de fun r => -1 - de r) (σ₀.symm (σ z))) ↔ Q (deg' z)) →
      |((Matrix.of fun z z' => R' z (σ z')).submatrix
          (fun x : {x // Q (deg' x)} => x.1) (fun x => x.1)).det| =
        |(Θ.submatrix (fun a : {a // Q (d' a)} => a.1) (fun a => a.1)).det| *
          (|(A.submatrix (fun a : {a // Q (de' a)} => a.1) (fun a => a.1)).det| *
            |(D.submatrix (fun a : {a // Q (-1 - de' a)} => a.1) (fun a => a.1)).det|) *
          |(N₀.submatrix (fun x : {x // Q (Sum.elim d (Sum.elim de fun r => -1 - de r) x)} => x.1)
            (fun x => x.1)).det| := by
    intro Q _ hQ
    have hpre : ∀ i k, Q (deg' i) → G i k ≠ 0 → Q (deg' k) := fun i k hi hik => hG i k hik ▸ hi
    rw [hR, submatrix_mul_of_preserves_left G _ (fun x => Q (deg' x)) hpre, Matrix.det_mul, abs_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · have e := hblocks fun x => Q (deg' x)
      rw [submatrix_mul_of_preserves_left G U (fun x => Q (deg' x)) hpre, Matrix.det_mul,
        hU fun x => Q (deg' x), mul_one] at e
      rw [e, abs_mul, abs_mul]
      rfl
    · refine (congrArg (fun V : Matrix _ _ ℝ => |V.det|) (Matrix.ext fun x y => ?_)).trans
        (abs_det_submatrix_equiv
          (N₀.submatrix (fun x : {x // Q (Sum.elim d (Sum.elim de fun r => -1 - de r) x)} => x.1)
            (fun x => x.1))
          (τ.subtypeEquiv fun z => by rw [hτ])
          ((σ.trans σ₀.symm).subtypeEquiv fun z => (hQ z).symm))
      exact congrArg (R (τ x.1)) (σ₀.apply_symm_apply _).symm
  have heven : ∀ z, Even (Sum.elim d (Sum.elim de fun r => -1 - de r) (σ₀.symm (σ z))) ↔
      Even (deg' z) := fun z => by
    rw [← hpar₀, Equiv.apply_symm_apply]; exact hpar z
  set Ae := (A.submatrix (fun a : {a // Even (de' a)} => a.1) (fun a => a.1)).det with hAe
  set Ao := (A.submatrix (fun a : {a // Odd (de' a)} => a.1) (fun a => a.1)).det with hAo
  have hswap : ∀ (p q : Fin m → Prop) [DecidablePred p] [DecidablePred q], (∀ r, p r ↔ q r) →
      (D.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
        (D.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)).det := fun p q _ _ hpq =>
    (Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight hpq)
      (D.submatrix (fun a : {a // q a} => a.1) (fun a => a.1)))
  have hDe := hDA (fun r => Even (de' r)) fun r s h => by rw [h]
  have hDo := hDA (fun r => Odd (de' r)) fun r s h => by rw [h]
  have hAe0 : Ae ≠ 0 := left_ne_zero_of_mul (hDe.trans_ne one_ne_zero)
  have hAo0 : Ao ≠ 0 := left_ne_zero_of_mul (hDo.trans_ne one_ne_zero)
  have hBer : parityBerezinian deg' (Matrix.of fun z z' => R' z (σ z')) =
      (|Ae| / |Ao|) ^ 2 * (parityBerezinian d' Θ *
        parityBerezinian (Sum.elim d (Sum.elim de fun r => -1 - de r)) N₀) := by
    rw [parityBerezinian, hpart Even heven,
      hpart Odd fun z => by simpa only [← Int.not_even_iff_odd] using not_congr (heven z),
      hswap (fun r => Even (-1 - de' r)) (fun r => Odd (de' r))
        fun r => by simp [Int.even_sub, Int.not_even_iff_odd],
      hswap (fun r => Odd (-1 - de' r)) (fun r => Even (de' r))
        fun r => by simp [Int.odd_sub],
      eq_inv_of_mul_eq_one_right hDe, eq_inv_of_mul_eq_one_right hDo, abs_inv, abs_inv,
      parityBerezinian, parityBerezinian]
    rw [← hAe, ← hAo]
    field_simp
  have hq₀ : ∀ r s, actionValue W (e (π r)) (e (π s)) =
      koszulSign ℝ (de' r) (de' s) * actionValue W (e (π s)) (e (π r)) := fun r s => by
    rw [hπ, hπ]; exact actionValue_symm W _ _ (h.degree_line _) (h.degree_line _)
  have hgauss := gaussianNormalisation_congr de'
    (q := Matrix.of fun r s => actionValue W (e (π r)) (e (π s))) (P := A.transpose) hq₀
    (fun r s hrs => (hApres s r hrs).symm) (by rwa [Matrix.det_transpose]) 1
  have hqq : A.transpose.transpose * (Matrix.of fun r s => actionValue W (e (π r)) (e (π s))) *
      A.transpose = Matrix.of fun r s => actionValue W (e' r) (e' s) := by
    rw [h.actionMatrix_eq e', Matrix.transpose_transpose]
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, A]
    rw [π.sum_comp fun u => (∑ v, coordinatePairing n W.deg (e' r) (f (π v)) *
      actionValue W (e (π v)) (e u)) * coordinatePairing n W.deg (e' s) (f u)]
    exact Finset.sum_congr rfl fun u _ => congrArg (· * _)
      (π.sum_comp fun v => coordinatePairing n W.deg (e' r) (f v) * actionValue W (e v) (e u))
  have hre : gaussianNormalisation de' (Matrix.of fun r s => actionValue W (e (π r)) (e (π s))) 1 =
      gaussianNormalisation de (Matrix.of fun r s => actionValue W (e r) (e s)) 1 := by
    rw [show de' = de ∘ π from funext hπ]
    exact gaussianNormalisation_reindex π de (Matrix.of fun r s => actionValue W (e r) (e s)) 1
  have htr : ∀ (p : Fin m → Prop) [DecidablePred p],
      (A.transpose.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det =
        (A.submatrix (fun a : {a // p a} => a.1) (fun a => a.1)).det := fun p _ =>
    (congrArg Matrix.det (Matrix.transpose_submatrix A _ _).symm).trans (Matrix.det_transpose _)
  rw [hqq, hre, htr, htr] at hgauss
  have hnn : ∀ {T : Type} [Fintype T] (d : T → ℤ) (G : Matrix T T ℝ), 0 ≤ parityBerezinian d G :=
    fun d G => div_nonneg (abs_nonneg _) (abs_nonneg _)
  show _ * (Real.sqrt (parityBerezinian deg' (Matrix.of fun z z' => R' z (σ z'))) : ℂ) = _
  rw [hBer, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (hnn _ _), Complex.ofReal_mul, ← mul_assoc, hgauss, Complex.ofReal_mul]
  ring

end QuantisationTheory.BVBFV
