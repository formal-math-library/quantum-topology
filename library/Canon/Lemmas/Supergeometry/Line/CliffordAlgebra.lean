import Canon.Lemmas.Supergeometry.Line.GreenForm
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs

/-!
# The Clifford algebras of objects of dimension `1|1`

## Main definitions

* `Supermanifold.pointSign`: the change of the sign of spinors on a point.

## Main results

* `Supermanifold.LineObject.IsCliffordAlgebra.existsUnique_linearEquiv`: they are unique up to
  exactly one isomorphism.
* `Supermanifold.isCliffordAlgebra_complex`: the field of complex numbers is one of them.
-/

open TopologicalSpace
open CliffordAlgebra (ι)

noncomputable section

universe u

/-- The Clifford algebra of a line with the form `-r²` is the field of complex numbers. -/
theorem CliffordAlgebra.exists_equiv_complex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : QuadraticForm ℝ E} (e : ℝ ≃ₗ[ℝ] E) (h : ∀ r, Q (e r) = -r ^ 2) :
    ∃ φ : CliffordAlgebra Q ≃ₐ[ℝ] ℂ, ∀ a, φ (ι Q a) = e.symm a • Complex.I := by
  let σ : CliffordAlgebraComplex.Q.IsometryEquiv Q :=
    { e with map_app' := fun r => (h r).trans (congrArg (-·) (sq r)) }
  refine ⟨(equivOfIsometry σ).symm.trans CliffordAlgebraComplex.equiv, fun a => ?_⟩
  obtain ⟨r, rfl⟩ := e.surjective a
  have h : (equivOfIsometry σ).symm (ι Q (e r)) = ι CliffordAlgebraComplex.Q r :=
    (AlgEquiv.symm_apply_eq _).2 (map_apply_ι σ.toIsometry r).symm
  rw [AlgEquiv.trans_apply, h, CliffordAlgebraComplex.equiv_apply,
    CliffordAlgebraComplex.toComplex_ι, e.symm_apply_apply]

/-- The Clifford algebra of a form with the value one is not the field of complex numbers, in which
only real numbers have the square one. -/
theorem CliffordAlgebra.isEmpty_equiv_complex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : QuadraticForm ℝ E} {a : E} (ha : Q a = 1) :
    IsEmpty (CliffordAlgebra Q ≃ₐ[ℝ] ℂ) := ⟨fun φ => by
  have h : φ (ι Q a) * φ (ι Q a) = 1 := by rw [← map_mul, ι_sq_scalar, ha, map_one, map_one]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ι Q a = algebraMap ℝ _ s := by
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact ⟨1, φ.injective (by rw [h, map_one, map_one])⟩
    · exact ⟨-1, φ.injective (by rw [h, map_neg, map_one, map_neg, map_one])⟩
  have h' := congrArg involute hs
  rw [involute_ι, AlgHom.commutes, ← hs, neg_eq_iff_add_eq_zero, ← two_smul ℝ,
    smul_eq_zero_iff_right two_ne_zero] at h'
  rw [h', map_zero, mul_zero] at h
  exact zero_ne_one h⟩

namespace Supermanifold

namespace LineObject

variable {S : Supermanifold.{u}} {Y : LineObject S}

instance [IsEmpty Y.core.space] : Subsingleton Y.Spinor :=
  ⟨fun _ _ => Subtype.ext (Y.core.ext_chartEval fun y => isEmptyElim y)⟩

theorem IsGreenForm.isCliffordAlgebra {Q : QuadraticForm ℝ Y.Spinor} (hQ : Y.IsGreenForm Q) :
    Y.IsCliffordAlgebra (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q) :=
  ⟨Q, .refl ℝ _, hQ, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem IsCliffordAlgebra.nonempty_algEquiv {A : Type u} [Ring A] [Algebra ℝ A]
    {j : Y.Spinor →ₗ[ℝ] A} (h : Y.IsCliffordAlgebra (.mul ℝ A) 1 j) {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) : Nonempty (CliffordAlgebra Q ≃ₐ[ℝ] A) := by
  obtain ⟨Q', φ, hQ', h1, hm, -⟩ := h
  obtain rfl := (Y.existsUnique_isGreenForm hQ.1).unique hQ hQ'
  exact ⟨.ofLinearEquiv φ h1 hm⟩

namespace IsCliffordAlgebra

variable {A A' : Type u} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
  {m : A →ₗ[ℝ] A →ₗ[ℝ] A} {e : A} {j : Y.Spinor →ₗ[ℝ] A} {m' : A' →ₗ[ℝ] A' →ₗ[ℝ] A'} {e' : A'}
  {j' : Y.Spinor →ₗ[ℝ] A'}

/-- The square of a spinor is its value in the form of the object. -/
theorem mul_self (h : Y.IsCliffordAlgebra m e j) {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) (a : Y.Spinor) : m (j a) (j a) = Q a • e := by
  obtain ⟨Q', φ, hQ', h1, hm, hι⟩ := h
  obtain rfl := (Y.existsUnique_isGreenForm hQ.1).unique hQ hQ'
  rw [← hι, ← hm, CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, map_smul, h1]

/-- The anticommutator of two spinors is their value in the polar form. -/
theorem eq_polar (h : Y.IsCliffordAlgebra m e j) {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) {a b : Y.Spinor} {r : ℝ}
    (hr : m (j a) (j b) + m (j b) (j a) = r • e) : r = QuadraticMap.polar Q a b := by
  obtain ⟨Q', φ, hQ', rfl, hm, hι⟩ := h
  obtain rfl := (Y.existsUnique_isGreenForm hQ.1).unique hQ hQ'
  rw [← hι, ← hι, ← hm, ← hm, ← map_add, CliffordAlgebra.ι_mul_ι_add_swap, ← map_smul,
    ← Algebra.algebraMap_eq_smul_one] at hr
  exact ((algebraMap ℝ _).injective (φ.injective hr)).symm

/-- There is exactly one isomorphism between two Clifford algebras of an object. -/
theorem existsUnique_linearEquiv (h : Y.IsCliffordAlgebra m e j)
    (h' : Y.IsCliffordAlgebra m' e' j') :
    ∃! φ : A ≃ₗ[ℝ] A', φ e = e' ∧ (∀ a b, φ (m a b) = m' (φ a) (φ b)) ∧ ∀ a, φ (j a) = j' a := by
  obtain ⟨Q, φ, hQ, rfl, hm, hι⟩ := h
  obtain ⟨Q', φ', hQ', rfl, hm', hι'⟩ := h'
  obtain rfl := (Y.existsUnique_isGreenForm hQ.1).unique hQ hQ'
  refine ⟨φ.symm.trans φ', ⟨congrArg φ' (φ.symm_apply_apply 1), fun a b => ?_, fun a => ?_⟩,
    fun ψ ⟨h1, hψ, hj⟩ => LinearEquiv.ext fun a => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    rw [← hm]
    simp [hm']
  · rw [← hι, ← hι']
    exact congrArg φ' (φ.symm_apply_apply _)
  · obtain ⟨x, rfl⟩ := φ.surjective a
    refine Eq.trans ?_ (congrArg φ' (φ.symm_apply_apply x)).symm
    induction x using CliffordAlgebra.left_induction with
    | algebraMap t => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, h1]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | ι_mul x a hx => rw [hm, hψ, hx, hm', hι, hι', hj]

/-- The Clifford algebra of an object without a core is the field of real numbers. -/
theorem exists_eq_smul [IsEmpty Y.core.space] (h : Y.IsCliffordAlgebra m e j) :
    ∃ f : A →ₗ[ℝ] ℝ, f e = 1 ∧ (∀ a b, f (m a b) = f a * f b) ∧ ∀ a, a = f a • e := by
  obtain ⟨Q, φ, -, rfl, hm, -⟩ := h
  let f : CliffordAlgebra Q →ₐ[ℝ] ℝ := CliffordAlgebra.lift Q ⟨0, fun a => by
    rw [Subsingleton.elim a 0, map_zero, map_zero, map_zero, mul_zero]⟩
  have hf : (Algebra.ofId ℝ _).comp f = .id ℝ _ := CliffordAlgebra.hom_ext
    (LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero])
  refine ⟨f.toLinearMap ∘ₗ φ.symm.toLinearMap, ?_, fun a b => ?_, fun a => ?_⟩
  · exact (congrArg f (φ.symm_apply_apply 1)).trans (map_one f)
  · obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    rw [← hm]
    simp
  · obtain ⟨x, rfl⟩ := φ.surjective a
    have h := (AlgHom.congr_fun hf x).symm
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at h
    exact (congrArg φ h).trans ((map_smul φ _ _).trans (by simp))

end IsCliffordAlgebra

/-- The field of real numbers is the Clifford algebra of an object without a core. -/
theorem isCliffordAlgebra_real {S : Supermanifold.{0}} (hS : S.IsPoint) {Y : LineObject S}
    [IsEmpty Y.core.space] : Y.IsCliffordAlgebra (.mul ℝ ℝ) 1 0 := by
  obtain ⟨Q, hQ, -⟩ := Y.existsUnique_isGreenForm hS
  obtain ⟨f, h1, hm, hf⟩ := hQ.isCliffordAlgebra.exists_eq_smul
  refine ⟨Q, .ofBijective f ⟨fun x y h => ?_, fun r => ⟨r • 1, ?_⟩⟩, hQ, h1, hm, fun a => ?_⟩
  · rw [hf x, hf y, h]
  · rw [map_smul, h1, smul_eq_mul, mul_one]
  · rw [Subsingleton.elim a 0, map_zero, map_zero, map_zero]

end LineObject

/-- If the core is a point and the positive side is that of negative time, the Clifford algebra is
the field of complex numbers, with the spinor of coefficient one as `i`. -/
theorem isCliffordAlgebra_complex : pointObject.reverse.IsCliffordAlgebra (.mul ℝ ℂ) 1
    (LinearMap.toSpanSingleton ℝ ℂ Complex.I ∘ₗ pointSpinor.symm.toLinearMap) := by
  have hQ : pointObject.reverse.IsGreenForm (-pointGreenForm) :=
    (isGreenForm_pointObject_iff.2 rfl).reverse
  obtain ⟨φ, hφ⟩ := CliffordAlgebra.exists_equiv_complex (Q := -pointGreenForm) pointSpinor
    fun r => congrArg (-·) (pointGreenForm_pointSpinor r)
  exact ⟨_, φ.toLinearEquiv, hQ, map_one φ, map_mul φ, hφ⟩

/-- The change of the sign of spinors on a point, if `ε = -1`. -/
def pointSign (ε : ℤˣ) : pointGreenForm.IsometryEquiv pointGreenForm :=
  have hε : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  { LinearEquiv.smulOfUnit (M := pointObject.Spinor) (Units.mk _ _ hε hε) with
    map_app' := fun a => (pointGreenForm.map_smul _ a).trans (by rw [hε, one_smul]) }

end Supermanifold

end
