import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart

/-!
# The bilinear form of a basis of the Lie algebra with an invariant matrix

## Main definitions

* `SatakeTheory.AdjointForm.form`: the form.

## Main results

* `SatakeTheory.AdjointForm.form_comm`, `SatakeTheory.AdjointForm.eq_zero_of_form`: it is symmetric and
  non-degenerate.
-/

noncomputable section

universe u

open HopfAlgebra

namespace SatakeTheory.AdjointForm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (F : AdjointForm k H)

/-- The invariant form on the Lie algebra. -/
def form : LinearMap.BilinForm k (adjointComodule k H) :=
  Matrix.toBilin F.basis F.matrix

theorem toMatrix_form : LinearMap.BilinForm.toMatrix F.basis F.form = F.matrix :=
  LinearMap.BilinForm.toMatrix_toBilin F.basis F.matrix

theorem form_basis (i j : Fin F.rank) : F.form (F.basis i) (F.basis j) = F.matrix i j :=
  (LinearMap.BilinForm.toMatrix_apply F.basis F.form i j).symm.trans
    (congrFun (congrFun F.toMatrix_form i) j)

theorem form_comm (x y : adjointComodule k H) : F.form x y = F.form y x := by
  have h : F.form = LinearMap.BilinForm.flip F.form := LinearMap.BilinForm.ext_basis F.basis
    fun i j => by rw [LinearMap.BilinForm.flip_apply, form_basis, form_basis, F.isSymm.apply]
  exact LinearMap.congr_fun₂ h x y

theorem eq_zero_of_form {x : adjointComodule k H} (h : ∀ y, F.form x y = 0) : x = 0 :=
  (Matrix.separatingLeft_toBilin_iff F.basis).2
    (Matrix.separatingLeft_iff_det_ne_zero.2 F.isUnit_det.ne_zero) x h

end SatakeTheory.AdjointForm
