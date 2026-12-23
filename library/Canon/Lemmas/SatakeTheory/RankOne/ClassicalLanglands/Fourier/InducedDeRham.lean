import Canon.Lemmas.Algebra.Homology.ExtendQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedDeRhamSections

/-!
# The de Rham complex of the pullback of an induced D-module

For an invertible or just quasi-coherent `P` with connection along `p` and a global frame of
vector fields which is a frame of the operators near every point, `DR(p^*(D ⊗ M) ⊗ P)` is
resolved, naturally in the quasi-coherent module `M`, by the top forms with values in `p^* M ⊗ P`
placed in degree `0`: this is the de Rham complex of an induced module in the formula for the
Fourier transform.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S}
  {P : Z.left.Modules}

attribute [local instance] sectionsAlgebra

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable (C : ConnectionAlong p q P)

include hF in
/-- Above the top degree the relative de Rham complex vanishes. -/
theorem isZero_formsModule_of_lt {i : ℕ} (hi : n < i) (N : Z.left.Modules) :
    IsZero (formsModule p N q i) :=
  (IsZero.iff_id_eq_zero _).2 ((congrArg
    (SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map
      ((IsZero.iff_id_eq_zero _).1 (isZero_relativeForms_of_lt F hF hi N))).trans rfl)

include hF in
/-- The top degree of the de Rham complex is followed by zero. -/
theorem isZero_deRhamFunctor_obj_X_one (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsZero (((C.deRhamFunctor n).obj M).X 1) :=
  (isZero_formsModule_of_lt F hF n.lt_succ_self _).of_iso
    ((C.tensor M).deRhamComplexNat.extendXIso _ (i := n + 1) (by simp))

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
