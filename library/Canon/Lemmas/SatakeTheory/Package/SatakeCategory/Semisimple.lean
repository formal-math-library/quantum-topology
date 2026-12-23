import Canon.Lemmas.SatakeCategory.ConnectedLie
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Semisimplicity without purity

Let `C` be a rigid abelian monoidal category of objects of finite length with an equivalence to
the comodules of a commutative Hopf algebra over an algebraically closed field of characteristic
zero, compatible with the tensor products. Suppose that
* the tensor powers of every non-trivial simple object have infinitely many non-isomorphic
  simple subquotients;
* for every simple object `V` either the extensions of the unit by `V` split, or some simple `W`
  without non-trivial self-extensions is a subquotient of `W ⊗ V`.
Then the Hopf algebra has no idempotents besides `0` and `1`, so tensor products of simple
objects are semisimple by Chevalley's theorem, and `C` is semisimple.

In the Satake category the first condition holds since the support of the `n`-th power of `IC_ν`
is the closure of the orbit of `nν`, and the second since `IC_a` is a constituent of
`IC_a ⋆ IC_ν` for `a` far inside the dominant chamber.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w z

namespace SatakePackage.SatakeCategory

open _root_.SatakeCategory

variable {k : Type u} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]

/-- In an act-semisimple comodule every subobject is a direct summand. -/
theorem exists_retraction_of_isActSemisimple {N : FDComod k H} (hN : FDComod.IsActSemisimple N)
    {M : FDComod k H} (i : M ⟶ N) [Mono i] : ∃ r : N ⟶ M, i ≫ r = 𝟙 M := by
  let _ := FDComod.actModule M
  let _ := FDComod.actModule N
  have := (FDComod.isSemisimpleModule_iff_isActSemisimple N).2 hN
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (FDComod.actLinearMapOfHom i)
    (FDComod.injective_of_mono i) LinearMap.id
  exact ⟨FDComod.homOfActLinearMap r,
    FDComod.hom_ext (LinearMap.ext fun v => LinearMap.congr_fun hr v)⟩

variable [CharZero k] [IsAlgClosed k] {C : Type z} [Category.{v} C] [Abelian C]
  [MonoidalCategory C]

/-- In `C` the subobjects of a tensor product of two simple objects are direct summands. -/
theorem exists_retraction_tensor (E : C ⥤ FDComod k H) [E.IsEquivalence]
    (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hE : ∀ X Y : C, Nonempty (E.obj (X ⊗ Y) ≅ FDComod.tensorObj (E.obj X) (E.obj Y)))
    {X Y : C} [Simple X] [Simple Y] {A : C} (i : A ⟶ X ⊗ Y) [Mono i] :
    ∃ r : X ⊗ Y ⟶ A, i ≫ r = 𝟙 A := by
  obtain ⟨φ⟩ := hE X Y
  have : Simple (E.obj X) := simple_obj E X
  have : Simple (E.obj Y) := simple_obj E Y
  obtain ⟨r, hr⟩ := exists_retraction_of_isActSemisimple
    (isActSemisimple_tensor_of_simple hH (E.obj X) (E.obj Y)) (E.map i ≫ φ.hom)
  refine ⟨E.preimage (φ.hom ≫ r), E.map_injective ?_⟩
  rw [E.map_comp, E.map_preimage, ← Category.assoc, hr, E.map_id]

end SatakePackage.SatakeCategory
