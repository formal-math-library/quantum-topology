/-
The two forms of integral coefficients and the two forms of the image of a knot.
-/
import Canon.Knot.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Coefficients and images of knots

Homology with coefficients in the lifted integers is naturally that with coefficients in the
integers, so bijectivity of maps is the same for both.  A map of circles which reads a link on
the exponential has the image of the link as its range.

## Main results

* `FarTopology.CG.exists_natural_homologyEquiv`: the natural equivalence.
* `FarTopology.CG.bijective_homologyMap_ulift_iff`: bijectivity in the two forms.
* `FarTopology.CG.range_eq_carrier_of_exp`: the range.
-/

open AlgebraicTopology CategoryTheory Function Set
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

/-- **The two forms of integral coefficients.**  Homology with coefficients in the lifted
integers is homology with integral coefficients, naturally in the space. -/
theorem exists_natural_homologyEquiv (n : ℕ) :
    ∃ e : ∀ X : TopCat.{0},
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X ≃ₗ[ℤ]
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X,
      ∀ (X Y : TopCat.{0}) (f : X ⟶ Y) x,
        e Y ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom x) =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f).hom
            (e X x) :=
  let α := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ)
  ⟨fun X => (α.app X).toLinearEquiv,
    fun _ _ f x => congrArg (fun φ => ModuleCat.Hom.hom φ x) (α.hom.naturality f)⟩

/-- Bijectivity on homology with integral coefficients in either form. -/
theorem bijective_homologyMap_ulift_iff (n : ℕ) {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom ↔
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom := by
  obtain ⟨e, he⟩ := exists_natural_homologyEquiv n
  rw [← Bijective.of_comp_iff' (e (TopCat.of B)).bijective,
    show ⇑(e (TopCat.of B)) ∘ _ = _ ∘ ⇑(e (TopCat.of A)) from funext (he _ _ (TopCat.ofHom f))]
  exact Bijective.of_comp_iff _ (e (TopCat.of A)).bijective

/-- **The image of a link read on circles.** -/
theorem range_eq_carrier_of_exp {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} {L : Knot.Link I M n} {k : Fin n × Circle → M}
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) : range k = L.carrier := by
  refine subset_antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨⟨i, u⟩, rfl⟩
    refine mem_iUnion.2 ⟨i, Complex.arg u, ?_⟩
    rw [← hk, Circle.exp_arg]
  · rintro _ ⟨t, rfl⟩
    exact ⟨(i, Circle.exp t), hk i t⟩

end FarTopology.CG

end
