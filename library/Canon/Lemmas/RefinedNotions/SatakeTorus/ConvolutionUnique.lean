/-
The convolution of equivariant D-modules on the Grassmannian of a torus is unique.
-/
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionIdentity

/-!
# Uniqueness of convolution

Convolution makes the equivariant D-modules on the affine Grassmannian of a torus a monoidal
category. The products are only given by a universal property, but any two choices are compared by
exactly one isomorphism of monoidal categories over the identity that carries the convolution
`a ⋆ b` of two elements to their convolution.

## Main results

* `RefinedNotions.monoidal_eq_of_μ_eq`: a monoidal functor is determined by its tensorator.
* `RefinedNotions.SatakeTorus.existsUnique_monoidal_identity`: **uniqueness of convolution.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open StatementNotions.SatakeTorus

namespace RefinedNotions

open Functor Functor.Monoidal in
/-- Two structures of a monoidal functor with the same tensorator agree. -/
theorem monoidal_eq_of_μ_eq {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] {F : C ⥤ D} (h h' : F.Monoidal) (H : ∀ X Y, h.μ X Y = h'.μ X Y) :
    h = h' := by
  refine toLaxMonoidal_injective F (LaxMonoidal.ext ?_ (funext fun X => funext fun Y => H X Y))
  have h1 : h.ε ▷ F.obj (𝟙_ C) = h'.ε ▷ F.obj (𝟙_ C) := by
    have h2 := (h.left_unitality (𝟙_ C)).symm.trans (h'.left_unitality (𝟙_ C))
    rw [H] at h2
    exact (cancel_mono (μIso F (𝟙_ C) (𝟙_ C) ≪≫ F.mapIso (λ_ (𝟙_ C))).hom).1 h2
  have h3 (f : 𝟙_ D ⟶ F.obj (𝟙_ C)) :
      f ▷ 𝟙_ D = (𝟙_ D ◁ h.ε ≫ f ▷ F.obj (𝟙_ C)) ≫ F.obj (𝟙_ C) ◁ h.η := by
    rw [whisker_exchange, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h.ε_η,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  refine (MonoidalCategory.whiskerRight_iff _ _).1 ?_
  rw [h3, h3, h1]

end RefinedNotions

namespace RefinedNotions.SatakeTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Uniqueness of convolution.**  Between two convolutions on the Satake category of a torus there
is exactly one isomorphism of monoidal categories over the identity that carries the convolution of
two elements to their convolution. -/
theorem existsUnique_monoidal_identity (c c' : ConvolutionStructure k M) :
    ∃! F : (Convolved.identity c c').Monoidal,
      ∀ (A B : Convolved c) {R : CommAlgCat.{u} k} {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
        {x y z : DRPoint k M R} {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
        (a : (TorusDModule.crystal A).value R x) (b : (TorusDModule.crystal B).value R y),
        Crystal.valueMap (F.μ A B).1 R z ((c'.product A B).mul h a b) =
          (c.product A B).mul h a b := by
  obtain ⟨F, hF⟩ := (Convolved.identity c c').exists_coreMonoidal_of_tensorator
    (Convolved.tensorator c c') (Convolved.tensorator_whiskerRight c c')
    (Convolved.tensorator_whiskerLeft c c') (Convolved.tensorator_associativity c c')
    (Convolved.unitIso c c')
  have h1 (A B) : F.toMonoidal.μ A B = (Convolved.tensorator c c' A B).hom :=
    congrArg (fun m => (m A B).hom) hF
  have h2 (A B : Convolved c) {R : CommAlgCat.{u} k}
      {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
      {p : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
      (a : (TorusDModule.crystal A).value R x) (b : (TorusDModule.crystal B).value R y) :
      Crystal.valueMap (F.toMonoidal.μ A B).1 R z ((c'.product A B).mul h a b) =
        (c.product A B).mul h a b := by
    rw [h1]
    exact Convolved.tensorator_mul c c' h a b
  exact ⟨F.toMonoidal, h2, fun G hG => monoidal_eq_of_μ_eq _ _ fun A B =>
    (c'.product A B).hom_ext fun h a b => (hG A B h a b).trans (h2 A B h a b).symm⟩

end RefinedNotions.SatakeTorus

end
