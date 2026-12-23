/-
Every convolution on the Satake category of a torus is symmetric monoidal.
-/
import Canon.Lemmas.RefinedNotions.SatakeTorus.ConvolutionUnique
import Canon.Lemmas.RefinedNotions.SatakeTorus.Exchange
import Canon.Lemmas.RefinedNotions.SatakeTorus.ExchangeUnique

/-!
# The symmetry of every convolution

The products of a convolution are given by a universal property, so they can be chosen in many ways.
What holds for one choice is carried to every other: for each of them exactly one symmetric monoidal
structure takes the convolution `a ⋆ b` of two elements to `b ⋆ a`, and an equivalence with stalks is
symmetric monoidal for it.

## Main results

* `RefinedNotions.SatakeTorus.exists_symmetricCategory`: **every convolution is symmetric.**
* `RefinedNotions.SatakeTorus.existsUnique_exchange`: exactly one isomorphism takes `a ⋆ b` to `b ⋆ a`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open LanglandsSatake.Torus StatementNotions.SatakeTorus

namespace RefinedNotions.SatakeTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

instance (c c' : ConvolutionStructure k M) : (Convolved.identity c c').Full :=
  inferInstanceAs (𝟭 (TorusDModule k M)).Full

instance (c c' : ConvolutionStructure k M) : (Convolved.identity c c').Faithful :=
  inferInstanceAs (𝟭 (TorusDModule k M)).Faithful

/-- **Every convolution is symmetric**: for each choice of the products there is a symmetric
monoidal structure that takes `a ⋆ b` to `b ⋆ a`, and the comparison with stalks is symmetric
monoidal for it. -/
theorem exists_symmetricCategory (c : ConvolutionStructure k M) :
    letI := c.toMonoidalCategory
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    ∃ _ : SymmetricCategory (TorusDModule k M),
      (∀ {A B : TorusDModule k M} {R : CommAlgCat.{u} k}
        {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
        {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p)
        (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
        Crystal.valueMap (β_ A B).hom.1 R z ((c.product A B).mul h a b) =
          (c.product B A).mul h' b a) ∧
      Nonempty (dModuleEquivalence k M).functor.Braided := by
  have hs {A B : TorusDModule k M} (φ : A ⟶ B) :
      (stalks k M).map ((dModuleEquivalence k M).functor.map φ) ≫ (stalksDModuleIso B).hom =
        (stalksDModuleIso A).hom ≫ valueFamilyMap φ :=
    funext fun y => stalksDModuleIso_naturality φ y
  let c₀ := convolutionOfStalks (dModuleEquivalence k M) stalksDModuleIso hs
  obtain ⟨F, hF, -⟩ := existsUnique_monoidal_identity c c₀
  let S₀ : SymmetricCategory (Convolved c₀) :=
    symmetricOfStalks (dModuleEquivalence k M) stalksDModuleIso hs
  let B : BraidedCategory (Convolved c) := .ofFullyFaithful (Convolved.identity c c₀)
  let I : (Convolved.identity c c₀).Braided :=
    { braided := fun X Y => by
        simp +instances [B, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let S : SymmetricCategory (Convolved c) := .ofFaithful (Convolved.identity c c₀)
  have key (X Y : Convolved c) {R : CommAlgCat.{u} k}
      {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
      {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p')
      (a : (TorusDModule.crystal X).value R x) (b : (TorusDModule.crystal Y).value R y) :
      Crystal.valueMap (β_ X Y).hom.1 R z ((c.product X Y).mul h a b) =
        (c.product Y X).mul h' b a := by
    rw [← hF X Y h a b, ← hF Y X h' b a]
    refine (congrArg (fun φ => Crystal.valueMap φ.1 R z ((c₀.product X Y).mul h a b))
      (I.braided X Y)).trans ?_
    exact congrArg (Crystal.valueMap (F.μ Y X).1 R z) (valueMap_exchangeBack_mul
      (dModuleEquivalence k M) stalksDModuleIso hs h h' a b)
  refine ⟨S, fun {X Y R g g' x y z p p'} h h' a b => key X Y h h' a b, ?_⟩
  · let := convolutionMonoidal k M
    let := plainConvolutionSymmetric k M
    obtain ⟨j⟩ := nonempty_braided_of_stalks (dModuleEquivalence k M) stalksDModuleIso hs
    let G : Convolved c₀ ⥤ TorusSatakeCat k M := (dModuleEquivalence k M).functor
    let J : G.Braided := j
    exact ⟨(inferInstance : (Convolved.identity c c₀ ⋙ G).Braided)⟩

/-- **Exactly one isomorphism takes `a ⋆ b` to `b ⋆ a`**, for each choice of the products. -/
theorem existsUnique_exchange (c : ConvolutionStructure k M) (A B : TorusDModule k M) :
    letI := c.toMonoidalCategory
    ∃! φ : A ⊗ B ≅ B ⊗ A, ∀ {R : CommAlgCat.{u} k}
      {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
      {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p')
      (a : A.crystal.value R x) (b : B.crystal.value R y),
      Crystal.valueMap φ.hom.1 R z ((c.product A B).mul h a b) = (c.product B A).mul h' b a := by
  let := c.toMonoidalCategory
  obtain ⟨S, hS, -⟩ := exists_symmetricCategory c
  exact ⟨β_ A B, hS, fun φ hφ => Iso.ext (eq_of_exchange (c.product A B) (c.product B A) hφ hS)⟩

end RefinedNotions.SatakeTorus

end
