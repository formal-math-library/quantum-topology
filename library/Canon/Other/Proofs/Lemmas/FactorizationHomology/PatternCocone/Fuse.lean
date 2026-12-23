import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.FuseNatural
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MergeValue

/-!
# Fusion of the values of discs on the surface of a gluing pattern

The value of a family of discs is that of its shadow. Fusion goes from the halves of the first disc
through upright pairs to the value at the merged labels.

## Main definitions

* `Canon.GluingPattern.IsFusionNatural`: fusion at the chosen discs is natural in the paths.
* `Canon.GluingPattern.patternFuse`: the fusion.
-/

open CategoryTheory MonoidalCategory
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} (P : GluingPattern n) {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- The isomorphisms at the chosen discs over the families commute with all paths of families. -/
def IsFusionNatural : Prop :=
  ∀ r {c c' : P.PointFamily (r + 1)} (p : Path c c'),
    HoldsAlong (IsFuseNatural (patternValue J hJ (r + 2))
      (patternValue J hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r))
      fun c _ h => mergeValue hJ c h) p

variable {hJ}

/-- Two discs in the first one take the product of the labels. -/
def patternFuse (hf : P.IsFusionNatural hJ) (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ P.patternDiscValue hJ (r + 2) ≅
      P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.merge A r) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight P.discLiftUnit (halvesValue (patternValue J hJ (r + 2))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (FundamentalGroupoid.map (P.shadow (r + 1)))
      (fuseNatIso (patternValue J hJ (r + 2))
        (patternValue J hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r))
        (fun c _ h => mergeValue hJ c h) fun p => hf r p) ≪≫
    (Functor.associator _ _ _).symm

/-- Fusion at a family of discs: through the lift to the chosen discs and the route. -/
theorem patternFuse_app (hf : P.IsFusionNatural hJ) {r : ℕ}
    (e : DiscEmbeddings P.orientation (r + 1)) :
    (P.patternFuse hf r).hom.app ⟨e⟩ =
      (halvesValue (patternValue J hJ (r + 2))).map (P.discLiftUnit.hom.app ⟨e⟩) ≫
        (fuseAppIso (patternValue J hJ (r + 2))
          (patternValue J hJ (r + 1) ⋙ (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge A r))
          (fun c _ h => mergeValue hJ c h) (P.shadow (r + 1) e)).hom := by
  have key : ∀ {C : Type _} [Category C] {x y z : C} (f : x ⟶ y) (g : y ⟶ z),
      𝟙 x ≫ f ≫ 𝟙 y ≫ g ≫ 𝟙 z = f ≫ g := by simp
  exact key _ _

end Canon.GluingPattern

end
