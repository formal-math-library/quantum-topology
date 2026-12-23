/-
Morphisms and isomorphisms of functors of two variables on ind-completions.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.IndExtension

/-!
# Functors of two variables on ind-completions

Functors that preserve filtered colimits are determined by their values on the completed objects of
an ind-completion.

* `SharedLemmasB.hom_ext_of_isIndCompletion`: two morphisms out of a value of such a functor agree
  when they agree on the values at the completed objects.
* `SharedLemmasB.exists_iso_of_isIndCompletion`: an isomorphism between two such functors of two
  variables extends from the completed objects.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits HigherFusion PrTensor

namespace SharedLemmasB

section Ind

variable {A₀ : Type (u + 1)} [Category.{u} A₀] {A : Type (u + 1)} [Category.{u} A] {I : A₀ ⥤ A}
  (hI : IsIndCompletion I) {B₀ : Type (u + 1)} [Category.{u} B₀] {B : Type (u + 1)} [Category.{u} B]
  {J : B₀ ⥤ B} (hJ : IsIndCompletion J) {N : Type w} [Category.{v} N]

include hI

/-- Morphisms out of a value of a functor that preserves filtered colimits agree when they agree on
the values at the completed objects. -/
theorem hom_ext_of_isIndCompletion {G : A ⥤ N} [PreservesFilteredColimitsOfSize.{u, u} G] {Y : A}
    {Z : N} {f g : G.obj Y ⟶ Z} (h : ∀ x (a : I.obj x ⟶ Y), G.map a ≫ f = G.map a ≫ g) :
    f = g := by
  obtain ⟨K, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
  rw [← cancel_epi (G.map e.hom)]
  refine (isColimitOfPreserves G hc).hom_ext fun j => ?_
  change G.map (c.ι.app j) ≫ G.map e.hom ≫ f = G.map (c.ι.app j) ≫ G.map e.hom ≫ g
  rw [← G.map_comp_assoc, ← G.map_comp_assoc]
  exact h _ _

include hJ

/-- An isomorphism of two functors of two variables on the completed objects extends to the
ind-completions when both functors preserve filtered colimits in each variable. -/
theorem exists_iso_of_isIndCompletion {T S : A ⥤ B ⥤ N}
    [∀ x, PreservesFilteredColimitsOfSize.{u, u} (T.obj x)]
    [∀ x, PreservesFilteredColimitsOfSize.{u, u} (S.obj x)]
    [∀ y, PreservesFilteredColimitsOfSize.{u, u} (T.flip.obj y)]
    [∀ y, PreservesFilteredColimitsOfSize.{u, u} (S.flip.obj y)]
    (η : ∀ a b, (T.obj (I.obj a)).obj (J.obj b) ≅ (S.obj (I.obj a)).obj (J.obj b))
    (hr : ∀ a {b b' : B₀} (g : b ⟶ b'), (T.obj (I.obj a)).map (J.map g) ≫ (η a b').hom =
      (η a b).hom ≫ (S.obj (I.obj a)).map (J.map g))
    (hl : ∀ {a a' : A₀} (f : a ⟶ a') b, (T.map (I.map f)).app (J.obj b) ≫ (η a' b).hom =
      (η a b).hom ≫ (S.map (I.map f)).app (J.obj b)) :
    ∃ ν : T ≅ S, ∀ a b, (ν.hom.app (I.obj a)).app (J.obj b) = (η a b).hom := by
  choose α hα using fun a => IndExtension.exists_iso hJ
    (G := T.obj (I.obj a)) (H := S.obj (I.obj a))
    (NatIso.ofComponents (fun b => η a b) fun g => hr a g)
  have hαnat : ∀ {a a' : A₀} (f : a ⟶ a'),
      T.map (I.map f) ≫ (α a').hom = (α a).hom ≫ S.map (I.map f) := fun f =>
    IndExtension.hom_ext hJ fun b => by
      have := hl f b
      simp only [NatTrans.comp_app, hα]
      exact this
  choose β hβ using fun y : B => IndExtension.exists_iso hI (G := T.flip.obj y)
    (H := S.flip.obj y) (NatIso.ofComponents (fun a => (α a).app y)
      fun f => congrArg (fun t => t.app y) (hαnat f))
  have hβnat : ∀ {y y' : B} (g : y ⟶ y'),
      T.flip.map g ≫ (β y').hom = (β y).hom ≫ S.flip.map g := fun g =>
    IndExtension.hom_ext hI fun a => by
      simp only [NatTrans.comp_app, hβ]
      exact (α a).hom.naturality g
  refine ⟨NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => (β y).app x)
      fun g => congrArg (fun t => t.app x) (hβnat g))
    (fun f => ?_), fun a b => ?_⟩
  · ext y
    exact (β y).hom.naturality f
  · exact (hβ (J.obj b) a).trans (hα a b)

end Ind

end SharedLemmasB
