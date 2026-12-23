/-
With trivial kinks, the framed HOMFLY-PT skein category does not see framings.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.MixedLemmas.HomflyTangle.FramingIndependence
import Canon.Lemmas.MixedLemmas.HomflyTangle.SameTangle

/-!
# The skein category of tangles without framings

A monoidal functor on the category of framed tangles that sends the twist of an upward strand to
the identity does not see curls.  So it depends only on the underlying tangles.  An example is the
class of a tangle in the framed HOMFLY-PT skein category, when a kink has the value `1`.

## Main results

* `MixedLemmas.isCurlBlind_of_map_twist`: the criterion.
* `MixedLemmas.skeinCategory_mk_eq`: the class in the skein category depends only on the underlying
  tangle.
-/

open CategoryTheory MonoidalCategory TangleB

universe v u

namespace MixedLemmas

section

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (G : D ⥤ C) [G.Monoidal] {X X' : D} {f : X ⟶ X}

/-- If a monoidal functor sends an endomorphism to an identity, then also when it stands between
two objects. -/
theorem map_whisker_eq_id (hf : G.map f = 𝟙 _) (Y Z : D) : G.map (Y ◁ f ▷ Z) = 𝟙 _ := by
  rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, hf]
  simp

/-- If a monoidal functor sends an endomorphism to an identity, then also its mate. -/
theorem map_rightMate_eq_id [ExactPairing X X'] (hf : G.map f = 𝟙 _) :
    G.map (Pivotal.rightMate X X' X X' f) = 𝟙 _ := by
  have h := (map_whisker_eq_id G hf X' X').trans
    (map_whisker_eq_id G (CategoryTheory.Functor.map_id G X) X' X').symm
  refine Eq.trans ?_ ((congrArg G.map (CenterInduction.rightMate_id X X')).trans
    (CategoryTheory.Functor.map_id G X'))
  unfold Pivotal.rightMate
  simp only [Functor.map_comp, h]

end

/-- A monoidal functor on framed tangles that sends the twist of an upward strand to the identity
does not see curls. -/
theorem isCurlBlind_of_map_twist {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : FT ⥤ C)
    [F.Monoidal] (h : F.map (FT.twist.hom.app (FT.of [false])) = 𝟙 _) : IsCurlBlind F := by
  have h₀ : (FT.classFunctor ⋙ F).map (RibbonCat.twistPt false).hom = 𝟙 _ := by
    refine (congrArg F.map ?_).trans h
    rw [FT.classFunctor_map_twistPt, FT.twist_hom_app, FT.twistHom_singleton]
  have h₁ (s : Bool) : (FT.classFunctor ⋙ F).map (RibbonCat.twistPt s).hom = 𝟙 _ := by
    cases s with
    | false => exact h₀
    | true =>
      exact (congrArg (FT.classFunctor ⋙ F).map (RibbonCat.rightMate_twistPt false)).symm.trans
        (@map_rightMate_eq_id _ _ _ _ _ _ (FT.classFunctor ⋙ F) _ _ (RibbonCat.pt true) _
          (RibbonCat.pairing false) h₀)
  intro n s L R
  have h₂ : (FT.classFunctor ⋙ F).map (RibbonCat.twistAut s ^ n).hom = 𝟙 _ := by
    have e : (FT.classFunctor ⋙ F).mapAut _ (RibbonCat.twistAut s) = 1 := Iso.ext (h₁ s)
    exact congrArg Iso.hom ((map_zpow ((FT.classFunctor ⋙ F).mapAut _) (RibbonCat.twistAut s)
      n).trans (by rw [e, one_zpow]))
  exact (congrArg (FT.classFunctor ⋙ F).map (RibbonCat.ofWord_twistSlabs_eq n s L R _)).trans
    (map_whisker_eq_id _ h₂ _ _)

/-- **With trivial kinks the skein category does not see framings.**  If a kink has the value `1`
in the framed HOMFLY-PT skein category, then two framed tangles whose underlying tangles are
isotopic with free ends have the same class there. -/
theorem skeinCategory_mk_eq {k : Type u} [Field k] (x : kˣ) (z δ : k) {v w : List Bool}
    {f g : FT.of v ⟶ FT.of w} (h : SameTangle f g) :
    Homfly.SkeinCategory.mk x x z δ f = Homfly.SkeinCategory.mk x x z δ g := by
  obtain ⟨a, c, T, T', hf, hg, h⟩ := h
  exact (isCurlBlind_of_map_twist (Homfly.SkeinCategory.tangleFunctor x x z δ)
    ((Homfly.SkeinCategory.map_kink x x z δ).trans (by
      rw [Units.mul_inv, one_smul]; rfl))).map_eq hf hg h

end MixedLemmas
