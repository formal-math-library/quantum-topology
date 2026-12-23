import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IsomorphicPullbacks
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ClosedFamilies
import Canon.Lemmas.MainEquivalence.MovingDivisors.AgreementFamilies

/-!
# Direct images along an affine scheme and back

Let `ζ` be a map from an affine scheme to a prestack `P` over a base.  The inverse image along `ζ`
of the direct image along `ζ` is the direct image from the pairs of points with the same image.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_graphImage_atlas`
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y Z : ClassicalPrestack k}

/-- Maps of points that are isomorphic at every point have isomorphic pullbacks, if points have no
automorphisms. -/
theorem nonempty_colourPullback_iso_of_forall [X.p.Faithful]
    {F F' : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (h : ∀ y, ∃ m : F.obj y ⟶ F'.obj y, X.p.IsHomLift (𝟙 (Y.p.obj y)) m) :
    Nonempty (colourPullback (deRhamMap F) ≅ colourPullback (deRhamMap F')) := by
  choose m hm using h
  let α : F ⟶ F' :=
    { app := m
      naturality y y' f := X.p.map_injective (by
        have e (G : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) : X.p.map (G.map f) =
            eqToHom (G.w_obj y) ≫ Y.p.map f ≫ eqToHom (G.w_obj y').symm := Functor.congr_hom G.w f
        have e' (y) : X.p.map (m y) = eqToHom ((F.w_obj y).trans (F'.w_obj y).symm) :=
          (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ (m y) (hm y)).trans (by simp)
        rw [Functor.map_comp, Functor.map_comp]
        refine (congrArg₂ (· ≫ ·) (e F) (e' y')).trans
          (Eq.trans ?_ (congrArg₂ (· ≫ ·) (e' y) (e F')).symm)
        simp)
      isHomLift' := hm }
  obtain ⟨i, -⟩ := exists_colourPullback_iso α
  exact ⟨i⟩

section Atlas

variable {P : ClassicalPrestack k} [P.p.Faithful] {S B : CommAlgCat.{u} k}
  {q : P.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory} {n r : ℕ}
  {θ : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
  {s : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineTower P n).toBasedCategory}
  (h₁ : s.comp (affineTowerMap q n) = BasedFunctor.id _)
  (h₂ : s.comp (affineTowerProj P n) = θ.comp ζ)
  {i : (affineTower (affineBase B) r).toBasedCategory ⥤ᵇ
    (affineTower (affineBase B) n).toBasedCategory}
  (hi : i.comp (affineTowerProj (affineBase B) n) = affineTowerProj (affineBase B) r)
  (hi' : ∀ e, IsSamePoint ζ
    (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) (i.obj e))
    (fromBase (affineTowerProj (affineBase B) n) (i.obj e)))

include h₁ h₂ hi' in
/-- The graph on the pairs of points with the same image. -/
theorem nonempty_graph_pullback_iso :
    Nonempty (colourPullback (deRhamMap s) ⋙ colourPullback (deRhamMap
        (i.comp ((affineTowerMap ζ n).comp (affineTowerMap q n)))) ≅
      colourPullback (deRhamMap (affineTowerMap ζ n)) ⋙ colourPullback (deRhamMap i)) := by
  let F := i.comp (affineTowerMap ζ n)
  let F' := (F.comp (affineTowerMap q n)).comp s
  obtain ⟨j⟩ := nonempty_colourPullback_iso_of_forall (F := F') (F' := F) fun e => by
    have e₁ : F'.comp (affineTowerProj P n) = ((F.comp (affineTowerMap q n)).comp θ).comp ζ :=
      congrArg (fun f => (F.comp (affineTowerMap q n)).comp f) h₂
    have e₂ : F.comp (affineTowerProj P n) = (i.comp (affineTowerProj (affineBase B) n)).comp ζ :=
      congrArg (fun f => i.comp f) (affineTowerMap_comp_proj ζ n)
    have e₃ : F'.comp (affineTowerMap q n) = F.comp (affineTowerMap q n) :=
      congrArg (fun f => (F.comp (affineTowerMap q n)).comp f) h₁
    obtain ⟨g, hg⟩ : ∃ g : (F'.comp (affineTowerProj P n)).obj e ⟶
        (F.comp (affineTowerProj P n)).obj e,
        P.p.IsHomLift (𝟙 ((affineTower (affineBase B) r).p.obj e)) g := by
      rw [e₁, e₂]
      exact isSamePoint_iff.1 ((isSamePoint_comp_iff i).2 (hi' e))
    exact exists_vertical g hg fun t => by
      rw [← familyCoord_comp_affineTowerMap F' q, e₃]
      exact familyCoord_comp_affineTowerMap F q e t
  exact ⟨eqToIso (colourPullback_deRhamMap_comp _ _).symm ≪≫ j ≪≫
    eqToIso (colourPullback_deRhamMap_comp _ _)⟩

include hi hi' in
/-- Inverse images to the pairs of points with the same image. -/
theorem nonempty_pairs_pullback_iso :
    Nonempty (colourPullback (deRhamMap (θ.comp ζ)) ⋙ colourPullback (deRhamMap
        (i.comp ((affineTowerMap ζ n).comp (affineTowerMap q n)))) ≅
      colourPullback (deRhamMap ζ) ⋙
        colourPullback (deRhamMap (affineTowerProj (affineBase B) r))) := by
  obtain ⟨j⟩ := nonempty_colourPullback_iso_of_forall
    (F := (i.comp (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ)).comp ζ)
    (F' := (i.comp (affineTowerProj (affineBase B) n)).comp ζ) fun e =>
      isSamePoint_iff.1 ((isSamePoint_comp_iff i).2 (hi' e))
  rw [hi] at j
  exact ⟨eqToIso (colourPullback_deRhamMap_comp _ _).symm ≪≫ j ≪≫
    eqToIso (colourPullback_deRhamMap_comp _ _)⟩

omit [P.p.Faithful] in
include h₁ h₂ in
/-- Sheaves that vanish off the graph are zero where two points have different images. -/
theorem zeroColours_graph_pullback (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
    {K : sheafColours (affineTower P n).deRham} (hK : vanishesOff s K) :
    zeroColours (avoiding _ {w | IsSamePoint ζ
        (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
        (fromBase (affineTowerProj (affineBase B) n) w)})
      ((colourPullback (deRhamMap (affineTowerMap ζ n))).obj K) := by
  let L : ObjectProperty (affineTower (affineBase B) n).obj := fun w => IsSamePoint ζ
    (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
    (fromBase (affineTowerProj (affineBase B) n) w)
  let ι := DerivedGeometry.ClassicalPrestack.restrictPointsι (affineTower (affineBase B) n) L
    isSamePoint_of_hom
  have h := vanishesOff_pullback (σ := s) (σ' := ι) (h := affineTowerMap ζ n) (fun w y _ g => by
    obtain ⟨m, hm⟩ := (exists_graph_hom_iff hz h₁ h₂ _).1 ⟨w, ⟨g⟩⟩
    have hm' : P.p.IsHomLift (𝟙 ((affineTower (affineBase B) n).p.obj y)) m :=
      (affineTowerMap ζ n).w_obj y ▸ hm
    have e := affineTowerProj_obj_affineTowerMap ζ y
    exact ⟨⟨y, isSamePoint_iff.2 ⟨m ≫ eqToHom e, IsHomLift.eqToHom_comp_lift P.p _ m e⟩⟩,
      ⟨𝟙 y⟩⟩) hK
  exact zeroColours_anti (O := avoiding _ {x | ∃ y, Nonempty (ι.obj y ⟶ x)})
    (fun w hw c f hc ⟨y, ⟨g⟩⟩ => hw c f hc (isSamePoint_of_hom g y.2)) h

include h₁ h₂ hi hi' in
/-- **Inverse images to an affine scheme of direct images from it.** -/
theorem nonempty_graphImage_atlas (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
    (hff : ∀ a b, IsReduced ((affineTower (affineBase B) r).p.obj b) →
      Function.Bijective (i.map : (a ⟶ b) → _))
    (hcut : CutOut (affineTower (affineBase B) n)
      {w | IsSamePoint ζ (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
        (fromBase (affineTowerProj (affineBase B) n) w)}
      (avoiding _ {w | IsSamePoint ζ
        (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
        (fromBase (affineTowerProj (affineBase B) n) w)}))
    (hcov : CoversLocus i {w | IsSamePoint ζ
      (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
      (fromBase (affineTowerProj (affineBase B) n) w)})
    {W : sheafColours (affineTower (affineBase S) n).deRham ⥤ sheafColours (affineTower P n).deRham}
    (hW : ∀ K, vanishesOff s (W.obj K)) (e : W ⋙ colourPullback (deRhamMap s) ≅ 𝟭 _) :
    Nonempty (colourPullback (deRhamMap (θ.comp ζ)) ⋙ (W ⋙ towerImage P n) ⋙
        colourPullback (deRhamMap ζ) ≅
      colourPullback (deRhamMap ζ) ⋙
        colourPullback (deRhamMap (affineTowerProj (affineBase B) r)) ⋙
          towerImage (affineBase B) r) := by
  let D := colourPullback (deRhamMap (θ.comp ζ))
  obtain ⟨a⟩ := nonempty_towerImage_comp ζ n
  obtain ⟨b⟩ := nonempty_towerImage_closed hi hff hcut hcov
    (M := D ⋙ W ⋙ colourPullback (deRhamMap (affineTowerMap ζ n))) fun F =>
      zeroColours_graph_pullback h₁ h₂ hz (hW _)
  obtain ⟨c⟩ := nonempty_graph_pullback_iso h₁ h₂ hi'
  obtain ⟨d⟩ := nonempty_pairs_pullback_iso hi hi'
  let v := colourPullback (deRhamMap (i.comp ((affineTowerMap ζ n).comp (affineTowerMap q n))))
  exact ⟨Functor.isoWhiskerLeft (D ⋙ W) a ≪≫ b ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (D ⋙ W) c.symm ≪≫
      Functor.isoWhiskerLeft D (Functor.isoWhiskerRight e v) ≪≫ d) (towerImage (affineBase B) r)⟩

end Atlas

end SatakeTheory.MainEquivalence

end
