import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint

/-!
# Sheaves on framed bundles as sheaves on bundles

Let `x` be a point of a curve.  Over a family of finite subsets of the curve there are the bundles
near the subsets, and over the same subsets with `x` the bundles with a frame at `x`.  A sheaf on
the framed bundles over all subsets that contain `x` gives one on the bundles over the family: its
sections over the extensions of a bundle to `x` with a frame.  This sheaf restricts to the families
of the same subsets.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_push_of_adjointable`: couniversal arrows change base.
* `SatakeTheory.CoarseFunctor.FramedFamily.exists_framedSections`: the sections.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- In a strict square that keeps a universal arrow, arrows out of its source correspond to those
that a final arrow classifies. -/
theorem bijective_map_of_isUniversalArrowTo {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {G : D ⥤ C} {G' : D' ⥤ C'} {v : C ⥤ C'} {u : D ⥤ D'}
    (sq : G ⋙ v = u ⋙ G') {Z : C} {Z' : D} {η : Z ⟶ G.obj Z'} (hη : G.IsUniversalArrowTo η)
    (hη' : G'.IsUniversalArrowTo (v.map η ≫ eqToHom (Functor.congr_obj sq Z'))) {M : D} {W : D'}
    {θ : u.obj M ⟶ W} (hθ : ∀ N, Function.Bijective fun ψ : N ⟶ M => u.map ψ ≫ θ) :
    Function.Bijective fun φ : Z ⟶ G.obj M =>
      v.map φ ≫ eqToHom (Functor.congr_obj sq M) ≫ G'.map θ := by
  have e : (fun φ : Z ⟶ G.obj M => v.map φ ≫ eqToHom (Functor.congr_obj sq M) ≫ G'.map θ) ∘
      (fun ψ : Z' ⟶ M => η ≫ G.map ψ) =
      (fun χ : u.obj Z' ⟶ W => (v.map η ≫ eqToHom (Functor.congr_obj sq Z')) ≫ G'.map χ) ∘
        fun ψ : Z' ⟶ M => u.map ψ ≫ θ := funext fun ψ => by
    have hn := Functor.congr_hom sq ψ
    dsimp at hn
    simp [hn]
  exact (Function.Bijective.of_comp_iff _ (hη M)).1 (e ▸ (hη' W).comp (hθ Z'))

variable {k : Type u} [Field k] [CharZero k]

/-- **Couniversal arrows change base** along maps with left adjoints of pullback. -/
theorem bijective_push_of_adjointable {X Y X' Y' : Prestack k} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hg : IsUniversallyLeftAdjointable g) (hg' : SSet.leftFibrations (Hom.points g)) {a : X' ⟶ X}
    {f' : X' ⟶ Y'} (hsq : IsPullback (Hom.points a) (Hom.points f') (Hom.points f) (Hom.points g))
    (w : a ≫ f = f' ≫ g) {M : qcohHo.obj (op Y)} {W : qcohHo.obj (op X)}
    {θ : (sheafPullback f).obj M ⟶ W}
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ θ)
    (N : qcohHo.obj (op Y')) :
    Function.Bijective fun φ : N ⟶ (sheafPullback g).obj M =>
      (sheafPullback f').map φ ≫
        eqToHom (Functor.congr_obj (sheafPullback_square w).symm M) ≫ (sheafPullback a).map θ := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨N', η, hη, -⟩ := hg.exists_isKeptUniversal (isEquivalence_toAnimated k) N
  exact bijective_map_of_isUniversalArrowTo (sheafPullback_square w).symm hη
    ((hg.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hg' hsq.flip w.symm hη) hθ

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections) {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Hom.points e))

open FramedFamily

/-- **Sheaves on framed bundles as sheaves on bundles**: sections over the extensions of a bundle
to the point with a frame. -/
theorem FramedFamily.exists_framedSections (B : SubsetFamily X)
    (h : ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, (isStableCategory_qcoh _).quasicategory⟩)
        (D := ⟨_, (isStableCategory_qcoh _).quasicategory⟩)
        (ObjectProperty.homMk (underlyingPullback (forgetPoint x e he B))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom) :
    ∃ Ψ : (QCoh ((framedSpreads x e he).obj (all x)) : SSet.{u + 1}) ⟶
        (QCoh ((spreads X W).obj B) : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} Ψ ∧
      ∃ ε : (hoFunctor.map Ψ).toFunctor ⋙ sheafPullback (forgetPoint x e he B) ⟶
          sheafPullback ((framedSpreads x e he).map (toAll (withPoint x B))),
        (∀ N Z, Function.Bijective fun φ : Z ⟶ (hoFunctor.map Ψ).toFunctor.obj N =>
          (sheafPullback (forgetPoint x e he B)).map φ ≫ ε.app N) ∧
        ∀ {B' : SubsetFamily X} (f : B' ⟶ B), f.index ≫ B.subset = B'.subset →
          IsUniversallyLeftAdjointable ((spreads X W).map f) →
          ∀ N Z, Function.Bijective fun φ : Z ⟶ (sheafPullback ((spreads X W).map f)).obj
              ((hoFunctor.map Ψ).toFunctor.obj N) =>
            (sheafPullback (forgetPoint x e he B')).map φ ≫
              eqToHom (Functor.congr_obj (sheafPullback_square
                (map_withPointMap_forgetPoint x e he f)).symm _) ≫
                (sheafPullback ((framedSpreads x e he).map (withPointMap x f))).map (ε.app N) := by
  obtain ⟨G, ⟨adj⟩, hG⟩ := h
  let p := (framedSpreads x e he).map (toAll (withPoint x B))
  let R : qcohHo.obj (op ((framedSpreads x e he).obj (withPoint x B))) ⥤
    qcohHo.obj (op ((spreads X W).obj B)) := (hoFunctor.map G.hom).toFunctor
  let a : sheafPullback (forgetPoint x e he B) ⊣ R := adj.homotopyCategoryAdjunction
  refine ⟨underlyingPullback p ≫ G.hom, ?_, ?_⟩
  · exact PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field p) hG
  have key : ∀ T, T = sheafPullback p ⋙ R →
      ∃ ε : T ⋙ sheafPullback (forgetPoint x e he B) ⟶ sheafPullback p,
        ∀ N Z, Function.Bijective fun φ : Z ⟶ T.obj N =>
          (sheafPullback (forgetPoint x e he B)).map φ ≫ ε.app N := by
    rintro _ rfl
    exact ⟨{ app N := a.counit.app _, naturality _ _ _ := a.counit.naturality _ },
      fun N Z => (a.homEquiv _ _).symm.bijective⟩
  obtain ⟨ε, hε⟩ := key (hoFunctor.map (underlyingPullback p ≫ G.hom)).toFunctor
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))
  refine ⟨ε, hε, fun f hf hl N Z => ?_⟩
  exact bijective_push_of_adjointable hl (leftFibrations_spreads_map W f)
    (isPullback_forgetPoint x e he f hf) (map_withPointMap_forgetPoint x e he f) (hε N) Z

end SatakeTheory.CoarseFunctor

end
