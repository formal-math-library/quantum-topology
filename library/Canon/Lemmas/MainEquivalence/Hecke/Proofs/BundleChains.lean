import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.Hecke.ChangedBundles
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActionClass
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairCrystal

/-!
# Bundles with a root and a point are those of chains

A bundle on the curve with a square root and a point of the curve, over an algebra, is that of a
chain by which no Hecke colour acts.  So what holds for the bundles of such chains holds for all of
them, with their sections on the disc at the point.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_chartRestriction_iso_of_eqToHom`: values of crystals at
  points over the same algebra.
* `SatakeTheory.MainEquivalence.bundleChain_induction`: the bundles are those of chains.
* `SatakeTheory.MainEquivalence.isChangedBy_lastPoint`: the first bundle of a chain of a loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.ModuleOperation LanglandsStatement.HeckeActionOperad
open LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack (pointSpec)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

section Restriction

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **Values at points over the same algebra** with a map between them. -/
theorem nonempty_chartRestriction_iso_of_eqToHom {b c : X.obj} (f : b ⟶ c)
    (h : X.p.obj b = X.p.obj c) (hf : X.p.map f = eqToHom h) {S : Over (Spec (CommRingCat.of k))}
    (hb : pointSpec b = S) (hc : pointSpec c = S) :
    Nonempty (chartRestriction b ⋙ schemeInverse (eqToHom hb.symm) ≅
      chartRestriction c ⋙ schemeInverse (eqToHom hc.symm)) := by
  subst hc
  have hid : schemeInverse (𝟙 (pointSpec c)) = 𝟭 _ :=
    (congrArg Prestack.sheafPullback ((Prestack.schemeDeRham k).map_id _)).trans
      (Prestack.sheafPullback_id _)
  obtain ⟨i⟩ := nonempty_chartRestriction_map_iso f
  have e : pointSpecMap f = eqToHom hb.symm := by
    rw [pointSpecMap, hf, eqToHom_op, eqToHom_map]
  rw [e] at i
  exact ⟨i ≪≫ eqToIso (by rw [eqToHom_refl, hid]; rfl)⟩

end Restriction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

section Hom

variable {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj}
  {P : SquareRootPoint L} {x : testScheme P.point.algebra ⟶ X}
  (μ : (idleTuple L (moduleObject.{u + 1} 1)).obj v ⟶ rootWithPoint P x)

/-- The map of bundles of a map to a bundle with a root and a point. -/
abbrev bundleHom : stepBundle ((forgetCurveRoots L _).obj v) ⟶ P.point :=
  SquareRootPoint.Hom.point μ.fst

/-- The points of the chain are the given one. -/
theorem bundleHom_comp_stepPoints {a : Fin (besideColour.{u + 1} 1).points.index.card}
    (i : StepLabel (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v)) :
    testHom (bundleHom μ).map ≫ stepPoints (endNode (colourAction.{u + 1} 0 id) a)
      ((forgetCurveRoots L _).obj v) i = x := by
  obtain ⟨j, hj⟩ := labelAt_surjective ((forgetCurveRoots L _).obj v) i.down.1
  have hw := μ.w
  have h₁ : (bundleHom μ).map = μ.snd.val :=
    (Category.comp_id _).symm.trans (hw.trans (Category.id_comp _))
  have h₂ := congrFun μ.snd.2 ⟨j⟩
  rw [h₁]
  exact (congrArg (fun l => testHom μ.snd.val ≫ v.1.chain.points l) hj.symm).trans h₂

end Hom

section Section

variable {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj}
  {B : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme
    ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v))}
  {N : ModuleCat.{u} _} {hN} {sq} {hs}
  {x : testScheme ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v) ⟶ X}
  (μ : (idleTuple L (moduleObject.{u + 1} 1)).obj v ⟶ rootWithPoint ⟨⟨_, B⟩, N, hN, sq, hs⟩ x)
  (hμ : (rootedTuples L 1).p.map μ = 𝟙 _)

include hμ

/-- Sections on the disc for the bundle of a chain. -/
theorem exists_chainSection (σ : PointSection ⟨_, B⟩ x) :
    ∃ (θ : MapOver (𝟙 _) B (stepBundle ((forgetCurveRoots L _).obj v)).torsor)
      (σ' : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x),
      σ.hom ≫ θ.hom = σ'.hom := by
  have h₁ : (bundleHom μ).map = 𝟙 _ := hμ
  let θ : MapOver (𝟙 _) B (stepBundle ((forgetCurveRoots L _).obj v)).torsor :=
    (bundleHom μ).torsor.compOver (.idMap _ rfl) ((Category.comp_id _).trans
      ((congrArg (fun m => X ◁ testHom m) h₁).trans ((congrArg (X ◁ ·)
        (PuncturedDiscData.testHom_id _)).trans (whiskerLeft_id _ _))))
  have e : (σ.hom ≫ θ.hom) ≫ SchemeTorsor.proj _ = σ.hom ≫ B.proj :=
    (Category.assoc _ _ _).trans (congrArg (σ.hom ≫ ·) (θ.isPullback.w.trans (Category.comp_id _)))
  exact ⟨θ, ⟨σ.hom ≫ θ.hom, (congrArg (IsDiscToCurve (pointDisc x) (𝟙 _)) e).mpr σ.isDiscToCurve⟩,
    rfl⟩

/-- The restrictions of crystals to the schemes of the bundles. -/
theorem nonempty_bundleRestriction_iso [CharZero k] :
    let Z := testScheme ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v)
    let f : StableHomotopy (Prestack.isStableCategory_qcoh (rootedTuples L 1).deRham) ⥤
      SchemeCrystals Z := bundleRestriction v
    let f' : StableHomotopy (Prestack.isStableCategory_qcoh (rootedTuples L 1).deRham) ⥤
      SchemeCrystals Z := chartRestriction (rootWithPoint ⟨⟨_, B⟩, N, hN, sq, hs⟩ x)
    Nonempty (f ≅ f') := by
  intro Z f f'
  have h := nonempty_chartRestriction_iso_of_eqToHom μ rfl hμ (S := Z) rfl rfl
  have h' : Nonempty (f ⋙ schemeInverse (𝟙 Z) ≅ f' ⋙ schemeInverse (𝟙 Z)) := h
  rwa [show schemeInverse (𝟙 Z) = 𝟭 _ from (congrArg Prestack.sheafPullback
    ((Prestack.schemeDeRham k).map_id Z)).trans (Prestack.sheafPullback_id _)] at h'

end Section

/-- **Bundles with a root and a point of the curve are those of chains** by which no colour acts, so
a property of them holds if it does for the bundles of such chains. -/
theorem bundleChain_induction [CharZero k] {a : Fin (besideColour.{u + 1} 1).points.index.card}
    {motive : ∀ (P : SquareRootPoint L) (x : testScheme P.point.algebra ⟶ X),
      PointSection P.point x → Prop}
    (h : ∀ (v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).obj)
      (B : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme
        ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v)))
      (N) (hN) (sq) (hs) (x) (σ : PointSection ⟨_, B⟩ x)
      (θ : MapOver (𝟙 _) B (stepBundle ((forgetCurveRoots L _).obj v)).torsor)
      (σ' : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x),
      σ.hom ≫ θ.hom = σ'.hom →
      (∀ i, stepPoints (endNode (colourAction.{u + 1} 0 id) a) ((forgetCurveRoots L _).obj v) i =
        x) →
      (let Z := testScheme ((rootedCurveFibre L _).p.obj v)
        let f : _ ⥤ SchemeCrystals Z := bundleRestriction v
        let f' : _ ⥤ SchemeCrystals Z := chartRestriction (rootWithPoint ⟨⟨_, B⟩, N, hN, sq, hs⟩ x)
        Nonempty (f ≅ f')) → motive ⟨⟨_, B⟩, N, hN, sq, hs⟩ x σ)
    (P : SquareRootPoint L) (x : testScheme P.point.algebra ⟶ X) (σ : PointSection P.point x) :
    motive P x σ := by
  obtain ⟨⟨R, B⟩, N, hN, sq, hs⟩ := P
  obtain ⟨v, μ, hμ⟩ := reachesPoints_startFunctor L (identityOperation (moduleObject.{u + 1} 1))
    (rootWithPoint ⟨⟨R, B⟩, N, hN, sq, hs⟩ x)
  have hμ' : (rootedTuples L 1).p.IsHomLift (𝟙 R) μ := hμ
  have hR : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v = R :=
    IsHomLift.domain_eq (rootedTuples L 1).p (𝟙 R) μ
  subst hR
  have e := (IsHomLift.fac' (rootedTuples L 1).p
    (𝟙 ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} 1))).p.obj v)) μ).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
  obtain ⟨θ, σ', hσ⟩ := exists_chainSection μ e σ
  have h₁ : (bundleHom μ).map = 𝟙 _ := e
  refine h v B N hN sq hs x σ θ σ' hσ (fun i => ?_) (nonempty_bundleRestriction_iso μ e)
  refine (Category.id_comp _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_)
    (bundleHom_comp_stepPoints μ i))
  exact ((congrArg testHom h₁).trans (PuncturedDiscData.testHom_id _)).symm

section Changed

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {Y Z : HeckeActionOperad.{u + 1}}
  {h : Y ⟶ Z} {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})
  {v : (rootedCurveFibre L (identityOperation Z)).obj}
  {B : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme
    ((rootedCurveFibre L (identityOperation Z)).p.obj v))}
  {x : testScheme ((rootedCurveFibre L (identityOperation Z)).p.obj v) ⟶ X}
  [Nonempty (StepLabel (endNode h a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode h a) ((forgetCurveRoots L _).obj v) i = x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {σ : PointSection ⟨_, B⟩ x}
  (θ : MapOver (𝟙 _) B (stepBundle ((forgetCurveRoots L _).obj v)).torsor)
  {σ' : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x}

/-- **The first bundle of a chain** that changes its last bundle by a loop. -/
theorem isChangedBy_lastPoint (hσ : σ.hom ≫ θ.hom = σ'.hom)
    (c : (rootedCurveFibre L (mapOperation h)).obj)
    (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c))
    {g : LoopGroup k H ((rootedCurveFibre L (mapOperation h)).p.obj c)}
    (hg : (lastClass ha hy σ' hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g) :
    IsChangedBy (P := ⟨_, B⟩) hV ht hx σ
      (Q := SquareRootPoint.point ((rootFunctor L (GlobalCut.start (mapOperation h))).obj c))
      (CommAlgCat.ofHom (lastModification ha (lastPoint c n)).map) g :=
  isChangedBy_of_modification θ hV ht hx hσ hy _ (lastModification ha (lastPoint c n)) rfl rfl hg

end Changed

end SatakeTheory.MainEquivalence

end
