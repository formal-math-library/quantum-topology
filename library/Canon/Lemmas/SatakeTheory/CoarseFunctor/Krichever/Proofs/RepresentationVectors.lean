import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FrameColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.LinearRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections

/-!
# Sheaves for the representations of a group on a classifying stack

On the classifying stack of an affine group the sheaves of the duals of representations have the
linear forms on the representations as vectors in the fibre at the trivial torsor.  The modules of
these sheaves at the torsors are the sections of the bundles of the duals, and at every frame the
vectors of a dual basis are the standard columns of the trivial torsor.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasFrameColumns`: the vectors at a frame are the standard columns.

## Main results

* `SatakeTheory.CoarseFunctor.exists_representationVectors`: the sheaves and their vectors.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple LanglandsSpectral.RankOne HopfAlgebra

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}

section Slice

variable {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G)
  (hl : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  {Y : Prestack k} (p : Y ⟶ Z)

include hG in
/-- Complexes of vector spaces as sheaves are additive. -/
theorem additive_groundSheaves (hGe : InfinityCat.IsEquivalence G) :
    (degreeZeroPoint k k ⋙ groundSheaves hl p).Additive := by
  have := additive_repColours hG hGe
  refine ⟨fun {V W f g} => ?_⟩
  let h := (Bialgebra.unitBialgHom k H : k →ₗc[k] H)
  refine (congrArg (pullbackColourMap hm p).map ((degreeZeroPoint k H ⋙ complexColours hl).map_add
    (f := FDComod.restrictHom h f) (g := FDComod.restrictHom h g))).trans ?_
  exact (pullbackColourMap hm p).map_add

/-- Scalars act as on the structure sheaf. -/
theorem map_smul_groundSheaves (hs : KeepsScalars (a := resolutionsMap k H)
      (a' := dgPoints.algebra Z) hG.1) (c : k) :
    (degreeZeroPoint k k ⋙ groundSheaves hl p).map (c • 𝟙 (𝟙_ (FDComod.{u, u} k k))) =
      c • (𝟙 _ : (_ : ColoursQCoh hm Y) ⟶ _) := by
  let h := (Bialgebra.unitBialgHom k H : k →ₗc[k] H)
  let F : ComplexColours k k ⥤ ColoursQCoh hm Z :=
    restrictColours (Bialgebra.unitBialgHom k H) ⋙ complexColours hl
  let e : F.obj (repColour (𝟙_ (FDComod.{u, u} k k))) ≅ 𝟙_ _ :=
    (F.mapIso (asIso (elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k)))).symm ≪≫
      (Functor.Monoidal.εIso F).symm
  refine (congrArg (pullbackColourMap hm p).map (map_smul_repColour hG hs
    (V := (𝟙_ (FDComod.{u, u} k k)).restrict h) e c)).trans ?_
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

end Slice

variable {η : classifyingPoints k H ⟶ Z.obj}

/-- At every frame `a`, with one path `c₀` from it to the trivial torsor for all representations,
the sheaves of the representations have as values the sections of bundles for which the vectors of a
dual basis are the standard columns. -/
def HasFrameColumns (R : RepresentationVectors (pullbackColourMap hm
    (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H)))) k H) : Prop :=
  ∀ {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj},
    AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left →
    ∀ {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})},
      IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left t →
      ∀ (a : point k ⟶ pointSlice Z (η.left.app _ (trivialTorsor k H)))
        {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}, IsStronglyInitial z →
        ∃ c₀ : Edge ((dgPointsMap (a ≫ pointSlice.toBase Z _)).app _ z)
            (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H)))),
          ∀ (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V)
            {K : StableHomotopy (isStableCategory_qcoh Z)} (i : (toColours hm Z).obj K ≅ R.obj V),
            ∃ τ : nerveModules K.as.as t ≅ torsorColumns fun l i => antipode k (V.coeff b i l),
              ∀ j, (show columnSections _ (AffineTorsor.trivial k H (origin k H).base) from
                (τ.hom.app _).map ((sheafValueMap K c₀).map
                  ((eqToHom (sheafValue_pullback (a ≫ pointSlice.toBase Z _) K z)).map
                    (sectionValue _ z (pointVector hm i (frameVector R a (b.coord j))))))).1 =
                fun l => (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
                  (V.coeff b j l)

variable (hm) in
/-- **Objects for the representations** on a classifying stack: the sheaves of the duals, with the
linear forms on a representation as vectors in the fibre at the trivial torsor. -/
theorem exists_representationVectors (hη : IsClassifyingStack k H η) :
    ∃ R : RepresentationVectors (pullbackColourMap hm
        (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H)))) k H,
      (∀ (V : FDComod.{u, u} k H) {r : ℕ} (b : Module.Basis (Fin r) k V) N, Function.Bijective
        fun (g : (pullbackColourMap hm _).obj (R.obj V) ⟶ N) i => R.vector V (b.coord i) ≫ g) ∧
      (∀ V : FDComod.{u, u} k H, ∃ V' : FDComod.{u, u} k H, Nonempty (ExactPairing V V') ∧
        IsRepresentationClass η (degreeZero V') (toSkeleton (R.obj V))) ∧ HasFrameColumns R := by
  let _ : RightRigidCategory (FDComod.{u, u} k H) :=
    { rightDual := fun V => (FDComod.nonempty_hasRightDual V).some }
  have hs : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨s, hs⟩ := hs
  have hG := exists_sectionsInverse hη hs
  obtain ⟨G, hG, hGe, hGR⟩ := hG
  let p := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (isSymmetricMonoidal_qcoh Z).isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  have he := (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  have hk := keepsScalars_inverse (a' := resolutionsMap k H) hs.1 hs.restrict_eq hG.1 he hGR
  have hΘ := hGR
  obtain ⟨-, Θ, h₀, h₁, hΘ, hinv⟩ := hΘ
  have hE := exists_sliceValue hm hs
  obtain ⟨w, hw, hi, hA, E, hE, hEe, hι, hEp⟩ := hE
  have hl := isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG
  have hν := exists_originIso hl p hE
    (F := G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq)
    ((congrArg (G ≫ ·) hEp).trans (Category.assoc _ _ _).symm) h₀ h₁ hΘ fun c => by
      obtain ⟨e, he, he'⟩ := hinv c
      exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre _ _).ι) he (he'.map _)
  obtain ⟨ν, hν, hν'⟩ := hν
  have he' := exists_forgetColours_iso hl p hE hEe ν hν
  obtain ⟨e, hem, he'⟩ := he'
  have := additive_groundSheaves hG hl p hGe
  have hΨ := map_smul_groundSheaves hG hl p hk
  let R : RepresentationVectors (pullbackColourMap hm p) k H :=
    (RepresentationVectors.ofComplexes (groundSheaves hl p) hΨ).map e.hom
  refine ⟨R, fun V r b N => ?_, fun V => ⟨Vᘁ, ⟨inferInstance⟩, ?_⟩,
    fun {ψ} hψ {t} ht a {z} hz => ?_⟩
  · have h := bijective_valueVector (groundSheaves hl p) hΨ (V := forgetRep Vᘁ)
      (b.dualBasis.map (FDComod.covector V).symm) N
    refine (congrArg Function.Bijective (funext fun g => funext fun i => ?_)).mp
      (h.comp (e.app (repColour Vᘁ)).symm.homFromEquiv.bijective)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun ξ => valueVector (groundSheaves hl p) hΨ (forgetRep Vᘁ)
      ((FDComod.covector V).symm ξ) ≫ e.hom.app (repColour Vᘁ) ≫ g) (congrFun b.coe_dualBasis i)
  · have h := isRepresentationClass_complexSheaf hs hG.1 hGR (degreeZero Vᘁ)
    exact h
  · have γ := (nonempty_torsorPoints_iso hψ ht hs).some
    let v (V : FDComod.{u, u} k H) : (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ pullbackColourMap hm p).obj (repColour V) := e.hom.app (repColour V)
    have hc := exists_frameColumns hE hl rfl h₀ h₁ hinv p hw hi hA hι hν hν'
      (v := v) (fun V => he' (repColour V)) ht.1 γ a hz
    obtain ⟨c₀, hc₀⟩ := hc
    refine ⟨c₀, fun V n b K i => ?_⟩
    have h := hc₀ Vᘁ (b.dualBasis.map (FDComod.covector V).symm)
      (funext₂ fun l i => FDComod.coeff_dual b i l) i
    obtain ⟨τ, hτ⟩ := h
    refine ⟨τ, fun j => ?_⟩
    have h := hτ j (congrArg (FDComod.covector V).symm (congrFun b.coe_dualBasis j)) rfl
    refine Eq.trans ?_ (h.trans (funext fun l => congrArg _
      (RightComodule.antipode_antipode_of_commRing _)))
    rfl

end SatakeTheory.CoarseFunctor

end
