import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalColours
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeDualising
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineCancellation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedCoherent
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.AffineResolutions

/-!
# Resolutions on the zeros of a section

Let `z` be a section of an affine map of smooth perfect Artin stacks.  It is a closed immersion, so
the direct image of the structure sheaf has a dual.  All sheaves on its source are pullbacks, so the
dualising sheaf has a dual too, also after base change.  Hence on a base change of `z` to a smooth
stack coherent sheaves have resolutions and coresolutions by compact sheaves.

## Main results

* `SatakeTheory.isAffineMorphismWith_pathReplacement_of_section`: sections are closed.
* `SatakeTheory.exists_isEquivalence_strictPullback`: the zeros of a section.
* `SatakeTheory.exists_resolutions_of_isPullback`: resolutions.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick ZeroObject
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.animatedAlgebras (piZeroMap)

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] {Z V : Prestack k}

/-- The inclusion in the path replacement is an equivalence. -/
theorem isEquivalence_points_incl (z : Z ⟶ V) :
    InfinityCat.IsEquivalence (Hom.points (pathReplacement.incl z)) :=
  isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_section
    (pathReplacement.incl_snd z)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id z.hom V.property))

/-- **The zero locus of a section** is equivalent to a strict pullback. -/
theorem exists_isEquivalence_strictPullback {U : Prestack k} (z : Z ⟶ V) (s : U ⟶ V) :
    ∃ w : fibreProduct z s ⟶ strictPullback (pathReplacement.proj s) (pathReplacement.proj z)
      (pathReplacement.leftFibrations_points z), InfinityCat.IsEquivalence (Hom.points w) := by
  have sq := isPullback_points_toPathReplacement z s
  have hi : Hom.points (pathReplacement.incl z) ≫ Hom.points (pathReplacement.proj z) =
      Hom.points z := congrArg Hom.points (pathReplacement.incl_proj z)
  let m := sq.isoPullback.hom ≫ Limits.pullback.map (Hom.points (pathReplacement.proj s))
    (Hom.points z) (Hom.points (pathReplacement.proj s)) (Hom.points (pathReplacement.proj z))
      (𝟙 _) (Hom.points (pathReplacement.incl z)) (𝟙 _) (by simp) (by simp [hi])
  have hm : m ≫ Limits.pullback.fst _ _ = Hom.points (fibreProduct.toPathReplacement z s) :=
    (Category.assoc _ _ _).trans ((congrArg (sq.isoPullback.hom ≫ ·)
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _))).trans sq.isoPullback_hom_fst)
  refine ⟨ObjectProperty.homMk (Over.homMk m ?_), ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pathReplacement s).proj) hm).trans (Hom.points_proj _))
  · exact (isEquivalence_of_isIso sq.isoPullback.hom).comp (isEquivalence_pullback_map_snd
      (pathReplacement.leftFibrations_points s) hi (isEquivalence_points_incl z))

variable [CharZero k]

/-- **The path replacement of a section** of an affine map is closed. -/
theorem isAffineMorphismWith_pathReplacement_of_section {f : V ⟶ Z} {z : Z ⟶ V} (hz : z ≫ f = 𝟙 Z)
    (hf : IsAffineMorphism (Hom.points f)) :
    IsAffineMorphismWith V.proj {e | Function.Surjective (piZeroMap e)}
      (Hom.points (pathReplacement.proj z)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  have : Quasicategory V.points := quasicategory_of_leftFibrations V.property
  have e : Hom.points (pathReplacement.incl z) ≫ Hom.points (pathReplacement.proj z) =
    Hom.points z := congrArg Hom.points (pathReplacement.incl_proj z)
  have hz' : Hom.points z ≫ Hom.points f = 𝟙 Z.points := congrArg Hom.points hz
  have ha : IsAffineMorphism (Hom.points (z ≫ f)) := by
    rw [hz]
    exact isAffineMorphism_of_trivialFibrations (t := 𝟙 Z.points)
      (MorphismProperty.rlp_of_isIso _ _)
  have ha' : IsAffineMorphism (Hom.points (pathReplacement.proj z)) :=
    LanglandsSpectral.isAffineMorphism_pathReplacement_proj z f hf ha
  have h := isAffineMorphismWith_of_section V.property Z.property hz' (Hom.points_proj f) hf
    ((isAffineMorphism_pathReplacement_iff z).1 (isAffineMorphism_dgPointsMap _
      (pathReplacement.leftFibrations_points z) (isEquivalence_toAnimated k) ha'))
  have hp : SSet.leftFibrations (Hom.points (pathReplacement.proj z) ≫ V.proj) := by
    rw [Hom.points_proj]
    exact (pathReplacement z).property
  exact (e ▸ h).of_isEquivalence_comp surjective_piZeroMap_δ_one
    surjective_piZeroMap_of_isInvertibleEdge V.property hp (isEquivalence_points_incl z)

/-- **The path replacement of a map from a smooth perfect Artin stack** is one. -/
theorem isPerfectArtinStack_pathReplacement (z : Z ⟶ V) (hZ : IsPerfectArtinStack Z)
    (hs : IsSmoothStack Z) :
    IsPerfectArtinStack (pathReplacement z) ∧ IsSmoothStack (pathReplacement z) := by
  have hA := isPerfectArtinStack_of_equivalence _ (isEquivalence_points_incl z) hZ
  refine ⟨hA, hA.1.isSmoothStack_iff.2 fun y hy => ?_⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (pathReplacement z).property
  have := quasicategory_of_leftFibrations Z.property
  let p : pathReplacement z ⟶ Z := fibreProduct.snd (𝟙 V) z
  have hp : InfinityCat.IsEquivalence (Hom.points p) :=
    isEquivalence_of_trivialFibration (Hom.points p) fun _ =>
      InfinityCat.pathFibreProduct.trivialFibrations_snd_id z.hom V.property _
        (MorphismProperty.monomorphisms.infer_property _)
  have h := hs.isSmoothOverBase (IsSmoothPoint.app_of_isEquivalence p.hom hp hy)
  rwa [show Z.proj.app _ ((Hom.points p).app _ y) = (pathReplacement z).proj.app _ y from
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj p) (op ⦋0⦌)) y] at h

/-- The structure sheaf of a smooth stack is coherent on smooth affines. -/
theorem isCoherent_valueTuple_structureSheaf (hs : IsSmoothStack Z)
    (y : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((valueTuple Z (structureSheaf Z) y.1).obj a).toDGModule.IsCoherent := by
  obtain ⟨e, he⟩ := hs.isSmoothOverBase (isSmoothPoint_of_mem_smoothPoints y)
  exact isCoherent_structureSheaf Z y.1
    (isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k)))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Sheaves on the path replacement of a section** are pullbacks. -/
theorem exists_pullback_proj_iso {f : V ⟶ Z} {z : Z ⟶ V} (hz : z ≫ f = 𝟙 Z)
    (D : ColoursQCoh hm (pathReplacement z)) :
    ∃ N, Nonempty ((pullbackColourMap hm (pathReplacement.proj z)).obj N ≅ D) := by
  let I := pullbackColourMap hm (pathReplacement.incl z)
  have : I.IsEquivalence := isEquivalence_pullbackColourMap hm _ (isEquivalence_points_incl z)
  obtain ⟨j⟩ := nonempty_colourPullback_section hm hz
  refine ⟨(pullbackColourMap hm f).obj (I.obj D), ⟨I.preimageIso ?_⟩⟩
  exact (pullbackColourMapComp hm (pathReplacement.incl z) (pathReplacement.proj z)).app _ ≪≫
    eqToIso (congrArg (fun m => (pullbackColourMap hm m).obj _) (pathReplacement.incl_proj z)) ≪≫
      j.app (I.obj D)

variable {f : V ⟶ Z} {z : Z ⟶ V}

/-- **The direct image of the structure sheaf** along a section of an affine map has a dual. -/
theorem exists_exactPairing_section (hz : z ≫ f = 𝟙 Z) (hf : IsAffineMorphism (Hom.points f))
    (hZ : IsPerfectArtinStack Z) (hZs : IsSmoothStack Z) (hV : IsArtinStack V)
    (hVs : IsSmoothStack V) {R : ColoursQCoh hm (pathReplacement z) ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm (pathReplacement.proj z) ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  obtain ⟨-, hs⟩ := isPerfectArtinStack_pathReplacement z hZ hZs
  obtain ⟨e⟩ : Nonempty ((hoToColours hm (pathReplacement z)).obj
      (hoObj (structureSheaf (pathReplacement z))) ≅ 𝟙_ _) :=
    nonempty_objColour_iso_unit (C := qcohMonoidal hm (pathReplacement z))
      ((isUnitVertex_structureSheaf _).isUnitObject (isSymmetricMonoidal_qcohProj hm _))
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isCoherent hV hVs (pathReplacement.proj z)
    (pathReplacement.leftFibrations_points z)
    (isAffineMorphismWith_pathReplacement_of_section hz hf)
    (isCoherent_valueTuple_structureSheaf hs) adj
  exact ⟨P, ⟨exactPairingCongrLeft (R.mapIso e.symm)⟩⟩

/-- Direct images along maps of perfect Artin stacks have right adjoints. -/
theorem isLeftAdjoint_pushforward {T Y : Prestack k} (hT : IsPerfectArtinStack T)
    (hY : IsPerfectArtinStack Y) {a : T ⟶ Y} {q : ColoursQCoh hm T ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm a ⊣ q) : q.IsLeftAdjoint := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨G, a₀, -⟩ := exists_pushforward_perfect hm a hT hY
  obtain ⟨R, ⟨b₀⟩⟩ := exists_rightAdjoint_pushforward hm a hT hY a₀
  exact isLeftAdjoint_colourFunctor_rightAdjoint (isSymmetricMonoidalFunctor_pullback hm a) a₀ b₀
    adj

/-- **Resolutions on a base change of a section** of an affine map between smooth stacks. -/
theorem exists_resolutions_of_isPullback {T Y : Prestack k} (hz : z ≫ f = 𝟙 Z)
    (hf : IsAffineMorphism (Hom.points f)) (hZ : IsPerfectArtinStack Z) (hZs : IsSmoothStack Z)
    (hV : IsPerfectArtinStack V) (hVs : IsSmoothStack V) (hT : IsPerfectArtinStack T)
    (hY : IsPerfectArtinStack Y) (hYs : IsSmoothStack Y) {σ : Y ⟶ V}
    (hσ : leftFibrations (Hom.points σ)) {a : T ⟶ Y} {b : T ⟶ pathReplacement z}
    (w : b ≫ pathReplacement.proj z = a ≫ σ)
    (hsq : IsPullback (Hom.points b) (Hom.points a) (Hom.points (pathReplacement.proj z))
      (Hom.points σ)) {t : TStructure (ColoursQCoh hm T)}
    (ht : ∀ F, t.le 0 ((toColours hm T).obj (hoObj F)) ↔ F ∈ connectiveSheaves T) :
    ∃ R : ObjectProperty (ColoursQCoh hm T), R.IsClosedUnderIsomorphisms ∧
      (∀ M : (QCoh T : SSet.{u + 1}) _⦋0⦌, (∀ (y : (smoothPoints T : SSet.{u + 1}) _⦋0⦌) (a),
        ((valueTuple T M y.1).obj a).toDGModule.IsCoherent) → R ((toColours hm T).obj (hoObj M))) ∧
      HasResolutions t (fun P => factorsFiniteSums.{u} _ P ∧ t.le 0 P) R ∧
      ∀ M, R M → ∃ b, ∀ n, t.ge n M →
        HasCoresolutions t (fun P => factorsFiniteSums.{u} _ P ∧
          ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b M := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations T.property
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations (pathReplacement z).property
  let π := pathReplacement.proj z
  have hπ := pathReplacement.leftFibrations_points z
  have hW := (isPerfectArtinStack_pathReplacement z hZ hZs).1
  have hc := isAffineMorphismWith_pathReplacement_of_section hz hf
  have hc' : IsAffineMorphism (Hom.points π) := fun x =>
    (hc.exists_initial x).imp fun _ h => h.1
  have hal : leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hπ
  have hac : IsAffineMorphismWith Y.proj {e | Function.Surjective (piZeroMap e)} (Hom.points a) :=
    IsAffineMorphismWith.of_isPullback surjective_piZeroMap_δ_one
      surjective_piZeroMap_of_isInvertibleEdge V.property (Hom.points_proj σ) hc hsq hσ
  have haa : IsAffineMorphism (Hom.points a) := fun x =>
    (hac.exists_initial x).imp fun _ h => h.1
  obtain ⟨R, adjR, hR⟩ := exists_affineProjection hm π hπ hc'
  obtain ⟨q, adj, hq⟩ := exists_affineProjection hm a hal haa
  have := isLeftAdjoint_pushforward hW hV adjR
  have := isLeftAdjoint_pushforward hT hY adj
  let adjS := CategoryTheory.Adjunction.ofIsLeftAdjoint R
  let adj' := CategoryTheory.Adjunction.ofIsLeftAdjoint q
  obtain ⟨R', ⟨_⟩⟩ := exists_exactPairing_section hz hf hZ hZs hV.1 hVs adjR
  obtain ⟨N, ⟨e⟩⟩ := exists_pullback_proj_iso (hm := hm) hz (R.rightAdjoint.obj (𝟙_ _))
  have : HasCoproductsOfShape ℕ (ColoursQCoh hm (pathReplacement z)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have := IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
    (C := ColoursQCoh hm (pathReplacement z))
  obtain ⟨S', ⟨_⟩⟩ := adjR.exists_exactPairing_of_iso_map adjS (V := R') e
  obtain ⟨ε, hε, -, hE⟩ := exists_baseChangeSquare hm π hπ hc' σ w hsq
  have := hE adjR adj
  have := (reflectsIsomorphisms_affinePushforward haa adj).1
  let j := adjR.exchangeMap adj ε.hom (𝟙_ _)
  let i := adj'.homEquiv _ _ (adjR.squareTrace adj ε (adjS.counit.app (𝟙_ _)))
  have : IsIso i := adjR.isIso_homEquiv_squareTrace adj ε adjS adj' (V := R')
  let := Functor.Monoidal.mapExactPairing (pullbackColourMap hm σ) (R.obj (𝟙_ _)) R'
  let := Functor.Monoidal.mapExactPairing (pullbackColourMap hm b) (R.rightAdjoint.obj (𝟙_ _)) S'
  have hq₁ : factorsFiniteSums.{u} _ (q.obj (𝟙_ _)) :=
    (factorsFiniteSums_iff_exactPairing hY _).2 ⟨(pullbackColourMap hm σ).obj R',
      ⟨exactPairingCongrLeft
      (asIso j ≪≫ q.mapIso (Functor.Monoidal.εIso (pullbackColourMap hm b)).symm).symm⟩⟩
  have hr₁ : factorsFiniteSums.{u} _ (q.rightAdjoint.obj (𝟙_ _)) :=
    (factorsFiniteSums_iff_exactPairing hT _).2
      ⟨(pullbackColourMap hm b).obj S', ⟨exactPairingCongrLeft (asIso i).symm⟩⟩
  have h := hasResolutions_of_affineMap hT hY haa adj hq adj' hq₁ hr₁ ht
  exact ⟨_, inferInstance, fun M hM => (factorsFiniteSums_iff_exactPairing hY _).2
    (exists_exactPairing_of_isCoherent hY.1 hYs a hal hac hM adj), h⟩

end SatakeTheory

end
