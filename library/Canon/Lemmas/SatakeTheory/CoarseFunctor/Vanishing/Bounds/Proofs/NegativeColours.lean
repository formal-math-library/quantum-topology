import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousAdjunction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FinitePushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.TorsorPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedIndex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedRetract

/-!
# Maps from colours in negative degrees

Let `B` be the classifying stack of a connected reductive group and consider bundles near finite
subsets of a curve `X`, with or without a frame at a point.  Pushforward to the indices of a family
of subsets, a closed part of the tuples of points, exists and keeps bounds at field points.  So a
colour `O ⊗ p^* K` has no maps to a sheaf in negative degrees if `O` is dualisable and connective
and `K` has none to crystals in negative degrees.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_tensorClass`: maps from colours.
* `SatakeTheory.CoarseFunctor.exists_couniversal_toBase`: pushforward to the indices.
* `SatakeTheory.CoarseFunctor.exists_couniversal_toIndex`: pushforward from framed bundles.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsStatement LanglandsSpectral SatakeTheory.Tori InfinityCat FurtherNotions

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [CharZero k]

/-- **Colours have no maps to sheaves in negative degrees**, if pushforward keeps bounds at field
points and this holds for connective sheaves on the base. -/
theorem subsingleton_hom_tensorClass {T Z : Prestack k} {p : T ⟶ Z} {c : SheafClasses T}
    (hc : c ∈ dualisableClasses T) (hc' : c ∈ connectiveClasses T) {M : qcohHo.obj (op T)}
    (hM : fieldBound T (-1) M)
    (hp : ∀ V, fieldBound T (-1) V → ∃ (E : qcohHo.obj (op Z)) (a : (sheafPullback p).obj E ⟶ V),
      (∀ W, Function.Bijective fun φ : W ⟶ E => (sheafPullback p).map φ ≫ a) ∧
        fieldBound Z (-1) E) {K : qcohHo.obj (op Z)}
    (hK : ∀ E, fieldBound Z (-1) E → Subsingleton (K ⟶ E)) :
    Subsingleton ((tensorClass c).obj ((sheafPullback p).obj K) ⟶ M) := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  obtain ⟨adj⟩ := nonempty_adjunction_tensorClass o o'
  obtain ⟨E, a, ha, hE⟩ := hp _ (fieldBound_tensorClass (mem_boundedClasses_of_exactPairing
    (o := o) (o' := o') hc') hM)
  exact (adj.homEquiv _ _).subsingleton_congr.2
    ((Equiv.ofBijective _ (ha K)).subsingleton_congr.1 (hK E hE))

/-- **Couniversal arrows change base along a monomorphism** whose pullback has a left adjoint,
universally. -/
theorem exists_couniversal_of_mono {X Y X' Y' : Prestack k} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hg : IsUniversallyLeftAdjointable g) (hg' : SSet.leftFibrations (Hom.points g))
    [Mono (Hom.points g)] {a : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback (Hom.points a) (Hom.points f') (Hom.points f) (Hom.points g))
    (V : qcohHo.obj (op X')) :
    ∃ (V₁ : qcohHo.obj (op X)) (ζ : V ⟶ (sheafPullback a).obj V₁),
      (sheafPullback a).IsUniversalArrowTo ζ ∧
      ∀ (E : qcohHo.obj (op Y)) (θ : (sheafPullback f).obj E ⟶ V₁),
        (∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback f).map φ ≫ θ) →
        ∃ b : (sheafPullback f').obj ((sheafPullback g).obj E) ⟶ V,
          ∀ Z, Function.Bijective fun φ : Z ⟶ _ => (sheafPullback f').map φ ≫ b := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have ha : IsUniversallyLeftAdjointable a := hg.of_isPullback hg' sq.flip
  have ha' : SSet.leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq.flip hg'
  have : Mono (Hom.points a) :=
    MorphismProperty.of_isPullback (P := .monomorphisms _) sq.flip inferInstance
  obtain ⟨V₁, ζ, hζ, -⟩ := ha.exists_isKeptUniversal (isEquivalence_toAnimated k) V
  have h := (ha.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback ha'
    (IsKernelPair.id_of_mono (Hom.points a)) (rfl : 𝟙 X' ≫ a = 𝟙 X' ≫ a) hζ
  have : (sheafPullback (𝟙 X')).IsEquivalence := by
    rw [sheafPullback_id]
    infer_instance
  have : IsIso ((sheafPullback (𝟙 X')).map ζ) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ h.isIso_of_isEquivalence
  have : IsIso ζ := isIso_of_reflects_iso ζ (sheafPullback (𝟙 X'))
  have w : a ≫ f = f' ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  refine ⟨V₁, ζ, hζ, fun E θ hθ => ⟨(eqToHom (Functor.congr_obj (sheafPullback_square w).symm E) ≫
    (sheafPullback a).map θ) ≫ inv ζ, fun Z => ?_⟩⟩
  have h := (asIso ζ).symm.homToEquiv.bijective.comp
    (bijective_push_of_adjointable hg hg' sq w hθ Z)
  simpa only [Function.comp_def, Iso.homToEquiv, Equiv.coe_fn_mk, Iso.symm_hom, asIso_inv,
    Category.assoc] using h

variable {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **Pushforward to the indices** exists and keeps bounds at field points, for families that are a
closed part of the tuples. -/
theorem exists_couniversal_toBase {A : SubsetFamily X} {O : Type u} [Finite O] [Nonempty O]
    {f : A ⟶ .tuples X O} (hf : IsAdjointableMap f) (hf₁ : ∀ R, Function.Injective (f.index.app R))
    (hf₂ : HasFiniteFieldFibres f.index) {V : qcohHo.obj (op ((spreads X B).obj A))} {m : ℤ}
    (hV : fieldBound _ m V) : ∃ (E : qcohHo.obj (op ((functorDeRham k).obj A.index)))
      (a : (sheafPullback (spreadOver.toBase X B (familyMap X A.subset))).obj E ⟶ V),
        (∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback _).map φ ≫ a) ∧
          fieldBound _ m E := by
  let P : Prestack k ⥤ SSet.{u + 1} := ObjectProperty.ι _ ⋙ Over.forget _
  let s := (functorDeRham k).map f.index
  let t : (functorDeRham k).obj (SubsetFamily.tuples X O).index ≅ tuplesDeRham X O :=
    (tuplesMarks X O).symm
  let i := tuplesSpreadIso X B O
  have e : i.hom ≫ spreadProj X B O = spreadOver.toBase X B _ ≫ t.hom :=
    (Iso.eq_comp_inv (tuplesMarks X O)).2 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (tuplesSpreadIso_inv_toBase X B O).symm).trans (Iso.hom_inv_id_assoc _ _)))
  have sq₀ := spreadOver.isPullback_shrink_toBase B f.index hf.subset f.subset_le
  have sq₁ : IsPullback (Hom.points ((spreads X B).map f ≫ i.hom))
      (Hom.points (spreadOver.toBase X B (familyMap X A.subset)))
      (Hom.points (spreadProj X B O)) (Hom.points (s ≫ t.hom)) :=
    sq₀.of_iso (Iso.refl _) (P.mapIso i) (Iso.refl _) (P.mapIso t) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) (congrArg Hom.points e).symm
        (Category.id_comp _).symm
  have : IsIso (Hom.points t.inv) := inferInstanceAs (IsIso (P.mapIso t.symm).hom)
  have sq₂ : IsPullback (Hom.points (𝟙 _)) (Hom.points (s ≫ t.hom)) (Hom.points s)
      (Hom.points t.inv) :=
    have : IsIso (Hom.points (𝟙 ((functorDeRham k).obj A.index))) := inferInstanceAs (IsIso (𝟙 _))
    have h : 𝟙 _ ≫ s = (s ≫ t.hom) ≫ t.inv :=
      (Category.id_comp s).trans ((Category.assoc _ _ _).trans
        ((congrArg (s ≫ ·) t.hom_inv_id).trans (Category.comp_id s))).symm
    .of_horiz_isIso ⟨congrArg Hom.points h⟩
  have : Mono f.index :=
    have : ∀ R, Mono (f.index.app R) := fun R => (mono_iff_injective _).2 (hf₁ R)
    NatTrans.mono_of_mono_app _
  have : Mono (Hom.points s) := by
    have : IsIso (Hom.points ((functorDeRham k).map (𝟙 A.index))) := by
      rw [(functorDeRham k).map_id]
      exact inferInstanceAs (IsIso (𝟙 _))
    exact IsKernelPair.mono_of_isIso_fst
      (isPullback_functorDeRham (IsKernelPair.id_of_mono f.index))
  have : Mono (Hom.points (s ≫ t.hom)) :=
    MorphismProperty.of_isPullback (P := .monomorphisms _) sq₂ ‹_›
  have hs' : SSet.leftFibrations (Hom.points s) :=
    (isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp (Hom.points_proj _)
      ((functorDeRham k).obj _).property
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨V₁, ζ, hζ, h⟩ := exists_couniversal_of_mono (hf.index.of_isPullback hs' sq₂)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq₂ hs') sq₁ V
  have hV₁ := fieldBound_of_hasFiniteFieldFibres hf₂ hf.index (a := spreadOver.toBase X B _ ≫ 𝟙 _)
    (b := spreadProj X B O ≫ t.inv) (sq₁.flip.paste_horiz sq₂) hζ hV
  obtain ⟨G, ⟨adj⟩⟩ := exists_pushforward_spreadProj (X := X) (J := O) hη hH
    (isCoCartesianFamily_moduleFamilyProj k)
  let R : qcohHo.obj (op (spreadPrestack X B O)) ⥤ qcohHo.obj (op (tuplesDeRham X O)) :=
    (SSet.hoFunctor.map G.hom).toFunctor
  let a : sheafPullback (spreadProj X B O) ⊣ R := adj.homotopyCategoryAdjunction
  have ha (Z) : Function.Bijective fun φ : Z ⟶ R.obj V₁ =>
    (sheafPullback (spreadProj X B O)).map φ ≫ a.counit.app V₁ := (a.homEquiv _ _).symm.bijective
  obtain ⟨b, hb⟩ := h _ _ ha
  exact ⟨_, b, hb, fieldBound_sheafPullback _
    (fieldBound_of_couniversal_spreadProj hη hH hL ha hV₁)⟩

/-- Pushforward from framed bundles to the indices. -/
theorem exists_couniversal_toIndex {x : (algebraPoints X).sections} {A : FramedFamily x}
    {O : Type u} [Finite O] [Nonempty O] {f : A.obj ⟶ .tuples X O} (hf : IsAdjointableMap f)
    (hf₁ : ∀ R, Function.Injective (f.index.app R)) (hf₂ : HasFiniteFieldFibres f.index)
    {V : qcohHo.obj (op ((framedSpreads x _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H)))).obj A))} {m : ℤ} (hV : fieldBound _ m V) :
    ∃ (E : qcohHo.obj (op ((functorDeRham k).obj A.obj.index)))
      (a : (sheafPullback (toIndex _ _ A)).obj E ⟶ V),
        (∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback _).map φ ≫ a) ∧
          fieldBound _ m E := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  let q : (framedSpreads x _ (pointSlice.leftFibrations_points B
    (η.left.app _ (trivialTorsor k H)))).obj A ⟶ (spreads X B).obj A.obj :=
    torsor.proj η ((pointValue x B).app A)
  obtain ⟨E', a', ha'⟩ : ∃ (E : qcohHo.obj (op ((spreads X B).obj A.obj)))
      (a : (sheafPullback q).obj E ⟶ V), ∀ Z, Function.Bijective
        fun φ : Z ⟶ E => (sheafPullback q).map φ ≫ a := by
    have := quasicategory_dgAlgebra k
    have h : HasCocontinuousPush (isCoCartesianFamily_moduleFamilyProj k) q :=
      .of_isAffineMorphism (pointSlice.leftFibrations_points B _)
        (isAffineMorphism_trivialTorsor hη).1
        (strictPullback.isPullback_points ((pointValue x B).app A) _ _).flip
    obtain ⟨S, ⟨a⟩, -⟩ := h.exists_rightAdjoint
    exact ⟨S.obj V, a.counit.app V, fun Z => (a.homEquiv _ _).symm.bijective⟩
  obtain ⟨E, a, ha, hE⟩ := exists_couniversal_toBase hη hH hL hf hf₁ hf₂
    (fieldBound_of_couniversal_torsor hη ((pointValue x B).app A) ha' hV)
  have key : ∀ T, T = sheafPullback (spreadOver.toBase X B (familyMap X A.obj.subset)) ⋙
      sheafPullback q → ∃ (E : qcohHo.obj (op ((functorDeRham k).obj A.obj.index)))
        (a : T.obj E ⟶ V), (∀ Z, Function.Bijective fun φ : Z ⟶ E => T.map φ ≫ a) ∧
          fieldBound _ m E := by
    rintro _ rfl
    have h (Z) (φ : Z ⟶ E) : (sheafPullback q).map ((sheafPullback _).map φ ≫ a) ≫ a' =
        (sheafPullback _ ⋙ sheafPullback q).map φ ≫ (sheafPullback q).map a ≫ a' :=
      (congrArg (· ≫ a') ((sheafPullback q).map_comp _ a)).trans (Category.assoc _ _ _)
    exact ⟨E, _, fun Z => (congrArg Function.Bijective (funext (h Z))).mp ((ha' _).comp (ha Z)), hE⟩
  exact key _ (sheafPullback_comp _ _)

end SatakeTheory.CoarseFunctor

end
