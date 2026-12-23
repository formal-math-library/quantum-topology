import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Maps of prestacks whose pushforward preserves coproducts

Pushforward of sheaves along a map of prestacks is the right adjoint of pullback.  The maps for
which it exists and preserves coproducts contain the base changes of affine left fibrations and are
closed under composition and under base change along a closed part.  The property can be tested on
pieces of the target that detect zero sheaves, if pullback to these pieces has left adjoints
universally.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, Section 2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HasCocontinuousPush`: the property, with
  `SatakeTheory.CoarseFunctor.HasCocontinuousPush.comp`.
* `SatakeTheory.CoarseFunctor.isIso_unit_of_mono`: left adjoints of pullback to a closed part.
* `SatakeTheory.CoarseFunctor.nonempty_baseChangeIso`: base change for left adjoints of pullback.
* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_of_mono`: right adjoints of tensor products with
  pullbacks, after base change along a closed part.
* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.of_mono`: base change along a closed part.
* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.of_isAffineMorphism`: affine left fibrations.
* `SatakeTheory.CoarseFunctor.HasCocontinuousPush.of_cover`: pieces of the target.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

/-- Universal arrows to the values of an equivalence are isomorphisms. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.isIso_of_isEquivalence {C D : Type*} [Category* C]
    [Category* D] {G : D ⥤ C} [G.IsEquivalence] {M : C} {N : D} {η : M ⟶ G.obj N}
    (h : G.IsUniversalArrowTo η) : IsIso η := by
  let adj := G.asEquivalence.symm.toAdjunction
  have := (adj.isUniversalArrowTo_iff η).1 h
  have : IsIso adj.unit := inferInstanceAs (IsIso G.asEquivalence.symm.unit)
  rw [← (adj.homEquiv M N).apply_symm_apply η, adj.homEquiv_unit]
  exact IsIso.comp_isIso' inferInstance (G.map_isIso _)

/-- The isomorphism of left adjoints in a square with a tensor product, if the square keeps
universal arrows. -/
theorem CategoryTheory.Adjunction.nonempty_tensoredBaseChangeIso {C D C' D' : Type*} [Category* C]
    [Category* D] [Category* C'] [Category* D'] [MonoidalCategory C'] [MonoidalCategory D']
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) {L' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : L' ⊣ G')
    [G'.Monoidal] {v : C ⥤ C'} {u : D ⥤ D'} (e : G ⋙ v ≅ u ⋙ G') (c : D')
    (h : ∀ {M : C} {N : D} {η : M ⟶ G.obj N}, G.IsUniversalArrowTo η → G'.IsUniversalArrowTo
      ((v.map η ≫ e.hom.app N) ▷ G'.obj c ≫ Functor.LaxMonoidal.μ G' (u.obj N) c)) :
    Nonempty ((v ⋙ tensorRight (G'.obj c)) ⋙ L' ≅ L ⋙ u ⋙ tensorRight c) := by
  let e' : G ⋙ v ⋙ tensorRight (G'.obj c) ≅ (u ⋙ tensorRight c) ⋙ G' :=
    Functor.isoWhiskerRight e (tensorRight (G'.obj c)) ≪≫
      Functor.isoWhiskerLeft u (Functor.Monoidal.commTensorRight G' c)
  have h (M) := (adj.isIso_mate_app_iff adj' e' M).2 fun N η hη => by simpa [e'] using h hη
  exact ⟨@asIso _ _ _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h)⟩

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Pullback of sheaves along a map has a right adjoint that preserves coproducts. -/
def HasCocontinuousPush {Y Z : Prestack k} (f : Y ⟶ Z) : Prop :=
  ∃ S : ColoursQCoh hm Y ⥤ ColoursQCoh hm Z, Nonempty (pullbackColourMap hm f ⊣ S) ∧
    ∀ I : Type u, PreservesColimitsOfShape (Discrete I) S

/-- Pullback along an isomorphism is an equivalence. -/
theorem isEquivalence_pullbackColourMap_of_isIso {Y Z : Prestack k} (f : Y ⟶ Z) [IsIso f] :
    (pullbackColourMap hm f).IsEquivalence := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have : IsIso (Hom.points f) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f))
  exact isEquivalence_pullbackColourMap hm f (isEquivalence_of_isIso _)

variable {hm} in
/-- **The left adjoint of pullback along a monomorphism** is fully faithful, if pullback has left
adjoints universally. -/
theorem isIso_unit_of_mono {Y Y₀ : Prestack k} {r : Y₀ ⟶ Y} (hr : IsUniversallyLeftAdjointable r)
    (hr' : leftFibrations (Hom.points r)) [Mono (Hom.points r)]
    {L : ColoursQCoh hm Y₀ ⥤ ColoursQCoh hm Y} (adj : L ⊣ pullbackColourMap hm r) :
    IsIso adj.unit := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have h (M) : IsIso (adj.unit.app M) := by
    have w : 𝟙 Y₀ ≫ r = 𝟙 Y₀ ≫ r := rfl
    obtain ⟨e, -, he⟩ := exists_colourPullback_square w
    have := isEquivalence_pullbackColourMap_of_isIso hm (𝟙 Y₀)
    have h : IsIso ((pullbackColourMap hm (𝟙 Y₀)).map (adj.unit.app M) ≫ e.hom.app _) :=
      (isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
        (hr.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hr'
          (IsKernelPair.id_of_mono (Hom.points r)) w hζ)
            (adj.isUniversalArrowTo_unit M) he).isIso_of_isEquivalence
    have := IsIso.of_isIso_comp_right
      ((pullbackColourMap hm (𝟙 Y₀)).map (adj.unit.app M)) (e.hom.app _)
    exact isIso_of_reflects_iso _ (pullbackColourMap hm (𝟙 Y₀))
  exact NatIso.isIso_of_isIso_app _

section BaseChange

variable {hm} {Y Z Y₀ Z₀ : Prestack k} {r : Y₀ ⟶ Y} {s : Z₀ ⟶ Z} {f₀ : Y₀ ⟶ Z₀} {f : Y ⟶ Z}
  (hs : IsUniversallyLeftAdjointable s) (hs' : leftFibrations (Hom.points s))
  (sq : IsPullback (Hom.points f₀) (Hom.points r) (Hom.points s) (Hom.points f))

include hs hs' sq

/-- **Base change** for left adjoints of pullback. -/
theorem nonempty_baseChangeIso {s' : ColoursQCoh hm Z₀ ⥤ ColoursQCoh hm Z}
    (adjS : s' ⊣ pullbackColourMap hm s) {r' : ColoursQCoh hm Y₀ ⥤ ColoursQCoh hm Y}
    (adjR : r' ⊣ pullbackColourMap hm r) :
    Nonempty (pullbackColourMap hm f₀ ⋙ r' ≅ s' ⋙ pullbackColourMap hm f) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have w : f₀ ≫ s = r ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h (M) := (adjS.isIso_mate_app_iff adjR e M).2 fun N η hη =>
    isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
      (hs.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hs' sq w hζ) hη he
  exact ⟨@asIso _ _ _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h)⟩

/-- **Base change and the projection formula** for left adjoints of pullback. -/
theorem nonempty_tensoredBaseChangeIso {s' : ColoursQCoh hm Z₀ ⥤ ColoursQCoh hm Z}
    (adjS : s' ⊣ pullbackColourMap hm s) {r' : ColoursQCoh hm Y₀ ⥤ ColoursQCoh hm Y}
    (adjR : r' ⊣ pullbackColourMap hm r) (c : ColoursQCoh hm Y) :
    Nonempty ((pullbackColourMap hm f₀ ⋙ tensorRight ((pullbackColourMap hm r).obj c)) ⋙ r' ≅
      s' ⋙ pullbackColourMap hm f ⋙ tensorRight c) := by
  have w : f₀ ≫ s = r ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  exact adjS.nonempty_tensoredBaseChangeIso adjR e c fun hη =>
    isUniversalArrowTo_pullback_tensor hs hs' sq (fun A => ⟨_, he A⟩) hη c

/-- **Base change along a closed part** keeps the right adjoints of tensor products with
pullbacks. -/
theorem exists_rightAdjoint_of_mono [Mono (Hom.points s)] {c : ColoursQCoh hm Y}
    (h : ∃ R, Nonempty (pullbackColourMap hm f ⋙ tensorRight c ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R) :
    ∃ R, Nonempty (pullbackColourMap hm f₀ ⋙ tensorRight ((pullbackColourMap hm r).obj c) ⊣ R) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨G, ⟨adj⟩, hG⟩ := h
  have hr : IsUniversallyLeftAdjointable r := hs.of_isPullback hs' sq
  have hr' : leftFibrations (Hom.points r) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hs'
  have : Mono (Hom.points r) := MorphismProperty.of_isPullback (P := .monomorphisms _) sq ‹_›
  have : (pullbackColourMap hm s).IsRightAdjoint := isRightAdjoint_colourPullback hm hs
  have : (pullbackColourMap hm r).IsRightAdjoint := isRightAdjoint_colourPullback hm hr
  let adjS := Adjunction.ofIsRightAdjoint (pullbackColourMap hm s)
  let adjR := Adjunction.ofIsRightAdjoint (pullbackColourMap hm r)
  have := isIso_unit_of_mono hr hr' adjR
  obtain ⟨i⟩ := nonempty_tensoredBaseChangeIso hs hs' sq adjS adjR c
  refine ⟨(pullbackColourMap hm r).leftAdjoint ⋙ G ⋙ pullbackColourMap hm s,
    ⟨(adjS.comp adj).restrictFullyFaithful (Functor.FullyFaithful.id _)
      adjR.fullyFaithfulLOfIsIsoUnit i.symm (Iso.refl _)⟩, fun J => ?_⟩
  have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) s J
  have : PreservesColimitsOfShape (Discrete J) (pullbackColourMap hm r).leftAdjoint :=
    adjR.leftAdjoint_preservesColimits.preservesColimitsOfShape
  infer_instance

/-- **Base change along a closed part** keeps the existence of a pushforward that preserves
coproducts. -/
theorem HasCocontinuousPush.of_mono [Mono (Hom.points s)] (hf : HasCocontinuousPush hm f) :
    HasCocontinuousPush hm f₀ := by
  obtain ⟨S, ⟨adj⟩, hS⟩ := hf
  let e (W : Prestack k) : tensorRight (𝟙_ (ColoursQCoh hm W)) ≅ 𝟭 _ := rightUnitorNatIso _
  obtain ⟨S', ⟨adj'⟩, hS'⟩ := exists_rightAdjoint_of_mono hs hs' sq (c := 𝟙_ _) ⟨S,
    ⟨adj.ofNatIsoLeft ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (e Y).symm)⟩, hS⟩
  exact ⟨S', ⟨adj'.ofNatIsoLeft (Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso
    (Functor.Monoidal.εIso (pullbackColourMap hm r)).symm ≪≫ e Y₀) ≪≫ Functor.rightUnitor _)⟩, hS'⟩

end BaseChange

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours Tori.preservesCoproducts_pullbackColourMap

variable {hm} in
/-- Compact generators are transported along isomorphisms. -/
theorem HasCompactGenerators.of_iso {Y Z : Prestack k} (e : Y ≅ Z)
    (h : HasCompactGenerators.{u} (ColoursQCoh hm Z)) :
    HasCompactGenerators.{u} (ColoursQCoh hm Y) :=
  have := isEquivalence_pullbackColourMap_of_isIso hm e.inv
  .of_conservative (A := PUnit.{u + 1}) (R := fun _ => pullbackColourMap hm e.inv)
    (fun _ => (pullbackColourMap hm e.inv).asEquivalence.symm.toAdjunction)
    (fun M hM => .of_full_of_faithful_of_isZero _ M (hM PUnit.unit)) fun _ => h

namespace HasCocontinuousPush

variable {hm} {Y Z T : Prestack k} {f : Y ⟶ Z} {g : Z ⟶ T}

/-- Such maps compose. -/
theorem comp (hf : HasCocontinuousPush hm f) (hg : HasCocontinuousPush hm g) :
    HasCocontinuousPush hm (f ≫ g) := by
  obtain ⟨S, ⟨a⟩, hS⟩ := hf
  obtain ⟨S', ⟨a'⟩, hS'⟩ := hg
  exact ⟨S ⋙ S', ⟨(a'.comp a).ofNatIsoLeft (pullbackColourMapComp hm f g)⟩, fun I =>
    comp_preservesColimitsOfShape _ _⟩

/-- Isomorphisms are such maps. -/
theorem of_iso (e : Y ≅ Z) : HasCocontinuousPush hm e.hom :=
  have := isEquivalence_pullbackColourMap_of_isIso hm e.hom
  ⟨_, ⟨(pullbackColourMap hm e.hom).asEquivalence.toAdjunction⟩, fun _ => inferInstance⟩

/-- Base changes of affine left fibrations are such maps. -/
theorem of_isAffineMorphism {Y₀ Z₀ : Prestack k} {a : Y ⟶ Y₀} {g : Y₀ ⟶ Z₀} {b : Z ⟶ Z₀}
    (hg : leftFibrations (Hom.points g)) (ha : IsAffineMorphism (Hom.points g))
    (sq : IsPullback (Hom.points a) (Hom.points f) (Hom.points g) (Hom.points b)) :
    HasCocontinuousPush hm f := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z₀
  have hf : leftFibrations (Hom.points f) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hg
  have ha' : IsAffineMorphism (Hom.points f) :=
    ha.of_isPullback_over hg Z₀.property (by rw [Hom.points_proj b]; exact Z.property) sq
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm f hf ha'
  exact ⟨S, ⟨adj⟩, preservesCoproducts_affinePushforward hf ha' adj⟩

/-- **Pushforwards that preserve coproducts exist locally**: they may be found over pieces of the
target that detect zero sheaves. -/
theorem of_cover {A : Type u} {T Y' : A → Prestack k} {t : ∀ a, T a ⟶ Z} {y : ∀ a, Y' a ⟶ Y}
    {f' : ∀ a, Y' a ⟶ T a} (ht : ∀ a, IsUniversallyLeftAdjointable (t a))
    (ht' : ∀ a, leftFibrations (Hom.points (t a)))
    (sq : ∀ a, IsPullback (Hom.points (f' a)) (Hom.points (y a)) (Hom.points (t a)) (Hom.points f))
    (hZ : ∀ M : ColoursQCoh hm Z,
      (∀ a, IsZero ((pullbackColourMap hm (t a)).obj M)) → IsZero M)
    (hT : ∀ a, HasCompactGenerators.{u} (ColoursQCoh hm (T a)))
    (hf' : ∀ a, HasCocontinuousPush hm (f' a)) : HasCocontinuousPush hm f := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  choose S hS hS' using hf'
  have hS (a) := (hS a).some
  have h (a) : (pullbackColourMap hm (t a)).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (ht a)
  have h' (a) : (pullbackColourMap hm (y a)).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm ((ht a).of_isPullback (ht' a) (sq a))
  let adj (a) := Adjunction.ofIsRightAdjoint (pullbackColourMap hm (t a))
  let adj' (a) := Adjunction.ofIsRightAdjoint (pullbackColourMap hm (y a))
  have i (a) := (nonempty_baseChangeIso (ht a) (ht' a) (sq a) (adj a) (adj' a)).some
  exact exists_rightAdjoint_of_conservative (Φ := pullbackColourMap hm f) adj hZ hT
    (T := fun a => pullbackColourMap hm (y a) ⋙ S a) fun a =>
      ((hS a).comp (adj' a)).ofNatIsoLeft (i a)

end HasCocontinuousPush

end SatakeTheory.CoarseFunctor
