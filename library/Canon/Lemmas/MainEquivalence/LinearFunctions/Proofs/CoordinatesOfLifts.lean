import Canon.Lemmas.MainEquivalence.LinearFunctions.ComposedCoordinates
import Canon.Lemmas.MainEquivalence.LinearFunctions.UniversalLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Coordinates of families of lifts

Let `g : R ⟶ P` be an affine map of prestacks with coordinates `x`.  Then `x` are coordinates for
every base change of `g`.  Finitely many maps from `T` to `P` have universal lifts along `g` over an
affine map to `T`, and the coordinates of the lifts are coordinates for it.

## Main results

* `MainEquivalence.HasCoordinates.of_isPullback`: base change.
* `MainEquivalence.exists_isUniversalLifts`: families of lifts.
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  InfinityCat

noncomputable section

namespace MainEquivalence

/-- Isomorphic functors have the same coordinates. -/
theorem HasCoordinates.of_iso {C D J : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] {x : J → End (𝟙_ D)}
    (h : HasCoordinates F x) (e : F ≅ F') [NatTrans.IsMonoidal e.hom] : HasCoordinates F' x := by
  obtain ⟨b, β, t, hβ, ht, hl⟩ := h
  refine ⟨b, e.inv.app b ≫ β, t, fun N => ?_, ht, fun l => ?_⟩
  · refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((e.app N).homFromEquiv.bijective.comp (hβ N))
    exact (e.inv.naturality_assoc φ β).symm
  · have h₁ : ε F ≫ e.hom.app _ = ε F' := NatTrans.IsMonoidal.unit
    rw [e.inv.naturality_assoc, hl, ← cancel_epi (ε F'), ← h₁]
    simp

section Squares

variable {k : Type u} [CommRing k] {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V} {a : T ⟶ X}
  {b : T ⟶ U}

/-- A square of prestacks is a pullback if it is one on points. -/
theorem isPullback_of_points
    (h : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g)) :
    IsPullback a b f g := by
  refine ⟨⟨ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => ObjectProperty.homMk (Over.homMk (h.lift (Hom.points s.fst) (Hom.points s.snd)
      (congrArg Hom.points s.condition)) ?_)) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · change _ ≫ T.proj = s.pt.proj
    rw [← Hom.points_proj a, h.lift_fst_assoc, Hom.points_proj]
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_fst _ _ _))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ _))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.hom_ext
      ((congrArg Hom.points h₁).trans (h.lift_fst _ _ _).symm)
      ((congrArg Hom.points h₂).trans (h.lift_snd _ _ _).symm)))

/-- A pullback of prestacks along a left fibration is one on points. -/
theorem isPullback_points_of_isPullback (hg : SSet.leftFibrations (Hom.points g))
    (h : IsPullback a b f g) :
    IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g) := by
  have h' := strictPullback.isPullback_points f g hg
  have hP := isPullback_of_points h'
  exact h'.of_iso ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso (hP.isoIsPullback _ _ h))
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (congrArg Hom.points (hP.isoIsPullback_hom_fst _ _ h)).symm)
    ((Category.comp_id _).trans (congrArg Hom.points (hP.isoIsPullback_hom_snd _ _ h)).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Squares

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback
  quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {R P T W : Prestack k} {g : R ⟶ P} {J : Type u}
  {x : J → End (𝟙_ (sheafColours R))}

/-- **Coordinates after base change** of an affine left fibration. -/
theorem HasCoordinates.of_isPullback (hx : HasCoordinates (colourPullback g) x)
    (hg : SSet.leftFibrations (Hom.points g)) (ha : IsAffineMorphism (Hom.points g)) {t : T ⟶ P}
    {w : W ⟶ T} {q : W ⟶ R}
    (sq : IsPullback (Hom.points q) (Hom.points w) (Hom.points g) (Hom.points t)) :
    HasCoordinates (colourPullback w) fun j => mapUnit (colourPullback q) (x j) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e, he, -, h⟩ := RankOne.exists_baseChangeSquare hm g hg ha t
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) sq
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base P
  have hw : SSet.leftFibrations (Hom.points w) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hg
  have hw' : IsAffineMorphism (Hom.points w) :=
    ha.of_isPullback_over hg P.property (by rw [Hom.points_proj t]; exact T.property) sq
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm g hg ha
  obtain ⟨S', adj', -⟩ := exists_affineProjection hm w hw hw'
  have := preservesCoproducts_pullbackColourMap (hq := hm) t (Multiset J)
  have : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
  exact hx.square (s := colourPullback t) e.symm fun hβ N =>
    keepsCounits_of_isIso_exchangeMap adj adj' (h adj adj' _) _ hβ N

/-- **Coordinates of a composite** of maps. -/
theorem HasCoordinates.comp_pullback (hx : HasCoordinates (colourPullback g) x)
    (hg : HasCocontinuousPush (isCoCartesianFamily_moduleFamilyProj k) g) {f : W ⟶ R} {h : W ⟶ P}
    (w : f ≫ g = h) {J' : Type u} {y : J' → End (𝟙_ (sheafColours W))}
    (hy : HasCoordinates (colourPullback f) y) :
    HasCoordinates (colourPullback h) (Sum.elim (fun j => mapUnit (colourPullback f) (x j)) y) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S, ⟨adj⟩, hS⟩ := hg
  have := hS (Multiset J')
  have : NatTrans.IsMonoidal (eqToIso (pullbackColourMap_comp hm w)).hom :=
    isMonoidal_pullbackColourMap_comp hm w
  exact (hx.comp hy adj).of_iso (eqToIso (pullbackColourMap_comp hm w))

/-- Inverse images of functions along a composite. -/
theorem mapUnit_colourPullback {f : W ⟶ R} {h : W ⟶ P} (w : f ≫ g = h)
    (a : End (𝟙_ (sheafColours P))) :
    mapUnit (colourPullback f) (mapUnit (colourPullback g) a) = mapUnit (colourPullback h) a :=
  have := isMonoidal_pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k) w
  mapUnit_mapUnit _ (eqToHom (pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k) w)) a

/-- **Universal lifts exist** along a left fibration.  If it is affine, their coordinates are
coordinates for the map over which they exist. -/
theorem exists_isUniversalLifts (hg : SSet.leftFibrations (Hom.points g)) {K : Type u} [Finite K]
    {T : Prestack k} (a : K → (T ⟶ P)) : ∃ (W : Prestack k) (w : W ⟶ T) (q : K → (W ⟶ R)),
      IsUniversalLifts g a w q ∧ SSet.leftFibrations (Hom.points w) ∧
        (IsAffineMorphism (Hom.points g) → ∀ {J : Type u} {x : J → End (𝟙_ (sheafColours R))},
          HasCoordinates (colourPullback g) x →
            HasCocontinuousPush (isCoCartesianFamily_moduleFamilyProj k) w ∧
              HasCoordinates (colourPullback w) fun i : J × K =>
                mapUnit (colourPullback (q i.2)) (x i.1)) := by
  induction K using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨W, w, q, hq, hw, hx⟩ := h (a ∘ e)
    refine ⟨W, w, q ∘ e.symm, ?_, hw, fun ha J x h => ⟨(hx ha h).1, ?_⟩⟩
    · simpa [Function.comp_assoc] using hq.reindex e.symm
    · exact (hx ha h).2.reindex ((Equiv.refl J).prodCongr e.symm)
  | h_empty =>
    refine ⟨T, 𝟙 T, PEmpty.elim, .of_isEmpty _ _,
      MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _,
      fun _ J x _ => ⟨.of_iso (Iso.refl T), ?_⟩⟩
    have := isEquivalence_pullbackColourMap_id (isCoCartesianFamily_moduleFamilyProj k) T
    exact hasCoordinates_of_isEquivalence _
  | h_option h =>
    obtain ⟨W, w, q, hq, hw, hx⟩ := h (a ∘ some)
    have sq := strictPullback.isPullback_points (w ≫ a none) g hg
    refine ⟨_, _, _, hq.option (isPullback_of_points sq),
      MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq.flip hg) hw,
      fun ha J x h => ?_⟩
    obtain ⟨h₁, h₂⟩ := hx ha h
    refine ⟨.comp (.of_isAffineMorphism hg ha sq.flip) h₁, ?_⟩
    have h₃ := (h₂.comp_pullback h₁ rfl (h.of_isPullback hg ha sq.flip)).reindex
      (J' := J × Option _) ((Equiv.prodComm _ _).trans (optionProdEquiv.trans
        ((Equiv.sumComm _ _).trans ((Equiv.prodComm _ _).sumCongr (Equiv.refl _)))))
    refine (congrArg (HasCoordinates _) (funext fun i => ?_)).mp h₃
    obtain ⟨j, _ | i⟩ := i
    · rfl
    · exact mapUnit_colourPullback rfl _

end MainEquivalence

end
