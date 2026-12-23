import Canon.Lemmas.CategoryTheory.Monoidal.TwistedAdjunctions
import Canon.Lemmas.CategoryTheory.Monoidal.UniversalCounit
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectStackTransfer
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadParts

/-!
# Maps whose fibres have constant functions

Let `g : W' ⟶ V` be a map with perfect fibres, the pushforward of the functions on `W'` being the
functions on `V`.  By the projection formula inverse images along `g` are fully faithful.  By base
change this holds for the product of `g` with any prestack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `MainEquivalence.hasPerfectFibres_of_isPullback`: base changes of maps with perfect fibres.
* `MainEquivalence.nonempty_fullyFaithful_times`: inverse images are fully faithful.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open scoped Cardinal

noncomputable section

namespace MainEquivalence

/-- **A monoidal functor with the projection formula** is fully faithful as soon as the images of
the arrows to the unit are all arrows to its image. -/
theorem fullyFaithful_of_projectionMap {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
    {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)
    (h : ∀ A B, IsIso (adj.projectionMapRight A B)) {x : C} (t : x ≅ 𝟙_ C) {y : D}
    (f : F.obj x ⟶ y) [IsIso f] (hf : ∀ N, Function.Bijective fun φ : N ⟶ x => F.map φ ≫ f) :
    F.Full ∧ F.Faithful := by
  have hu := (adj.isIso_homEquiv_iff_bijective f).2 hf
  rw [adj.homEquiv_unit] at hu
  have := (NatTrans.isIso_app_iff_of_iso adj.unit t).1 (IsIso.of_isIso_comp_right _ (G.map f))
  have : ∀ M, IsIso (adj.unit.app M) := fun M => by
    have h' := h (𝟙_ D) M
    rw [adj.projectionMapRight_eq] at h'
    have := IsIso.of_isIso_comp_left (β_ (G.obj (𝟙_ D)) M).hom
      (adj.projectionMap M (𝟙_ D) ≫ G.map (β_ (F.obj M) (𝟙_ D)).hom)
    have := IsIso.of_isIso_comp_right (adj.projectionMap M (𝟙_ D))
      (G.map (β_ (F.obj M) (𝟙_ D)).hom)
    exact adj.isIso_unit_app_of_isIso_projectionMap M
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

variable {k : Type u} [Field k] [CharZero k]

/-- If the sheaves on a prestack are compactly generated, the compact ones dualisable, so are those
on an equivalent prestack. -/
theorem qcoh_perfect_of_isEquivalence {P Q : Prestack k} {e : P ⟶ Q}
    (he : InfinityCat.IsEquivalence (Hom.points e))
    (h : InfinityCat.IsCompactlyGenerated.{u} (QCoh P : SSet.{u + 1}) ∧
      ∀ x : (QCoh P : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        InfinityCat.IsDualisable (qcohProj P) x) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh Q : SSet.{u + 1}) ∧
      ∀ x : (QCoh Q : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        InfinityCat.IsDualisable (qcohProj Q) x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := hm.1.1
  have := quasicategory_moduleFamily k
  have hp : IsPointwiseEquivalence e := fun B => isWeakEquivalence_fibre_of_isEquivalence e he B
  have hu : InfinityCat.IsEquivalence (underlyingPullback e) :=
    isEquivalence_underlying_pullback_of_fibrewise e hp
  obtain ⟨hQ, hP, G, hFG, hGF⟩ := id hu
  have hG : InfinityCat.IsEquivalence G := ⟨hP, hQ, underlyingPullback e, hGF.symm, hFG.symm⟩
  refine ⟨⟨hQ, (hG.isPresentableRelativeTo_iff ℵ₀).1 h.1.2⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact InfinityCat.IsEquivalence.isDualisable_of_app (C := qcohMonoidal hm Q)
      (D := qcohMonoidal hm P) (isSymMonFunctor_pullback hm e)
      (isEquivalence_pullback_of_fibrewise e hp).1
      ((h.2 _).1 ((hu.isCardinalCompact_iff ℵ₀ x).2 hx))
  · exact (hu.isCardinalCompact_iff ℵ₀ x).1 ((h.2 _).2 (isDualisable_map (C := qcohMonoidal hm Q)
      (D := qcohMonoidal hm P) (isSymMonFunctor_pullback hm e) hx))

/-- **Base changes along left fibrations** of maps with perfect fibres have perfect fibres. -/
theorem hasPerfectFibres_of_isPullback {Y W W₀ Y₀ : Prestack k} {f : Y ⟶ W}
    (hf : HasPerfectFibres f) {s : W₀ ⟶ W} (hs : SSet.leftFibrations s.hom.left) {f₀ : Y₀ ⟶ W₀}
    {t : Y₀ ⟶ Y} (h : IsPullback f₀.hom.left t.hom.left s.hom.left f.hom.left) :
    HasPerfectFibres f₀ := fun A a hA => by
  have w : f₀ ≫ s = t ≫ f := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  obtain ⟨i, rfl, hi⟩ : ∃ i : Y₀ ⟶ fibreProduct s f,
      i ≫ fibreProduct.fst s f = f₀ ∧ IsPointwiseEquivalence i :=
    ⟨_, fibreProduct.lift_fst _ _ w, isPointwiseEquivalence_lift_left hs h w⟩
  obtain ⟨j, hj⟩ := FurtherTheory.exists_inverse (fibreProduct.mapRight a i rfl)
    (FurtherTheory.isEquivalence_of_pointwise (isPointwiseEquivalence_of_isPullback_left hi
      (fibreProduct.leftFibrations_snd _ _) (fibreProduct.isPullback_mapRight_snd _ _ i)))
  exact qcoh_perfect_of_isEquivalence hj (qcoh_perfect_of_isEquivalence
    (FurtherTheory.isEquivalence_pasteFst a s f) (hf A (a ≫ s) hA))

/-- **Inverse images are fully faithful** along products of a map whose fibres have constant
functions. -/
theorem nonempty_fullyFaithful_times {W' V : Prestack k} {g : W' ⟶ V} (hg : HasPerfectFibres g)
    (h : ∀ N, Function.Bijective fun x : N ⟶ Tori.unitSheaf V =>
      (sheafPullback g).map x ≫ eqToHom (sheafPullback_unitSheaf g)) (Z : Prestack k) :
    Nonempty (sheafPullback (prod.map (𝟙 Z) g)).FullyFaithful := by
  have := quasicategory_dgAlgebra k
  have hs : SSet.leftFibrations (prod.snd Z V).hom.left :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_hasPullback Z.proj V.proj) Z.property
  have sq := isPullback_prodMap_id Z g
  have w : prod.map (𝟙 Z) g ≫ prod.snd Z V = prod.snd Z W' ≫ g := prod.map_snd _ _
  have hc := couniversal_of_isPullback hg hs sq w rfl rfl (sheafPullback_square w.symm) _ h
  have : (toSheafColours (prod Z V)).IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours (prod Z W')).IsEquivalence := isEquivalence_underlyingToColours _
  let κ : toSheafColours (prod Z V) ⋙ LanglandsSpectral.colourPullback (prod.map (𝟙 Z) g) ≅
      sheafPullback (prod.map (𝟙 Z) g) ⋙ toSheafColours (prod Z W') :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (prod.map (𝟙 Z) g))
  obtain ⟨G, adj, hadj⟩ := exists_colourPullback_adjunction (prod.map (𝟙 Z) g)
    (hasPerfectFibres_of_isPullback hg hs sq)
  obtain ⟨t⟩ : Nonempty ((toSheafColours _).obj (Tori.unitSheaf (prod Z V)) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_structureSheaf _)
  obtain ⟨_, _⟩ := fullyFaithful_of_projectionMap adj hadj
    (eqToIso (congrArg (toSheafColours _).obj (sheafPullback_unitSheaf _)) ≪≫ t) _
    ((couniversal_iff_of_equivalences κ _).2 hc)
  exact ⟨.ofCompFaithful (G := toSheafColours (prod Z W')) 
    ((Functor.FullyFaithful.ofFullyFaithful (_ ⋙ _)).ofIso κ)⟩

end MainEquivalence
