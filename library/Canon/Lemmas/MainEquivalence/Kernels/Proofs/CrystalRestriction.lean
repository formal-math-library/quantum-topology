import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedSteps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Restriction of crystals to a part that is reached smooth locally

Let the points of `T` with a property be cut out by equations, and let a map `F ⟶ T` reach the
points of `T` smooth locally.  By Kashiwara's theorem the crystals on the corresponding part of `F`
are the crystals on `T` that vanish off the points with the property.  So maps from these to any
crystal are maps over the part.  The same holds with parameters.

## Main definitions and results

* `SatakeTheory.MainEquivalence.bijective_colourPullback_of_cutOut`,
  `SatakeTheory.MainEquivalence.essSurj_colourPullback_of_cutOut`: Kashiwara's theorem in the monoidal
  category of crystals.
* `SatakeTheory.MainEquivalence.pulledPart`, `SatakeTheory.MainEquivalence.partMap`: the part of `F`.
* `SatakeTheory.MainEquivalence.bijective_essSurj_partMap`,
  `SatakeTheory.MainEquivalence.bijective_essSurj_timesMap_partMap`: restriction to it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsSpectral InfinityCat InfinityCat.Operators SatakeTheory.OneLabel
open DerivedGeometry.Prestack (quasicategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

section Kashiwara

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k} {S O : Set B.obj}
  (h : CutOut B S O) (G : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (hS : ∀ z, IsReduced (A.p.obj z) → G.obj z ∈ S)
  (hff : ∀ z z' : A.obj, IsReduced (A.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hcov : ∀ b ∈ S, IsReduced (B.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))

include h hS hff hcov

/-- **Kashiwara's theorem**: maps out of a sheaf that is zero off a cut-out set of points are maps
over these points. -/
theorem bijective_colourPullback_of_cutOut {M : sheafColours B.deRham} (hM : zeroColours O M)
    (X : sheafColours B.deRham) :
    Function.Bijective ((colourPullback (deRhamMap G)).map : (M ⟶ X) → _) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh A.deRham
  have := quasicategory_qcoh B.deRham
  have : (toSheafColours A.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours B.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  exact bijective_map_of_square (F := toSheafColours B.deRham) (F' := toSheafColours A.deRham)
    (T := crystalPullback _) (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (hL.bijective_map_of_mem_essentialImage hff ((himg N.as.as).2 (mem_zeroCrystals_iff.2 hN)) _)
    e.symm ((toSheafColours B.deRham).objObjPreimageIso X).symm

/-- Sheaves over a cut-out set of points extend. -/
theorem essSurj_colourPullback_of_cutOut : (colourPullback (deRhamMap G)).EssSurj := by
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh A.deRham
  have := quasicategory_qcoh B.deRham
  have : (toSheafColours A.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  refine ⟨fun N => ?_⟩
  obtain ⟨M, -, ⟨i⟩⟩ := (isEquivalenceOnto_of_isLeftAdjoint hL hff himg).exists_iso
    (b := (toSheafColours A.deRham).objPreimage N) trivial
  exact ⟨(toSheafColours B.deRham).obj M,
    ⟨(underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap G))).app M ≪≫
      (toSheafColours A.deRham).mapIso i ≪≫ (toSheafColours A.deRham).objObjPreimageIso N⟩⟩

end Kashiwara

section Composites

variable {k : Type u} [Field k] [CharZero k] {X Y Z : ClassicalPrestack k}

/-- Pullback of crystals along a composite is the composite of the pullbacks. -/
theorem nonempty_colourPullback_comp_iso (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    Nonempty (colourPullback (deRhamMap G) ⋙ colourPullback (deRhamMap F) ≅
      colourPullback (deRhamMap (F.comp G))) := by
  have : (toSheafColours Z.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  let E := (toSheafColours Z.deRham).asEquivalence
  let μ {V W : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) :
      toSheafColours W.deRham ⋙ colourPullback (deRhamMap F) ≅
        crystalPullback F ⋙ toSheafColours V.deRham :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)
  let j : toSheafColours Z.deRham ⋙ colourPullback (deRhamMap G) ⋙ colourPullback (deRhamMap F) ≅
      toSheafColours Z.deRham ⋙ colourPullback (deRhamMap (F.comp G)) :=
    Functor.isoWhiskerRight (μ G) (colourPullback (deRhamMap F)) ≪≫
      Functor.isoWhiskerLeft (crystalPullback G) (μ F) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (eqToIso (crystalPullback_comp F G).symm) (toSheafColours X.deRham) ≪≫
            (μ (F.comp G)).symm
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse j ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _⟩

/-- Pullback is an equivalence of monoidal homotopy categories if it is one of
infinity-categories. -/
theorem isEquivalence_colourPullback_of_dmodPullback {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (h : InfinityCat.IsEquivalence (dmodPullback F)) :
    (colourPullback (deRhamMap F)).IsEquivalence := by
  have : (toSheafColours X.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours Y.deRham).IsEquivalence := isEquivalence_underlyingToColours _
  have : (crystalPullback F).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map h
  have : (toSheafColours Y.deRham ⋙ colourPullback (deRhamMap F)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := crystalPullback F ⋙ toSheafColours X.deRham)
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm
  exact Functor.isEquivalence_of_comp_left (toSheafColours Y.deRham) _

/-- Crystals on one of two prestacks with the same crystals. -/
theorem bijective_essSurj_comp {L : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hL : InfinityCat.IsEquivalence (dmodPullback L)) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {M : sheafColours Z.deRham}
    (hG : ∀ N, Function.Bijective ((colourPullback (deRhamMap G)).map : (M ⟶ N) → _))
    (hG' : (colourPullback (deRhamMap G)).EssSurj) :
    (∀ N, Function.Bijective ((colourPullback (deRhamMap (L.comp G))).map : (M ⟶ N) → _)) ∧
      (colourPullback (deRhamMap (L.comp G))).EssSurj := by
  have := isEquivalence_colourPullback_of_dmodPullback hL
  obtain ⟨e⟩ := nonempty_colourPullback_comp_iso L G
  refine ⟨fun N => ?_, Functor.essSurj_of_iso e⟩
  have h : Function.Bijective ((colourPullback (deRhamMap L)).map :
      ((colourPullback (deRhamMap G)).obj M ⟶ (colourPullback (deRhamMap G)).obj N) → _) :=
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  have e' : ((colourPullback (deRhamMap (L.comp G))).map : (M ⟶ N) → _) =
      (e.app M).homCongr (e.app N) ∘ (colourPullback (deRhamMap L)).map ∘
        (colourPullback (deRhamMap G)).map :=
    funext fun f => (NatIso.naturality_1 e f).symm
  exact e' ▸ (Equiv.bijective _).comp (h.comp (hG N))

end Composites

section Parts

variable {k : Type u} [Field k] {T F : ClassicalPrestack k}
  (K : F.toBasedCategory ⥤ᵇ T.toBasedCategory) (P : ObjectProperty T.obj)
  (hP : ∀ {a b : T.obj}, (a ⟶ b) → P a → P b)

/-- The points whose images have a property. -/
abbrev pulledPart : ClassicalPrestack k :=
  restrictPoints F (fun z => P (K.obj z)) fun f => hP (K.map f)

/-- These points among all points. -/
abbrev pulledPartι : (pulledPart K P hP).toBasedCategory ⥤ᵇ F.toBasedCategory :=
  restrictPointsι F (fun z => P (K.obj z)) fun f => hP (K.map f)

/-- Their images. -/
abbrev partMap : (pulledPart K P hP).toBasedCategory ⥤ᵇ T.toBasedCategory :=
  (pulledPartι K P hP).comp K

/-- Their images among the points with the property. -/
abbrev toPart : (pulledPart K P hP).toBasedCategory ⥤ᵇ (restrictPoints T P hP).toBasedCategory :=
  restrictPointsLift (partMap K P hP) fun z => z.property

variable {K P}
  (hff : ∀ z z' : F.obj, IsReduced (F.p.obj z') → Nontrivial (F.p.obj z') →
    Function.Bijective (K.map : (z ⟶ z') → (K.obj z ⟶ K.obj z')))
  (hK : ∀ x : T.obj, IsReduced (T.p.obj x) → ∀ p : PrimeSpectrum (T.p.obj x),
    ∃ (y : T.obj) (m : x ⟶ y), (∃ z, Nonempty (K.obj z ⟶ y)) ∧
      (T.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (T.p.map m).hom.toRingHom))

include hff in
/-- The map to the points with the property is fully faithful where the given one is. -/
theorem bijective_toPart_map (z z' : (pulledPart K P hP).obj)
    (h : IsReduced ((pulledPart K P hP).p.obj z'))
    (h' : Nontrivial ((pulledPart K P hP).p.obj z')) :
    Function.Bijective ((toPart K P hP).map : (z ⟶ z') → _) := by
  have h₁ := hff z.obj z'.obj h h'
  refine ⟨fun f g e => ObjectProperty.hom_ext _ (h₁.1 (congrArg (·.hom) e)), fun f => ?_⟩
  obtain ⟨g, hg⟩ := h₁.2 f.hom
  exact ⟨ObjectProperty.homMk g, P.hom_ext hg⟩

include hK in
/-- The map to the points with the property reaches them smooth locally. -/
theorem exists_toPart_hom (x : (restrictPoints T P hP).obj)
    (hx : IsReduced ((restrictPoints T P hP).p.obj x))
    (p : PrimeSpectrum ((restrictPoints T P hP).p.obj x)) :
    ∃ (y : (restrictPoints T P hP).obj) (m : x ⟶ y), (∃ z, Nonempty ((toPart K P hP).obj z ⟶ y)) ∧
      ((restrictPoints T P hP).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((restrictPoints T P hP).p.map m).hom.toRingHom) := by
  obtain ⟨y, m, ⟨z, ⟨n⟩⟩, hm, hp⟩ := hK x.obj hx p
  obtain ⟨z', -, θ, -, -, _⟩ := exists_hom_comp_eq K z n
  exact ⟨⟨y, hP m x.property⟩, P.homMk m, ⟨⟨z', hP (m ≫ inv θ) x.property⟩, ⟨P.homMk θ⟩⟩, hm, hp⟩

variable [CharZero k] (hcut : CutOut T {b | P b} (avoiding T {b | P b}))

include hff hK hcut

/-- **Restriction to the part** is bijective on maps out of crystals that vanish off it, and
essentially surjective. -/
theorem bijective_essSurj_partMap {M : sheafColours T.deRham}
    (hM : zeroColours (avoiding T {b | P b}) M) :
    (∀ N, Function.Bijective ((colourPullback (deRhamMap (partMap K P hP))).map : (M ⟶ N) → _)) ∧
      (colourPullback (deRhamMap (partMap K P hP))).EssSurj := by
  have h₁ (z : (restrictPoints T P hP).obj) : (restrictPointsι T P hP).obj z ∈ {b | P b} :=
    z.property
  have h₂ (z z' : (restrictPoints T P hP).obj) :
      Function.Bijective ((restrictPointsι T P hP).map : (z ⟶ z') → _) :=
    ⟨fun _ _ e => P.hom_ext e, fun f => ⟨P.homMk f, rfl⟩⟩
  have h₃ (b : T.obj) (hb : b ∈ {b | P b}) :
      ∃ z, Nonempty ((restrictPointsι T P hP).obj z ⟶ b) := ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩
  have e : partMap K P hP = (toPart K P hP).comp (restrictPointsι T P hP) := rfl
  rw [e]
  exact bijective_essSurj_comp (isEquivalence_dmodPullback_of_reached _
      (bijective_toPart_map hP hff) (exists_toPart_hom hP hK)) _
    (bijective_colourPullback_of_cutOut hcut _ (fun z _ => h₁ z) (fun z z' _ => h₂ z z')
      (fun b hb _ => h₃ b hb) hM)
    (essSurj_colourPullback_of_cutOut hcut _ (fun z _ => h₁ z) (fun z z' _ => h₂ z z')
      (fun b hb _ => h₃ b hb))

/-- **Restriction to the part with parameters.** -/
theorem bijective_essSurj_timesMap_partMap {Z : ClassicalPrestack k}
    {M : sheafColours (T.prod Z).deRham} (hM : zeroColours (avoiding (T.prod Z) {b | P b.fst}) M) :
    (∀ N, Function.Bijective ((colourPullback (deRhamMap (timesMap (partMap K P hP) Z))).map :
      (M ⟶ N) → _)) ∧ (colourPullback (deRhamMap (timesMap (partMap K P hP) Z))).EssSurj := by
  let ι := timesMap (restrictPointsι T P hP) Z
  have h : CutOut (T.prod Z) {b | P b.fst} (avoiding (T.prod Z) {b | P b.fst}) :=
    cutOut_preimage_avoiding (prodFst T Z) hP hcut
  have h₁ (z : ((restrictPoints T P hP).prod Z).obj) : ι.obj z ∈ {b | P b.fst} := z.fst.property
  have h₂ (z z' : ((restrictPoints T P hP).prod Z).obj) := bijective_timesMap_map
    (restrictPointsι T P hP) Z z z' ⟨fun _ _ e => P.hom_ext e, fun f => ⟨P.homMk f, rfl⟩⟩
  have h₃ (b : (T.prod Z).obj) (hb : b ∈ {b : (T.prod Z).obj | P b.fst}) :
      ∃ z, Nonempty (ι.obj z ⟶ b) := by
    let z : ((restrictPoints T P hP).prod Z).obj := ⟨⟨b.fst, hb⟩, b.snd, b.iso, b.isHomLift⟩
    obtain ⟨m, -⟩ := exists_prod_hom_of_isHomLift (P := ι.obj z) (Q := b) (𝟙 (T.p.obj b.fst))
      (𝟙 b.fst) (𝟙 b.snd) (IsHomLift.id rfl) (IsHomLift.id b.base_eq)
    exact ⟨z, ⟨m⟩⟩
  have e : timesMap (partMap K P hP) Z = (timesMap (toPart K P hP) Z).comp ι := rfl
  rw [e]
  exact bijective_essSurj_comp (isEquivalence_dmodPullback_timesMap_of_reached _
      (bijective_toPart_map hP hff) (exists_toPart_hom hP hK) Z) _
    (bijective_colourPullback_of_cutOut h _ (fun z _ => h₁ z) (fun z z' _ => h₂ z z')
      (fun b hb _ => h₃ b hb) hM)
    (essSurj_colourPullback_of_cutOut h _ (fun z _ => h₁ z) (fun z z' _ => h₂ z z')
      (fun b hb _ => h₃ b hb))

end Parts

end SatakeTheory.MainEquivalence

end
