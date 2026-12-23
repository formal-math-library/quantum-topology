import Canon.Lemmas.LanglandsTheory.PuncturedDiscSeries
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopScalars
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdlePoints
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms

/-!
# Endomorphisms of the half-twisted sheaf of the unit

The half-twisted crystal of the unit is the structure sheaf at a trivial chain, where its
endomorphisms are determined.  So it is not zero and has only the scalars as endomorphisms.

## Main results

* `SatakeTheory.IsUnitCrystal.exists_eq_sectionScalar`,
  `SatakeTheory.IsUnitCrystal.not_isZero_rootedCrystals`: half-twisted crystals.
* `SatakeTheory.IsUnitCrystal.exists_eq_loopSheaf_map`,
  `SatakeTheory.IsUnitCrystal.not_isZero_loopSheaf`: half-twisted sheaves over one label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry SSet LanglandsStatement LanglandsTheory
  LanglandsTheory.Hecke HopfAlgebra ClassicalLanglands LanglandsSpectral InfinityCat
open SatakeTheory.LocalHecke (localFibre agreeing colourIdentity)
open SatakeTheory.OneLabel
open LanglandsStatement.FactorisationOperation (colour)

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

/-- The spectrum of the ground field is smooth. -/
theorem smoothSeparatedFiniteType_point (k : Type u) [Field k] :
    smoothSeparatedFiniteType k (specOver (CommAlgCat.of k k)) :=
  let φ : CommRingCat.of k ⟶ CommRingCat.of k := CommRingCat.ofHom (algebraMap k k)
  ⟨HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2
    (inferInstance : Algebra.Smooth k k)), inferInstanceAs (IsSeparated (Spec.map φ)),
      inferInstanceAs (QuasiCompact (Spec.map φ))⟩

instance (k : Type u) [Field k] : ConnectedSpace (specOver (CommAlgCat.of k k)).left :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum k))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) (σ : MatrixRealisation k H) {i j : I}

omit [CharZero k] in
include hρ in
/-- There is a rational tuple of one label. -/
theorem nonempty_colourTuples_of_hasOneLabel :
    Nonempty ((colourTuples X (colour ρ)).obj (CommAlgCat.of k k)) := by
  obtain ⟨x⟩ := nonempty_rationalPoint X
  have := hρ.subsingleton
  exact ⟨fun _ => x, fun i j h => (h (Subsingleton.elim i j ▸ (colour ρ).cluster.refl i)).elim⟩

variable [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)]

namespace IsUnitCrystal

variable {N₁ : Crystals (loopPrestack k H I)} (h₁ : IsUnitCrystal σ i j N₁)

include h₁

/-- The half-twisted crystal of the unit is the structure sheaf at trivial chains. -/
theorem nonempty_specToFunctor_iso {A : CommAlgCat.{u} k} (x : (colourTuples X (colour ρ)).obj A) :
    Nonempty ((crystalPullback ((specToFunctor x).comp (trivialFibre hL hH ρ))).obj
      ((rootedCrystals hH 𝒜 F hρ hL c).obj N₁) ≅ hoObj (Prestack.structureSheaf _)) :=
  h₁.nonempty_pullback_iso hH 𝒜 F hρ hL c (fun _ _ _ => cutsExtend_trivialChain _ _ _ _)
    ((trivialIdleRoots hH hL ρ).comp (specToFunctor x).toFunctor)

/-- **The half-twisted crystal of the unit** is not zero. -/
theorem not_isZero_rootedCrystals :
    ¬ Limits.IsZero ((rootedCrystals hH 𝒜 F hρ hL c).obj N₁) := fun h => by
  obtain ⟨z⟩ := nonempty_colourTuples_of_hasOneLabel (k := k) (X := X) hρ
  obtain ⟨e⟩ := h₁.nonempty_specToFunctor_iso hH 𝒜 F hρ hL c σ z
  exact not_isZero_of_iso_structureSheaf ⟨_, smoothSeparatedFiniteType_point k⟩ e
    ((Tori.isZero_iff_forall_homologyVanishes _).2 fun y n =>
      (homologyVanishes_crystalPullback_iff _ _ y n).2
        ((Tori.isZero_iff_forall_homologyVanishes _).1 h _ n))

/-- **Endomorphisms of the half-twisted crystal of the unit** are scalars. -/
theorem exists_eq_sectionScalar (hc : agreeing hL {(c i, c j)} ⊆ agreeing hL Set.univ)
    (f : (rootedCrystals hH 𝒜 F hρ hL c).obj N₁ ⟶ (rootedCrystals hH 𝒜 F hρ hL c).obj N₁) :
    ∃ r : k, f = sectionScalar _ r := by
  let P := (rootedCrystals hH 𝒜 F hρ hL c).obj N₁
  have hb := h₁.bijective_map_idleFibreι hH 𝒜 F hρ hL c σ hc P
  obtain ⟨z⟩ := nonempty_colourTuples_of_hasOneLabel (k := k) (X := X) hρ
  obtain ⟨e⟩ := h₁.nonempty_pullback_iso hH 𝒜 F hρ hL c
    (fun _ _ _ => cutsExtend_trivialChain _ _ _ _) (trivialIdleRoots hH hL ρ)
  obtain ⟨e₀⟩ := h₁.nonempty_specToFunctor_iso hH 𝒜 F hρ hL c σ z
  let Q : Crystals (idleFibre hL ρ) := (crystalPullback (idleFibreι hL)).obj P
  let T := (specToFunctor z).comp (trivialIdle hL ρ hH)
  have hT {Z : ClassicalPrestack k} (T : Z.toBasedCategory ⥤ᵇ (idleFibre hL ρ).toBasedCategory) :
      crystalPullback (idleFibreι hL) ⋙ crystalPullback T =
        crystalPullback (T.comp (idleFibreι hL)) := (crystalPullback_comp _ _).symm
  let e' : (hoPullback (trivialIdle hL ρ hH)).obj Q ≅ hoObj (Prestack.structureSheaf _) :=
    eqToIso (Functor.congr_obj (hT _) P) ≪≫ e
  let e₁ : (crystalPullback T).obj Q ≅ hoObj (Prestack.structureSheaf _) :=
    eqToIso (Functor.congr_obj (hT T) P) ≪≫ e₀
  obtain ⟨r, hr⟩ := exists_eq_sectionScalar_of_iso ⟨_, smoothSeparatedFiniteType_point k⟩ e₁
    ((crystalPullback T).map ((crystalPullback (idleFibreι hL)).map f))
  refine ⟨r, hb.1 (eq_of_trivialIdle z e' e' ?_)⟩
  exact hr.trans ((congrArg (crystalPullback T).map
    (crystalPullback_map_crystalScalar (idleFibreι hL) r P)).trans
      (crystalPullback_map_crystalScalar T r _)).symm

end IsUnitCrystal

section Colour

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)

include hH in
/-- Crystals on the chains with roots over one colour are sheaves over it. -/
theorem isEquivalence_map_ofColourCrystal :
    (StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat _ _ Y)
      (ofColourCrystal hL hY)).IsEquivalence := by
  let G := StableHomotopy.map (isStableCategory_fibreQCat _ _ Y) (Prestack.isStableCategory_qcoh _)
    (LocalHecke.colourCrystal hL hH Y r)
  have : G.IsEquivalence := StableHomotopy.isEquivalence_map
    (LocalHecke.isEquivalence_colourCrystal hL hH hY)
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh _)
    (hD := Prestack.isStableCategory_qcoh _) (areNaturallyEquivalent_ofColourCrystal hH hL hY)
  let T := StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat _ _ Y)
    (ofColourCrystal hL hY)
  let e' : T ⋙ G ≅ 𝟭 _ := eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ e ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))
  have := Functor.isEquivalence_of_iso e'.symm
  exact Functor.isEquivalence_of_comp_right T G

variable (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]
  {N₁ : Crystals (loopPrestack k H (Fin 2))} (h₁ : IsUnitCrystal σ 0 1 N₁)

include h₁

/-- **The half-twisted sheaf of the unit** is not zero. -/
theorem IsUnitCrystal.not_isZero_loopSheaf :
    ¬ Limits.IsZero ((loopSheaf hH 𝒜 F hL hY hr).obj N₁) := fun h => by
  have hs := subsingleton_heckeInputs_colourIdentity (Y := Y) (a := r)
  have := nonempty_rootSet_colourIdentity hr
  have := LocalHecke.subsingleton_rootSet hs
  have := isEquivalence_map_ofColourCrystal hH hL hY
  let T := StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat _ _ Y)
    (ofColourCrystal hL hY)
  exact h₁.not_isZero_rootedCrystals (i := 0) (j := 1) hH 𝒜 F (hasOneLabel_colourIdentity hr) hL
    (endNodes hr) σ ((T.inv.map_isZero h).of_iso (T.asEquivalence.unitIso.app _))

/-- **Endomorphisms of the half-twisted sheaf of the unit** are scalars. -/
theorem IsUnitCrystal.exists_eq_loopSheaf_map
    (f : (loopSheaf hH 𝒜 F hL hY hr).obj N₁ ⟶ (loopSheaf hH 𝒜 F hL hY hr).obj N₁) :
    ∃ a : k, f = (loopSheaf hH 𝒜 F hL hY hr).map (sectionScalar N₁ a) := by
  have hs := subsingleton_heckeInputs_colourIdentity (Y := Y) (a := r)
  have := nonempty_rootSet_colourIdentity hr
  have := LocalHecke.subsingleton_rootSet hs
  have := isEquivalence_map_ofColourCrystal hH hL hY
  let T := StableHomotopy.map (Prestack.isStableCategory_qcoh _) (isStableCategory_fibreQCat _ _ Y)
    (ofColourCrystal hL hY)
  obtain ⟨g, rfl⟩ := T.map_surjective f
  obtain ⟨a, ha⟩ := h₁.exists_eq_sectionScalar (i := 0) (j := 1) hH 𝒜 F
    (hasOneLabel_colourIdentity hr) hL (endNodes hr) σ (agreeing_endNodes_subset hs hr) g
  exact ⟨a, congrArg T.map (ha.trans (rootedCrystals_map_sectionScalar hH 𝒜 F
    (hasOneLabel_colourIdentity hr) hL (endNodes hr) N₁ a).symm)⟩

end Colour

end SatakeTheory

end
