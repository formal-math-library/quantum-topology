import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.DenseTriviality
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TwistedCrystals
import Canon.Lemmas.MainEquivalence.CurveClasses.AffineParts
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.Proofs.StructureEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Spinor.TwoCoordinates

/-!
# Invertible crystals that are trivial on an open part of a curve

An invertible crystal on a smooth projective curve is trivial if it is trivial on an open part that
is not empty.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_unitObject_of_cover`: crystals that are trivial on two
  open parts.
* `SatakeTheory.MainEquivalence.eq_one_of_inverseClass`: crystals on curves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass isStableCategory_qcoh
  schemeDeRham)

namespace CategoryTheory.Triangulated.GluedPair

variable {C C₀ C₁ C₀₁ : Type*} [Category* C] [Category* C₀] [Category* C₁] [Category* C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}

/-- **Objects that are isomorphic on both parts** are isomorphic if the automorphisms on the
intersection come from one part. -/
theorem nonempty_iso (P : GluedPair R₀ R₁ S₀ S₁) {X Y : C} (e₀ : R₀.obj X ≅ R₀.obj Y)
    (e₁ : R₁.obj X ≅ R₁.obj Y) (h : ∀ a : S₁.obj (R₁.obj Y) ⟶ S₁.obj (R₁.obj Y), IsIso a →
      ∃ b : R₁.obj Y ⟶ R₁.obj Y, IsIso b ∧ S₁.map b = a) : Nonempty (X ≅ Y) := by
  obtain ⟨b, hb, h⟩ := h (S₁.map e₁.inv ≫ (P.iso X).inv ≫ S₀.map e₀.hom ≫ (P.iso Y).hom)
    inferInstance
  obtain ⟨f, h₀, h₁⟩ := P.lift e₀.hom (e₁.hom ≫ b) (by
    rw [S₁.map_comp, h, ← S₁.map_comp_assoc, e₁.hom_inv_id, S₁.map_id, Category.id_comp,
      Iso.hom_inv_id_assoc])
  have := P.detect f (h₀ ▸ inferInstance) (h₁ ▸ inferInstance)
  exact ⟨asIso f⟩

end CategoryTheory.Triangulated.GluedPair

namespace SatakeTheory.MainEquivalence

section Scalars

open CategoryTheory MonoidalCategory InfinityCat SSet

variable {k : Type u} [Field k] {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  (M : ((truncation 2).obj (underlying (coCartesianSectionsProj (moduleFamilyProj k)
    (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory) {c : k}

/-- Multiplication by a scalar that is not zero is invertible. -/
theorem isIso_sectionScalar (hc : c ≠ 0) : IsIso (sectionScalar M c) :=
  ⟨sectionScalar M c⁻¹, by rw [sectionScalar_mul, mul_inv_cancel₀ hc, sectionScalar_one],
    by rw [sectionScalar_mul, inv_mul_cancel₀ hc, sectionScalar_one]⟩

variable {M} in
/-- Multiplications by scalars that are invertible are those by scalars that are not zero. -/
theorem exists_sectionScalar_eq_of_isIso (h : IsIso (sectionScalar M c)) :
    ∃ d : k, d ≠ 0 ∧ sectionScalar M d = sectionScalar M c := by
  obtain rfl | hc := eq_or_ne c 0
  · refine ⟨1, one_ne_zero, (sectionScalar_one M).trans ((cancel_epi (sectionScalar M 0)).1 ?_)⟩
    rw [sectionScalar_mul, zero_mul, Category.comp_id]
  · exact ⟨c, hc, rfl⟩

end Scalars

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- **A crystal is trivial** if it is on two open parts that cover, with connected intersection. -/
theorem nonempty_iso_unitObject_of_cover {W U₀ U₁ U₀₁ : Over (Spec (CommRingCat.of k))}
    {i : U₀ ⟶ W} {j : U₁ ⟶ W} {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} [IsOpenImmersion i.left]
    [IsOpenImmersion j.left] (sq : IsPullback a b i j)
    (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left)
    (hU : smoothSeparatedFiniteType k U₀₁) [ConnectedSpace U₀₁.left]
    {M : StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham W))}
    (e₀ : (hoPull (schemeDeRhamMap i)).obj M ≅ unitObject _)
    (e₁ : (hoPull (schemeDeRhamMap j)).obj M ≅ unitObject _) : Nonempty (M ≅ unitObject _) := by
  obtain ⟨P, -⟩ := exists_commutesWithShift sq hcov
  refine P.nonempty_iso (e₀ ≪≫ eqToIso (hoPull_obj_unitObject _).symm)
    (e₁ ≪≫ eqToIso (hoPull_obj_unitObject _).symm) fun a ha => ?_
  obtain ⟨c, hc⟩ := exists_eq_sectionScalar_of_iso ⟨U₀₁, hU⟩ (eqToIso
    ((congrArg (hoPull (schemeDeRhamMap b)).obj (hoPull_obj_unitObject _)).trans
      (hoPull_obj_unitObject _))) a
  obtain ⟨d, hd, h⟩ := exists_sectionScalar_eq_of_isIso (hc ▸ ha)
  exact ⟨sectionScalar _ d, isIso_sectionScalar _ hd,
    (map_underlyingPullback_sectionScalar _ _ d).trans (h.trans hc.symm)⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {l : SheafClasses (LanglandsStatement.schemeDeRham X)} (hl : IsUnit l) {R : CommAlgCat.{u} k}
  [Nontrivial R] {u : (algSpec (.of k)).obj (op R) ⟶ X} [IsOpenImmersion u.left]
  (h : inverseClass u l = 1)

include hl h

/-- Invertible crystals that are trivial on an affine open part are trivial on each other one. -/
theorem inverseClass_eq_one_of_isOpenImmersion
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {S : CommAlgCat.{u} k} [Nontrivial S] (v : (algSpec (.of k)).obj (op S) ⟶ X)
    [IsOpenImmersion v.left] : inverseClass v l = 1 := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have := algebra_smooth_of_isOpenImmersion v
  have := (isDomain_and_ringKrullDim_eq_one v).1
  have (T : CommAlgCat.{u} k) [Nontrivial T] : Nonempty ((algSpec (.of k)).obj (op T)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum T))
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter
    v.left.isOpenEmbedding.isOpen_range u.left.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _) (Set.range_nonempty _)
  obtain ⟨g, hg₀, hg⟩ : ∃ g : S, g ≠ 0 ∧
      ∀ p : PrimeSpectrum S, g ∉ p.asIdeal → v.left p ∈ Set.range u.left := by
    obtain ⟨_, ⟨g, rfl⟩, hxg, hg⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx
        (u.left.isOpenEmbedding.isOpen_range.preimage v.left.continuous)
    exact ⟨g, fun h => hxg (h ▸ zero_mem _), fun p hp => hg hp⟩
  let i : S ⟶ .of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (Localization.Away g))
  let w := (algSpec (.of k)).map i.op
  have hw : Set.range (w ≫ v).left ⊆ Set.range u.left := by
    rintro _ ⟨y, rfl⟩
    exact hg _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).le ⟨y, rfl⟩)
  let t : (algSpec (.of k)).obj (op (.of k (Localization.Away g))) ⟶ (algSpec (.of k)).obj (op R) :=
    Over.homMk (IsOpenImmersion.lift u.left (w ≫ v).left hw) (by
      rw [← Over.w u, IsOpenImmersion.lift_fac_assoc, Over.w])
  have ht : t ≫ u = w ≫ v := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine Joint.eq_one_of_pullbackClass_away hg₀ (hl.map _) (B := Localization.Away g) ?_
  change inverseClass w (inverseClass v l) = 1
  rw [← inverseClass_comp, ← ht, inverseClass_comp, h, map_one]

/-- **An invertible crystal on a curve is trivial** if it is trivial on an affine open part that is
not empty. -/
theorem eq_one_of_inverseClass : l = 1 := by
  let (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  obtain ⟨V₁, V₂, -, -, -, x, hV, h₁, h₂, h₁₂, -, -, -, hx⟩ := exists_two_isCoordinate X
  let B (U : X.left.Opens) : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.hom)
  let b (U : X.left.Opens) : B U ⟶ X := Over.homMk U.ι
  let m {U V : X.left.Opens} (h : U ≤ V) : B U ⟶ B V :=
    Over.homMk (X.left.homOfLE h) (by simp [B])
  have hb (U : X.left.Opens) : IsOpenImmersion (b U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have hx := hx ⟨IsLocalRing.closedPoint k, rfl⟩
  have key {U : X.left.Opens} (hU : IsAffineOpen U) (hy : x.left (IsLocalRing.closedPoint k) ∈ U) :
      inverseClass (b U) l = 1 := by
    obtain ⟨⟨S⟩, ⟨e⟩⟩ := essImage_algSpec.2 (show IsAffine (B U).left from hU)
    have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have : IsOpenImmersion (e.hom ≫ b U).left :=
      inferInstanceAs (IsOpenImmersion (e.hom.left ≫ U.ι))
    have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨e.inv.left ⟨_, hy⟩⟩
    have h' := inverseClass_comp e.inv (e.hom ≫ b U) l
    rwa [inverseClass_eq_one_of_isOpenImmersion hl h (e.hom ≫ b U), map_one,
      Iso.inv_hom_id_assoc] at h'
  obtain ⟨M, rfl⟩ := Prestack.exists_sheafClass_eq l
  have hM {U : X.left.Opens} (h : inverseClass (b U) (sheafClass M) = 1) :
      Nonempty ((hoPull (schemeDeRhamMap (b U))).obj (SSet.hoObj M) ≅ unitObject _) :=
    Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass _ _).symm.trans
      (h.trans (Prestack.sheafClass_structureSheaf _).symm))
  obtain ⟨e₁⟩ := hM (key h₁ hx.1)
  obtain ⟨e₂⟩ := hM (key h₂ hx.2)
  have : Nonempty (V₁ ⊓ V₂ : X.left.Opens) := ⟨⟨_, hx⟩⟩
  have : ConnectedSpace (B (V₁ ⊓ V₂)).left :=
    inferInstanceAs (ConnectedSpace (V₁ ⊓ V₂ : X.left.Opens).toScheme)
  have hU : smoothSeparatedFiniteType k (B (V₁ ⊓ V₂)) := by
    have : IsAffine (V₁ ⊓ V₂ : X.left.Opens).toScheme := h₁₂
    have := SmoothOfRelativeDimension.smooth 1 X.hom
    let f : (V₁ ⊓ V₂ : X.left.Opens).toScheme ⟶ Spec (CommRingCat.of k) := Scheme.Opens.ι _ ≫ X.hom
    exact ⟨inferInstanceAs (Smooth f), inferInstanceAs (IsSeparated f),
      inferInstanceAs (QuasiCompact f)⟩
  have hcov (x : X.left) : x ∈ Set.range V₁.ι ∨ x ∈ Set.range V₂.ι :=
    (hV.ge (show x ∈ (⊤ : X.left.Opens) from trivial)).imp (fun h => ⟨⟨x, h⟩, rfl⟩)
      fun h => ⟨⟨x, h⟩, rfl⟩
  obtain ⟨e⟩ := nonempty_iso_unitObject_of_cover (i := b V₁) (j := b V₂) (a := m inf_le_left)
    (b := m inf_le_right) (.of_map (Over.forget _) (Over.OverMorphism.ext (by simp [m, b]))
      (isPullback_opens_inf V₁ V₂)) hcov hU e₁ e₂
  exact (Prestack.sheafClass_eq_iff.2 ⟨e⟩).trans (Prestack.sheafClass_structureSheaf _)

end SatakeTheory.MainEquivalence

end
