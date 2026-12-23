import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddPairing
import Canon.Other.Proofs.Lemmas.Category.Rigidity.SimpleDuals

/-!
# The odd sector of a minimal modular extension

When the Müger centre of `B` is super vector spaces with fermion `f`, the image of `B` in a
minimal modular extension is the centralizer of the image of `f`, every other simple object braids
with it by `-1`, and any two of those differ by a summand of `B`.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]
  [IsFusionCategory ℂ B]

/-- Two double braidings by `-1` compose to a trivial one. -/
theorem Centralizes.tensor_of_neg {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] {X Y Z : C}
    (hY : (β_ X Y).hom ≫ (β_ Y X).hom = -𝟙 _) (hZ : (β_ X Z).hom ≫ (β_ Z X).hom = -𝟙 _) :
    Centralizes X (Y ⊗ Z) := by
  unfold Centralizes
  have h := monodromy_tensor_right X Y Z
  have hl : ∀ {U V : C}, Y ◁ (-𝟙 (U ⊗ V)) = -𝟙 (Y ⊗ U ⊗ V) := fun {U V} => by
    exact ((tensorLeft Y).map_neg).trans (by simp)
  have hr : (-𝟙 (X ⊗ Y)) ▷ Z = -𝟙 ((X ⊗ Y) ⊗ Z) := by
    exact ((tensorRight Z).map_neg).trans (by simp)
  rw [hZ, hl, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Iso.hom_inv_id,
    Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, ← comp_whiskerRight, hY, hr,
    neg_neg] at h
  rw [← cancel_epi (α_ X Y Z).hom, ← cancel_mono (α_ X Y Z).inv]
  simpa using h

namespace MinimalModularExtension

variable (M : MinimalModularExtension B)

/-- The image of `B` is the centralizer of the image of the transparent fermion. -/
theorem essImage_iff_centralizes {f : B} (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (Y : M.carrier) : M.incl.essImage Y ↔ Centralizes Y (M.incl.obj f) := by
  refine ⟨fun h => by_contra fun hY => M.not_essImage_of_not_centralizes hfc hY h, fun hY => ?_⟩
  rw [← M.centralizer_eq]
  rintro W ⟨Z, hZ, ⟨e⟩⟩
  refine Centralizes.of_iso_right e ?_
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  obtain ⟨n, g, hg, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Z
  refine Centralizes.of_iso_right (M.incl.mapIso i.symm) ?_
  refine Centralizes.of_isBilimit_right (b := M.incl.mapBicone b)
    (isBilimitOfPreserves M.incl hb) fun j => ?_
  rcases hall (g j) (hg j) ((muegerCentre B).prop_of_retract
    ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp [b.ι_π]⟩ hZ) with h | h
  · exact (Centralizes.unit_right Y).of_iso_right
      (Functor.Monoidal.εIso M.incl ≪≫ M.incl.mapIso h.some.symm)
  · exact hY.of_iso_right (M.incl.mapIso h.some.symm)

/-- A simple object outside the image of `B` braids with the image of the fermion by `-1`. -/
theorem monodromy_eq_neg_of_not_centralizes {f : B} (hf : IsFermion f)
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) {X : M.carrier} [Simple X]
    (hX : ¬ Centralizes X (M.incl.obj f)) :
    (β_ X (M.incl.obj f)).hom ≫ (β_ (M.incl.obj f) X).hom = -𝟙 _ := by
  let := M.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hf.simple
  have hfM := M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ f)
  have := hfM.simple
  have := hfM.isInvertibleObject.simple_tensor_right X
  have hd : qdim ℂ (X ⊗ M.incl.obj f) = qdim ℂ X := by
    rw [qdim_tensor, hfM.qdim_eq_one hpos, mul_one]
  rw [monodromy_eq_smul (k := ℂ) X (M.incl.obj f) (c := -1) (hd ▸ qdim_simple_ne_zero X)
    (by rw [hd, (hfM.hopfLinkScalar_eq_or X).resolve_left fun e =>
      hX (hfM.centralizes_of_hopfLinkScalar_eq hpos X e), neg_one_mul]), neg_one_smul]

/-- Two simple objects outside the image of `B` differ by an object of `B`. -/
theorem exists_hom_tensor_ne_zero {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M.ribbon; HasPositiveDimensions M.carrier) {X Y : M.carrier}
    [Simple X] [Simple Y] (hX : ¬ M.incl.essImage X) (hY : ¬ M.incl.essImage Y) :
    ∃ Z : B, Simple Z ∧ ∃ g : X ⟶ M.incl.obj Z ⊗ Y, g ≠ 0 := by
  let := M.ribbon
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  rw [M.essImage_iff_centralizes hfc hall] at hX hY
  have hY' : ¬ Centralizes (ᘁY : M.carrier) (M.incl.obj f) := fun h =>
    hY (Centralizes.exactPairing (X := M.incl.obj f) (ᘁY : M.carrier) Y h.symm).symm
  have := SimpleDuals.simple_leftDual Y
  have hswap : ∀ {W : M.carrier}, (β_ W (M.incl.obj f)).hom ≫ (β_ (M.incl.obj f) W).hom = -𝟙 _ →
      (β_ (M.incl.obj f) W).hom ≫ (β_ W (M.incl.obj f)).hom = -𝟙 _ := fun {W} h => by
    rw [← cancel_mono (β_ (M.incl.obj f) W).hom, Category.assoc, h]
    simp
  have hmem : M.incl.essImage (X ⊗ (ᘁY : M.carrier)) := by
    rw [M.essImage_iff_centralizes hfc hall]
    exact (Centralizes.tensor_of_neg
      (hswap (M.monodromy_eq_neg_of_not_centralizes hf hpos hX))
      (hswap (M.monodromy_eq_neg_of_not_centralizes hf hpos hY'))).symm
  obtain ⟨W, ⟨e⟩⟩ := hmem
  obtain ⟨n, g, p, i, hg, -, hsum⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject W).exists_total
  by_contra hno
  push Not at hno
  have h0 : ∀ q : X ⊗ (ᘁY : M.carrier) ⟶ M.incl.obj W, q = 0 := fun q => by
    refine (Category.comp_id q).symm.trans ?_
    rw [← M.incl.map_id, ← hsum, M.incl.map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hno (g j) (hg j) (tensorRightHomEquiv X (ᘁY : M.carrier) Y _ (q ≫ M.incl.map (p j)))
    rw [M.incl.map_comp, ← Category.assoc]
    have hz : q ≫ M.incl.map (p j) = 0 := by
      rw [← (tensorRightHomEquiv X (ᘁY : M.carrier) Y _).symm_apply_apply (q ≫ _), this]
      simp [tensorRightHomEquiv]
    rw [hz, zero_comp]
  have h1 : 𝟙 (X ⊗ (ᘁY : M.carrier)) = 0 := by rw [← e.inv_hom_id, h0 e.inv, zero_comp]
  have h3 : qdim ℂ (X ⊗ (ᘁY : M.carrier)) = 0 := by
    rw [qdim, ← catTrace_id, h1, ← zero_smul ℂ (𝟙 (X ⊗ (ᘁY : M.carrier))), catTrace_eq_smul_qdim]
    simp
  rw [qdim_tensor] at h3
  exact mul_ne_zero (qdim_simple_ne_zero X) (qdim_simple_ne_zero _) h3

end MinimalModularExtension

end Canon
