/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.HaagerupInduced

/-!
# Two objects in the square of the generator

Let a Frobenius class with an induction `I` have a generator `G` with two simple summands, one
of them the unit, and let `G ⊗ G` map to `G` in five dimensions, as it does for a
Temperley–Lieb–Jones inclusion of index at least four. Then the image of the second summand under `I`
is the image of the unit and one further simple object. So two objects `T`, `T'` outside `G` to
which `G ⊗ G` maps have a common summand after induction: `G ⊗ T` maps to `T'`.

## Main statement

* `SmallIndexSubfactors.finrank_end_gen_eq_two`
* `SmallIndexSubfactors.finrank_gen_tensor_hom_ne_zero`
-/

open CategoryTheory Limits Module MonoidalCategory
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)
open CategoryTheory.HaagerupCount (IsInduction whiskerLeftBiprodIso)

universe v' u' v u

namespace SmallIndexSubfactors

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasBinaryBiproducts D]
  {K : ObjectProperty C} {G : C} {L : ObjectProperty D} {I : C ⥤ D} {F : D ⥤ D}

/-- **The endomorphisms of the generator.** If the unit occurs once in `G`, which has at most two
summands, and `G ⊗ G` maps to an object to which `G` does not, then `G` has two. -/
theorem finrank_end_gen_eq_two (hK : K.IsFrobeniusClass k G)
    (h1 : finrank k (𝟙_ C ⟶ G) = 1) (hG2 : finrank k (G ⟶ G) ≤ 2) {T : C} (hT : K T)
    (hGT : finrank k (G ⟶ T) = 0) (hGGT : finrank k (G ⊗ G ⟶ T) ≠ 0) :
    finrank k (G ⟶ G) = 2 := by
  have hu := hK.prop_unit
  obtain ⟨X, hX, ⟨eg⟩⟩ := hK.exists_iso_biprod hu hK.prop_gen hK.finrank_end_unit
    (by rw [h1]; exact one_ne_zero)
  have hGX := hK.prop_tensor hK.prop_gen hX
  have hsplit : finrank k (G ⊗ G ⟶ T) = finrank k (G ⟶ T) + finrank k (G ⊗ X ⟶ T) := by
    rw [finrank_hom_congr (k := k) (whiskerLeftIso G eg ≪≫ whiskerLeftBiprodIso G (𝟙_ C) X ≪≫
        biprod.mapIso (ρ_ G) (Iso.refl _)) (Iso.refl _),
      hK.finrank_biprod_hom hK.prop_gen hGX hT]
  have hXne : finrank k (X ⟶ X) ≠ 0 := fun h0 => by
    have hz := hK.isZero_of_finrank_end_eq_zero hX h0
    have : Subsingleton (X ⟶ G ⊗ T) := ⟨fun f g => hz.eq_of_src f g⟩
    have := (hK.finrank_tensorLeft hX hT).trans finrank_zero_of_subsingleton
    omega
  have e1 : finrank k (G ⟶ G) = finrank k (G ⟶ 𝟙_ C) + finrank k (G ⟶ X) := by
    rw [finrank_hom_congr (k := k) (Iso.refl _) eg, hK.finrank_hom_biprod hu hX hK.prop_gen]
  have e2 : finrank k (G ⟶ X) = finrank k (𝟙_ C ⟶ X) + finrank k (X ⟶ X) := by
    rw [finrank_hom_congr (k := k) eg (Iso.refl _), hK.finrank_biprod_hom hu hX hX]
  have := (hK.finrank_comm hK.prop_gen hu).trans h1
  omega

/-- **A common summand after induction.** If `G ⊗ G` maps to `G` in five dimensions and maps
non-trivially to two objects `T` and `T'` which receive nothing from `G`, then `G ⊗ T` maps
non-trivially to `T'`. -/
theorem finrank_gen_tensor_hom_ne_zero (hK : K.IsFrobeniusClass k G)
    (hI : IsInduction k K G L I F) (h1 : finrank k (𝟙_ C ⟶ G) = 1)
    (hG2 : finrank k (G ⟶ G) ≤ 2) (h5 : finrank k (G ⊗ G ⟶ G) = 5) {T T' : C} (hT : K T)
    (hT' : K T') (hGT : finrank k (G ⟶ T) = 0) (hGT' : finrank k (G ⟶ T') = 0)
    (hGGT : finrank k (G ⊗ G ⟶ T) ≠ 0) (hGGT' : finrank k (G ⊗ G ⟶ T') ≠ 0) :
    finrank k (G ⊗ T ⟶ T') ≠ 0 := by
  have hu := hK.prop_unit
  have hgen := hK.prop_gen
  obtain ⟨X, hX, ⟨eg⟩⟩ := hK.exists_iso_biprod hu hgen hK.finrank_end_unit
    (by rw [h1]; exact one_ne_zero)
  have hGX := hK.prop_tensor hgen hX
  -- morphisms out of `G ⊗ G` and out of `G ⊗ X`
  let eGG : G ⊗ G ≅ G ⊞ G ⊗ X := whiskerLeftIso G eg ≪≫ whiskerLeftBiprodIso G (𝟙_ C) X ≪≫
    biprod.mapIso (ρ_ G) (Iso.refl _)
  have hsplit : ∀ {V}, K V →
      finrank k (G ⊗ G ⟶ V) = finrank k (G ⟶ V) + finrank k (G ⊗ X ⟶ V) := fun hV => by
    rw [finrank_hom_congr (k := k) eGG (Iso.refl _), hK.finrank_biprod_hom hgen hGX hV]
  have hto : ∀ {A}, K A →
      finrank k (A ⟶ G) = finrank k (A ⟶ 𝟙_ C) + finrank k (A ⟶ X) := fun hA => by
    rw [finrank_hom_congr (k := k) (Iso.refl _) eg, hK.finrank_hom_biprod hu hX hA]
  have hG1 : finrank k (G ⟶ 𝟙_ C) = 1 := (hK.finrank_comm hgen hu).trans h1
  have hG := finrank_end_gen_eq_two hK h1 hG2 hT hGT hGGT
  have ind : ∀ {A B}, K A → K B → finrank k (I.obj A ⟶ I.obj B) = finrank k (G ⊗ A ⟶ B) :=
    fun hA hB => by rw [hI.finrank_ind hA hB, ← hK.finrank_tensorLeft hA hB]
  have hunit : ∀ {V}, K V → finrank k (I.obj (𝟙_ C) ⟶ I.obj V) = finrank k (G ⟶ V) :=
    fun hV => by
      rw [ind hu hV, finrank_hom_congr (k := k) (ρ_ G) (Iso.refl _)]
  have hGGu : finrank k (G ⊗ G ⟶ 𝟙_ C) = 2 := by
    rw [hK.finrank_tensorLeft hgen hu, finrank_hom_congr (k := k) (Iso.refl G) (ρ_ G), hG]
  have hGX1 : finrank k (G ⟶ X) = 1 := by
    have := hto hgen
    omega
  have hXX : finrank k (I.obj X ⟶ I.obj X) = 2 := by
    have := hto (hK.prop_tensor hgen hgen)
    have := hsplit hX
    rw [ind hX hX]
    omega
  -- the induced complement is the induced unit and one simple object `Z`
  let U := I.obj (𝟙_ C)
  have hU : L U := hI.prop_ind hu
  have hUU : finrank k (U ⟶ U) = 1 := (hunit hu).trans hG1
  have hUX : finrank k (U ⟶ I.obj X) = 1 := (hunit hX).trans hGX1
  obtain ⟨Z, hZ, ⟨eX⟩⟩ := hI.schur.exists_iso_biprod hU (hI.prop_ind hX) hUU
    (by rw [hUX]; exact one_ne_zero)
  have hout : ∀ {V}, K V →
      finrank k (G ⊗ X ⟶ V) = finrank k (G ⟶ V) + finrank k (Z ⟶ I.obj V) := fun hV => by
    rw [← ind hX hV, finrank_hom_congr (k := k) eX (Iso.refl _),
      hI.schur.finrank_biprod_hom hU hZ (hI.prop_ind hV), hunit hV]
  have hZZ : finrank k (Z ⟶ Z) = 1 := by
    rw [finrank_hom_congr (k := k) eX eX,
      hI.schur.finrank_biprod_hom hU hZ (hI.schur.prop_biprod hU hZ),
      hI.schur.finrank_hom_biprod hU hZ hU, hI.schur.finrank_hom_biprod hU hZ hZ, hUU,
      hI.schur.finrank_comm hZ hU] at hXX
    rw [finrank_hom_congr (k := k) (Iso.refl U) eX, hI.schur.finrank_hom_biprod hU hZ hU,
      hUU] at hUX
    omega
  -- `Z` maps to both induced objects, and is a summand of the first
  have hZT : finrank k (Z ⟶ I.obj T) ≠ 0 := by
    have := hsplit hT
    have := hout hT
    omega
  have hZT' : finrank k (Z ⟶ I.obj T') ≠ 0 := by
    have := hsplit hT'
    have := hout hT'
    omega
  obtain ⟨R, hR, ⟨eT⟩⟩ := hI.schur.exists_iso_biprod hZ (hI.prop_ind hT) hZZ hZT
  rw [← ind hT hT', finrank_hom_congr (k := k) eT (Iso.refl _),
    hI.schur.finrank_biprod_hom hZ hR (hI.prop_ind hT')]
  omega

end SmallIndexSubfactors
