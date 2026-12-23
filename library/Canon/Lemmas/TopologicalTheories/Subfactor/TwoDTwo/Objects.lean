/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fields
import Canon.Lemmas.TopologicalTheories.Subfactor.TwoDTwo.Fusion
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose

/-!
# The two golden objects of the 2D2 pair

In the category of connections of the larger 2D2 graph, the morphisms between connections are
bounded by their rows at the base, and the flat fields give the morphisms that attain the bounds.
So in a Frobenius class that receives this category fully, faithfully and monoidally, with
`α ᾱ` going to the generator, the images of `τ` and `σ` satisfy the fusion rules of 2D2, and
the six objects made from them are orthonormal.

## Main statements

* `FarTopology.Subfactor.TwoDTwo.exists_iso_biprod_of_finrank_end_le_two`
* `FarTopology.Subfactor.TwoDTwo.nonempty_golden_rules`
* `FarTopology.Subfactor.TwoDTwo.exists_rules`
-/

open CategoryTheory Limits MonoidalCategory Module Subfactor SmallIndexSubfactors

namespace FarTopology.Subfactor.TwoDTwo

universe v u

section Schur

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasBinaryBiproducts C]

/-- A member with at most two-dimensional endomorphisms into which two different simple members
map is their direct sum. -/
theorem exists_iso_biprod_of_finrank_end_le_two {K : ObjectProperty C} (hK : K.IsSchurClass k)
    {A B Z : C} (hA : K A) (hB : K B) (hZ : K Z) (hA1 : finrank k (A ⟶ A) = 1)
    (hB1 : finrank k (B ⟶ B) = 1) (hBA : finrank k (B ⟶ A) = 0)
    (hAZ : finrank k (A ⟶ Z) ≠ 0) (hBZ : finrank k (B ⟶ Z) ≠ 0)
    (hZ2 : finrank k (Z ⟶ Z) ≤ 2) : Nonempty (Z ≅ A ⊞ B) := by
  obtain ⟨Z', hZ', ⟨e⟩⟩ := hK.exists_iso_biprod hA hZ hA1 hAZ
  have h1 : finrank k (B ⟶ Z') ≠ 0 := by
    rwa [ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl B) e,
      hK.finrank_hom_biprod hA hZ' hB, hBA, zero_add] at hBZ
  obtain ⟨Z'', hZ'', ⟨e'⟩⟩ := hK.exists_iso_biprod hB hZ' hB1 h1
  have h2 : finrank k (Z' ⟶ Z') =
      finrank k (B ⟶ B) + finrank k (B ⟶ Z'') + (finrank k (Z'' ⟶ B) + finrank k (Z'' ⟶ Z'')) := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr e' e',
      hK.finrank_biprod_hom hB hZ'' (hK.prop_biprod hB hZ''), hK.finrank_hom_biprod hB hZ'' hB,
      hK.finrank_hom_biprod hB hZ'' hZ'']
  have h3 : finrank k (Z ⟶ Z) =
      finrank k (A ⟶ A) + finrank k (A ⟶ Z') + (finrank k (Z' ⟶ A) + finrank k (Z' ⟶ Z')) := by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr e e,
      hK.finrank_biprod_hom hA hZ' (hK.prop_biprod hA hZ'), hK.finrank_hom_biprod hA hZ' hA,
      hK.finrank_hom_biprod hA hZ' hZ']
  have h4 : IsZero Z'' := hK.isZero_of_finrank_end_eq_zero hZ'' (by omega)
  exact ⟨e.trans (biprod.mapIso (Iso.refl A) (e'.trans (isoBiprodZero h4).symm))⟩

end Schur

/-- The connection `τ` as an object of the category of connections. -/
noncomputable abbrev tauObj : ConnCat bigGraph :=
  tauData.toConnection

/-- The connection `σ` as an object of the category of connections. -/
noncomputable abbrev sigmaObj : ConnCat bigGraph :=
  sigmaData.toConnection

/-- The connection `α ᾱ` as an object of the category of connections. -/
noncomputable abbrev algebraObj : ConnCat bigGraph :=
  conn.comp conn.dual

/-- The number of vertical edges of a connection from the base of the larger graph to a vertex. -/
noncomputable abbrev baseRow (γ : ConnCat bigGraph) (x : Fin 10) : ℕ :=
  Connection.count (K := bigGraph) (L := bigGraph) γ (0 : Fin 10) x

/-- The six objects in the category of connections have unit rows at the base. -/
theorem count_family : ∀ (i : Fin 6) (x : Fin 10),
    baseRow (family tauObj sigmaObj i) x = if (i : ℕ) = x then 1 else 0 :=
  fun i x => match i with
  | 0 => by revert x; decide +kernel
  | 1 => by revert x; decide +kernel
  | 2 => by revert x; decide +kernel
  | 3 => by revert x; decide +kernel
  | 4 => by revert x; decide +kernel
  | 5 => by revert x; decide +kernel

/-- The morphisms between two connections are bounded by their rows at the base. -/
theorem finrank_hom_le_rows (γ δ : ConnCat bigGraph) :
    finrank ℂ (γ ⟶ δ) ≤
      ∑ x : Fin 10, baseRow δ x * baseRow γ x :=
  Connection.finrank_hom_le_sum_count isConnected_bigGraph γ δ (0 : Fin 10)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C] {K' : ObjectProperty C} {G : C}

section Image

variable (Φ : ConnCat bigGraph ⥤ C) [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

omit [MonoidalCategory C] [HasBinaryBiproducts C] in
/-- The functor keeps the dimensions of the spaces of morphisms. -/
theorem finrank_map_hom (γ δ : ConnCat bigGraph) :
    finrank ℂ (Φ.obj γ ⟶ Φ.obj δ) = finrank ℂ (γ ⟶ δ) :=
  (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ Φ (X := γ) (Y := δ))
    ⟨Φ.map_injective, Φ.map_surjective⟩).finrank_eq.symm

omit [MonoidalCategory C] [HasBinaryBiproducts C] in
/-- A non-zero flat field gives a non-zero morphism of the images. -/
theorem finrank_map_hom_ne_zero {γ δ : ConnCat bigGraph}
    (h : ∃ c, c ∈ Connection.Flat (K := bigGraph) (L := bigGraph) γ δ ∧ c ≠ 0) :
    finrank ℂ (Φ.obj γ ⟶ Φ.obj δ) ≠ 0 := by
  obtain ⟨_, hc, h0⟩ := h
  rw [finrank_map_hom]
  exact (finrank_hom_pos_of_mem_flat isConnected_bigGraph hc h0).ne'

omit [MonoidalCategory C] [HasBinaryBiproducts C] in
/-- The images of the six connections are orthonormal. -/
theorem finrank_map_family_hom (i j : Fin 6) :
    finrank ℂ (Φ.obj (family tauObj sigmaObj i) ⟶ Φ.obj (family tauObj sigmaObj j)) =
      if i = j then 1 else 0 := by
  let d : Fin 6 → ConnCat bigGraph := family tauObj sigmaObj
  have hr : ∀ i x, baseRow (d i) x = if (i : ℕ) = x then 1 else 0 := count_family
  have h := finrank_hom_le_rows (d i) (d j)
  simp only [hr] at h
  rw [finrank_map_hom]
  split_ifs with hij
  · subst hij
    have h1 : finrank ℂ (d i ⟶ d i) ≠ 0 := (finrank_end_pos isConnected_bigGraph (d i)
      (a := (0 : Fin 10)) (b := Fin.castLE (show 6 ≤ 10 by norm_num) i)
      (ne_of_eq_of_ne (count_family i (Fin.castLE (by norm_num) i)) (by simp))).ne'
    have h2 : ∀ i : Fin 6, ∑ x : Fin 10, ((if (i : ℕ) = x then 1 else 0) *
        if (i : ℕ) = x then 1 else 0) = 1 := by decide
    rw [h2] at h
    exact le_antisymm h (Nat.pos_of_ne_zero h1)
  · have h2 : ∀ i j : Fin 6, i ≠ j → ∑ x : Fin 10, ((if (j : ℕ) = x then 1 else 0) *
        if (i : ℕ) = x then 1 else 0) = 0 := by decide
    rw [h2 i j hij] at h
    exact Nat.le_zero.1 h

omit [MonoidalCategory C] in
/-- A connection with row norm at most two into which two of the six map goes to their sum. -/
theorem nonempty_map_iso_biprod (hs : K'.IsSchurClass ℂ) (hΦ : ∀ γ, K' (Φ.obj γ))
    (Z : ConnCat bigGraph) {i j : Fin 6} (hij : i ≠ j)
    (h : (∑ x : Fin 10, baseRow Z x * baseRow Z x) ≤ 2)
    (hi : finrank ℂ (Φ.obj (family tauObj sigmaObj i) ⟶ Φ.obj Z) ≠ 0)
    (hj : finrank ℂ (Φ.obj (family tauObj sigmaObj j) ⟶ Φ.obj Z) ≠ 0) :
    Nonempty (Φ.obj Z ≅
      Φ.obj (family tauObj sigmaObj i) ⊞ Φ.obj (family tauObj sigmaObj j)) :=
  exists_iso_biprod_of_finrank_end_le_two hs (hΦ _) (hΦ _) (hΦ _)
    (by rw [finrank_map_family_hom, if_pos rfl]) (by rw [finrank_map_family_hom, if_pos rfl])
    (by rw [finrank_map_family_hom, if_neg hij.symm]) hi hj
    (by rw [finrank_map_hom]; exact (finrank_hom_le_rows Z Z).trans h)

variable [Φ.Monoidal]

omit [Preadditive C] [Linear ℂ C] [HasBinaryBiproducts C] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
  [Φ.Faithful] in
/-- The images of the six connections are the six objects made from those of `τ` and `σ`. -/
theorem nonempty_family_iso_map (i : Fin 6) :
    Nonempty (family (Φ.obj tauObj) (Φ.obj sigmaObj) i ≅ Φ.obj (family tauObj sigmaObj i)) :=
  match i with
  | 0 => ⟨Functor.Monoidal.εIso Φ⟩
  | 1 => ⟨whiskerRightIso (Functor.Monoidal.μIso Φ tauObj sigmaObj) _ ≪≫
      Functor.Monoidal.μIso Φ (tauObj ⊗ sigmaObj) tauObj⟩
  | 2 => ⟨Iso.refl _⟩
  | 3 => ⟨Functor.Monoidal.μIso Φ tauObj sigmaObj⟩
  | 4 => ⟨Functor.Monoidal.μIso Φ sigmaObj tauObj⟩
  | 5 => ⟨Iso.refl _⟩

/-- **The two golden objects.** Their squares and the relation between them. -/
theorem nonempty_golden_rules (hs : K'.IsSchurClass ℂ) (hΦ : ∀ γ, K' (Φ.obj γ)) :
    Nonempty (Φ.obj tauObj ⊗ Φ.obj tauObj ≅ 𝟙_ C ⊞ Φ.obj tauObj) ∧
    Nonempty (Φ.obj sigmaObj ⊗ Φ.obj sigmaObj ≅ 𝟙_ C ⊞ Φ.obj sigmaObj) ∧
    Nonempty ((Φ.obj tauObj ⊗ Φ.obj sigmaObj) ⊗ Φ.obj tauObj ≅
      (Φ.obj sigmaObj ⊗ Φ.obj tauObj) ⊗ Φ.obj sigmaObj) := by
  obtain ⟨tt⟩ := nonempty_map_iso_biprod Φ hs hΦ (tauObj ⊗ tauObj) (i := 0) (j := 2) (by decide)
    (by decide +kernel) (finrank_map_hom_ne_zero Φ unit_tau_mem_flat)
    (finrank_map_hom_ne_zero Φ tau_tau_mem_flat)
  obtain ⟨ss⟩ := nonempty_map_iso_biprod Φ hs hΦ (sigmaObj ⊗ sigmaObj) (i := 0) (j := 5)
    (by decide) (by decide +kernel) (finrank_map_hom_ne_zero Φ unit_sigma_mem_flat)
    (finrank_map_hom_ne_zero Φ sigma_sigma_mem_flat)
  obtain ⟨c, hc, h0⟩ := braid_mem_flat
  obtain ⟨b⟩ := nonempty_iso_of_mem_flat isConnected_bigGraph (0 : Fin 10) (by decide +kernel)
    (by decide +kernel) hc h0
  obtain ⟨w₁⟩ := nonempty_family_iso_map Φ 1
  let μ := fun γ δ => Functor.Monoidal.μIso Φ γ δ
  let ε := Functor.Monoidal.εIso Φ
  exact ⟨⟨μ _ _ ≪≫ tt ≪≫ biprod.mapIso ε.symm (Iso.refl _)⟩,
    ⟨μ _ _ ≪≫ ss ≪≫ biprod.mapIso ε.symm (Iso.refl _)⟩,
    ⟨w₁ ≪≫ Φ.mapIso b ≪≫ (μ (sigmaObj ⊗ tauObj) sigmaObj).symm ≪≫
      whiskerRightIso (μ sigmaObj tauObj).symm (Φ.obj sigmaObj)⟩⟩

end Image

/-- **The fusion rules of 2D2 in the image of the category of connections.** -/
theorem exists_rules (Φ : ConnCat bigGraph ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full]
    [Φ.Faithful] (hK' : K'.IsFrobeniusClass ℂ G) (hΦ : ∀ γ, K' (Φ.obj γ))
    (e : Φ.obj algebraObj ≅ G) (hgen : finrank ℂ (𝟙_ (ConnCat bigGraph) ⟶ algebraObj) ≠ 0) :
    ∃ T S : C, K' T ∧ K' S ∧ Rules G T S ∧
      ∀ i j, finrank ℂ (family T S i ⟶ family T S j) = if i = j then 1 else 0 := by
  have hs := hK'.toIsSchurClass
  obtain ⟨hT, hS, hb⟩ := nonempty_golden_rules Φ hs hΦ
  obtain ⟨gg⟩ := nonempty_map_iso_biprod Φ hs hΦ algebraObj (i := 0) (j := 1) (by decide)
    (by decide +kernel) (by rw [finrank_map_hom]; exact hgen)
    (finrank_map_hom_ne_zero Φ gen_mem_flat)
  obtain ⟨w₁⟩ := nonempty_family_iso_map Φ 1
  refine ⟨Φ.obj tauObj, Φ.obj sigmaObj, hΦ _, hΦ _, ⟨hT, hS, hb,
    ⟨e.symm ≪≫ gg ≪≫ biprod.mapIso (Functor.Monoidal.εIso Φ).symm w₁.symm⟩⟩, fun i j => ?_⟩
  obtain ⟨a⟩ := nonempty_family_iso_map Φ i
  obtain ⟨b⟩ := nonempty_family_iso_map Φ j
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr a b, finrank_map_family_hom]

end FarTopology.Subfactor.TwoDTwo
