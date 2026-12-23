/-
The faces on the band ends fit together as the cells of a surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEnds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The cells of the band ends

A face on a band end has one cutting form, and as many corner forms as its kind lacks of two.  So
the faces in a face on a band end are those with more forms: a side has two corners, a polygon has
as many corners as sides, and every such face lies in a polygon.

## Main results

* `LowDimensionalTopology.Tower.ncard_endBelow_side`, `LowDimensionalTopology.Tower.ncard_endBelow_polygon`.
* `LowDimensionalTopology.Tower.exists_polygon_above`, `LowDimensionalTopology.Tower.eq_of_endFaces_subset`.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The faces on band ends of a kind in a given face. -/
def endBelow (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (k : Fin 3)
    (C : Finset (Fin N → ℝ)) : Set (Finset (Fin N → ℝ)) :=
  {D | D ∈ endFaces V x k ∧ D ⊆ C}

/-- Two edges at most cross a plane in a triangle. -/
private theorem card_crossing_le : ∀ (σ : Fin 4 → Fin 3) (b : Fin 4),
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter fun e =>
      σ e.1 = 0 ∧ σ e.2 = 2 ∧ e.1 ≠ b ∧ e.2 ≠ b).card ≤ 2 := by
  decide +kernel

variable {c : Σ t, Position x t} {q : PositionSide c.2}

/-- A corner on a cutting plane. -/
theorem exists_eq_inr_of_mem {j : CutCorner (positionCuts c.2)}
    (hq : Sum.inr q ∈ positionSides c j) : ∃ (a a' : Fin 4) (hp : _),
      j = Sum.inr ⟨(q, a, a'), hp⟩ ∧ a ≠ a' ∧ positionCuts c.2 q a < 0 ∧
        0 < positionCuts c.2 q a' := by
  rcases j with a | ⟨⟨i, a, a'⟩, hp⟩
  · simp [cutSides] at hq
  · obtain rfl : i = q := by
      simpa [cutSides, eq_comm] using hq
    exact ⟨a, a', hp, rfl, fun g => by
      have h₁ := hp.1
      have h₂ := hp.2.1
      simp only [g] at h₁ h₂
      linarith, hp.1, hp.2.1⟩

/-- A corner on a cutting plane has three forms, the plane alone among the cutting ones. -/
theorem card_positionSides_of_mem {j : CutCorner (positionCuts c.2)}
    (hq : Sum.inr q ∈ positionSides c j) :
    (positionSides c j).card = 3 ∧ ∀ i, Sum.inr i ∈ positionSides c j → i = q := by
  obtain ⟨a, a', hp, rfl, hne, -, -⟩ := exists_eq_inr_of_mem hq
  refine ⟨?_, fun i hi => by simpa [cutSides] using hi⟩
  simp only [cutSides]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- A corner on a cutting plane is known from its forms. -/
theorem eq_of_positionSides_eq {j j' : CutCorner (positionCuts c.2)}
    (hq : Sum.inr q ∈ positionSides c j) (he : positionSides c j = positionSides c j') :
    j = j' := by
  obtain ⟨a, a', hp, rfl, hne, ha, ha'⟩ := exists_eq_inr_of_mem hq
  obtain ⟨b, b', hp', rfl, hne', hb, hb'⟩ := exists_eq_inr_of_mem (he ▸ hq)
  have key : ∀ d, (d = a ∨ d = a') ↔ (d = b ∨ d = b') := fun d => by
    have := Finset.ext_iff.1 he (Sum.inl d)
    simp [cutSides] at this
    tauto
  obtain rfl : a = b := ((key a).1 (Or.inl rfl)).resolve_right fun g => by
    subst g; linarith
  obtain rfl : a' = b' := ((key a').1 (Or.inr rfl)).resolve_left fun g => by
    subst g; linarith
  rfl

/-- The corners of the tetrahedron whose forms are not among those given. -/
def openCorners (S : Finset (Fin 4 ⊕ PositionSide c.2)) : Finset (Fin 4) :=
  Finset.univ.filter fun b => Sum.inl b ∉ S

/-- A face on a cutting plane has one form more than the corner forms. -/
theorem card_add_card_openCorners {S : Finset (Fin 4 ⊕ PositionSide c.2)}
    (hq : Sum.inr q ∈ S) {j : CutCorner (positionCuts c.2)} (hj : S ⊆ positionSides c j) :
    S.card + (openCorners S).card = 5 := by
  classical
  have hS : S = insert (Sum.inr q)
      ((Finset.univ.filter fun b => Sum.inl b ∈ S).image Sum.inl) := by
    ext (b | i)
    · simp
    · simp only [Finset.mem_insert, Sum.inr.injEq, Finset.mem_image, reduceCtorEq, and_false,
        exists_false, or_false]
      exact ⟨fun hi => (card_positionSides_of_mem (hj hq)).2 i (hj hi), fun g => g ▸ hq⟩
  have hc := congrArg Finset.card hS
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective] at hc
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
    (p := fun b => Sum.inl b ∈ S)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [openCorners]
  omega

variable (h : IsLabelledNumbers V x)
include h

/-- The labels of a face are those of the corners of the tetrahedron off its forms. -/
theorem faceSupport_faceSet {S : Finset (Fin 4 ⊕ PositionSide c.2)}
    (hS : ∃ j, S ⊆ positionSides c j) :
    faceSupport (Retriangulate.faceSet positionSides positionPoint
      (fun a : Σ t, Position x t => placeMap V a.1) c S) = (openCorners S).image (V c.1) := by
  classical
  ext v
  simp only [faceSupport, openCorners, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Retriangulate.faceSet]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hv⟩
    by_contra g
    refine hv ?_
    by_cases hb : ∃ b, V c.1 b = v
    · obtain ⟨b, rfl⟩ := hb
      rw [placeMap_apply_label h.label_injective]
      have hmem : Sum.inl b ∈ S := by_contra fun g' => g ⟨b, g', rfl⟩
      exact (h.isCellFamily.model c).corner_zero j _ ((Finset.mem_filter.1 hj).2 hmem)
    · exact placeMap_apply_of_notMem _ _ (not_exists.1 hb)
  · rintro ⟨b, hb, rfl⟩
    by_contra g
    push Not at g
    refine hb ((h.isCellFamily.mem_iff_forall_corner hS).2 fun j hj => ?_)
    have := g _ ⟨j, hj, rfl⟩
    rwa [placeMap_apply_label h.label_injective] at this

/-- The kind of a face on a band end is known from the number of its forms. -/
theorem faceSet_mem_endFaces_iff {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hq : Sum.inr q ∈ S)
    (hS : ∃ j, S ⊆ positionSides c j) (k : Fin 3) :
    Retriangulate.faceSet positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1)
      c S ∈ endFaces V x k ↔ S.card + k = 3 := by
  obtain ⟨j, hj⟩ := hS
  have hcard := card_add_card_openCorners hq hj
  simp only [endFaces, Set.mem_ofPred_eq, faceSupport_faceSet h ⟨j, hj⟩,
    Finset.card_image_of_injective _ (h.label_injective _),
    centreOf_faceSet_mem_band_iff h ⟨j, hj⟩]
  exact ⟨fun g => by omega, fun g => ⟨⟨c, S, ⟨j, hj⟩, rfl⟩, ⟨q, hq⟩, by omega⟩⟩

omit h in
/-- A face on a band end, by its forms. -/
theorem exists_forms_of_mem_endFaces (h : IsLabelledNumbers V x) {k : Fin 3}
    {C : Finset (Fin N → ℝ)} (hC : C ∈ endFaces V x k) :
    ∃ (c : Σ t, Position x t) (S : Finset (Fin 4 ⊕ PositionSide c.2)) (q : PositionSide c.2),
      Sum.inr q ∈ S ∧ (∃ j, S ⊆ positionSides c j) ∧ S.card + k = 3 ∧
        Retriangulate.faceSet positionSides positionPoint
          (fun a : Σ t, Position x t => placeMap V a.1) c S = C := by
  obtain ⟨⟨c, S, hS, rfl⟩, hband, -⟩ := id hC
  obtain ⟨q, hq⟩ := (centreOf_faceSet_mem_band_iff h hS).1 hband
  exact ⟨c, S, q, hq, hS, (faceSet_mem_endFaces_iff h hq hS k).1 hC, rfl⟩

/-- The faces on band ends in such a face are those with more forms. -/
theorem mem_endBelow_iff {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hq : Sum.inr q ∈ S)
    (hS : ∃ j, S ⊆ positionSides c j) {k : Fin 3} {D : Finset (Fin N → ℝ)} :
    D ∈ endBelow V x k (Retriangulate.faceSet positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) c S) ↔
      ∃ S', S ⊆ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card + k = 3 ∧
        Retriangulate.faceSet positionSides positionPoint
          (fun a : Σ t, Position x t => placeMap V a.1) c S' = D := by
  classical
  constructor
  · rintro ⟨hD, hsub⟩
    obtain ⟨c', hc'⟩ := hD.1
    obtain ⟨S', hS', rfl⟩ := h.isCellFamily.isFaceOf_of_subset hc' fun w hw =>
      (h.isCellFamily.mem_of_mem_faceSet (hsub hw)).2
    have hSS := h.isCellFamily.subset_of_faceSet_subset hS' hS hsub
    exact ⟨S', hSS, hS', (faceSet_mem_endFaces_iff h (hSS hq) hS' k).1 hD, rfl⟩
  · rintro ⟨S', hSS, hS', hcard, rfl⟩
    refine ⟨(faceSet_mem_endFaces_iff h (hSS hq) hS' k).2 hcard,
      Finset.image_subset_image fun i hi => ?_⟩
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hSS.trans hi

/-- The forms of a given number above given ones. -/
theorem ncard_endBelow_eq {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hq : Sum.inr q ∈ S)
    (hS : ∃ j, S ⊆ positionSides c j) (k : Fin 3) :
    (endBelow V x k (Retriangulate.faceSet positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) c S)).ncard =
      {S' : Finset (Fin 4 ⊕ PositionSide c.2) |
        S ⊆ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card + k = 3}.ncard := by
  classical
  refine (Set.ncard_congr (fun S' _ => Retriangulate.faceSet positionSides positionPoint
    (fun a : Σ t, Position x t => placeMap V a.1) c S')
    (fun S' hS' => (mem_endBelow_iff h hq hS).2 ⟨S', hS'.1, hS'.2.1, hS'.2.2, rfl⟩)
    (fun S₁ S₂ h₁ h₂ he => h.isCellFamily.eq_of_faceSet_eq h₁.2.1 h₂.2.1 he)
    fun D hD => ?_).symm
  obtain ⟨S', h₁, h₂, h₃, h₄⟩ := (mem_endBelow_iff h hq hS).1 hD
  exact ⟨S', ⟨h₁, h₂, h₃⟩, h₄⟩

/-- A side has two corners. -/
theorem ncard_forms_side {S : Finset (Fin 4 ⊕ PositionSide c.2)} (hq : Sum.inr q ∈ S)
    (hS : ∃ j, S ⊆ positionSides c j) (hcard : S.card = 2) :
    {S' : Finset (Fin 4 ⊕ PositionSide c.2) |
      S ⊆ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card + (0 : Fin 3) = 3}.ncard = 2 := by
  classical
  obtain ⟨j, hj⟩ := hS
  have hcorners : {S' : Finset (Fin 4 ⊕ PositionSide c.2) |
      S ⊆ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card + (0 : Fin 3) = 3} =
      ↑((faceCorners (positionSides c) S).image (positionSides c)) := by
    ext S'
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, faceCorners,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, add_zero]
    constructor
    · rintro ⟨hSS, ⟨i, hi⟩, h3⟩
      have hi3 := (card_positionSides_of_mem (hi (hSS hq))).1
      exact ⟨i, hSS.trans hi, (Finset.eq_of_subset_of_card_le hi (by omega)).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, ⟨i, subset_rfl⟩, (card_positionSides_of_mem (hi hq)).1⟩
  have hmem : ∀ i ∈ faceCorners (positionSides c) S, Sum.inr q ∈ positionSides c i :=
    fun i hi => (Finset.mem_filter.1 hi).2 hq
  rw [hcorners, Set.ncard_coe_finset,
    Finset.card_image_of_injOn fun i hi i' _ he => eq_of_positionSides_eq (hmem i hi) he]
  refine le_antisymm ?_ ?_
  · -- the corner form of the side
    obtain ⟨b, hb⟩ : ∃ b, Sum.inl b ∈ S := by
      by_contra g
      have hsub : S ⊆ {Sum.inr q} := fun i hi => by
        rcases i with b | i
        · exact absurd ⟨b, hi⟩ g
        · rw [Finset.mem_singleton, (card_positionSides_of_mem (hj hq)).2 i (hj hi)]
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    let σ : Fin 4 → Fin 3 := fun a =>
      if positionCuts c.2 q a < 0 then 0 else if 0 < positionCuts c.2 q a then 2 else 1
    let ends : CutCorner (positionCuts c.2) → Fin 4 × Fin 4 :=
      Sum.elim (fun a => (a.1, a.1)) fun p => p.1.2
    refine le_trans (Finset.card_le_card_of_injOn ends (fun i hi => ?_) fun i hi i' hi' he => ?_)
      (card_crossing_le σ b)
    · obtain ⟨a, a', hp, rfl, -, ha, ha'⟩ := exists_eq_inr_of_mem (hmem i hi)
      have hbm := (Finset.mem_filter.1 hi).2 hb
      simp [cutSides] at hbm
      simp [ends, σ, ha, ha', not_lt.2 ha'.le, Ne.symm hbm.1, Ne.symm hbm.2]
    · obtain ⟨a, a', hp, rfl, -⟩ := exists_eq_inr_of_mem (hmem i hi)
      obtain ⟨b₁, b₂, hp', rfl, -⟩ := exists_eq_inr_of_mem (hmem i' hi')
      simp only [ends, Sum.elim_inr, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  · obtain ⟨i, hi, hiS⟩ : ∃ i ∈ positionSides c j, i ∉ S := by
      by_contra g
      push Not at g
      have := Finset.card_le_card g
      have := (card_positionSides_of_mem (hj hq)).1
      omega
    obtain ⟨j', hj', hij'⟩ := (h.isCellFamily.model c).pattern j S hj i hiS
    exact Finset.one_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, j',
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩, fun g => hij' (g ▸ hi)⟩

omit h in
/-- **A side has two corners.** -/
theorem ncard_endBelow_side (h : IsLabelledNumbers V x) {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x 1) : (endBelow V x 0 C).ncard = 2 := by
  obtain ⟨c, S, q, hq, hS, hcard, rfl⟩ := exists_forms_of_mem_endFaces h hC
  rw [ncard_endBelow_eq h hq hS]
  exact ncard_forms_side h hq hS (by simpa using hcard)

omit h in
/-- **A polygon has as many corners as sides.** -/
theorem ncard_endBelow_polygon (h : IsLabelledNumbers V x) {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x 2) : (endBelow V x 0 C).ncard = (endBelow V x 1 C).ncard := by
  classical
  obtain ⟨c, S, q, hq, hS, hcard, rfl⟩ := exists_forms_of_mem_endFaces h hC
  obtain rfl : S = {Sum.inr q} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hq) (by
      simp at hcard ⊢; omega)).symm
  rw [ncard_endBelow_eq h hq hS, ncard_endBelow_eq h hq hS]
  simp only [Finset.singleton_subset_iff, Fin.val_zero, add_zero, Fin.val_one]
  set 𝒱 := Finset.univ.filter fun S' : Finset (Fin 4 ⊕ PositionSide c.2) =>
    Sum.inr q ∈ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card = 3 with h𝒱
  set ℰ := Finset.univ.filter fun S' : Finset (Fin 4 ⊕ PositionSide c.2) =>
    Sum.inr q ∈ S' ∧ (∃ j, S' ⊆ positionSides c j) ∧ S'.card + 1 = 3 with hℰ
  have hV : ∀ S' ∈ 𝒱, (ℰ.bipartiteAbove (fun v e => e ⊆ v) S').card = 2 := by
    intro S' hS'
    obtain ⟨hq', ⟨j, hj⟩, h3⟩ := (Finset.mem_filter.1 hS').2
    have : ℰ.bipartiteAbove (fun v e => e ⊆ v) S' =
        (S'.erase (Sum.inr q)).image fun i => {Sum.inr q, i} := by
      ext e
      simp only [Finset.bipartiteAbove, hℰ, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hqe, -, he⟩, hsub⟩
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1
          (show (e.erase (Sum.inr q)).card = 1 by rw [Finset.card_erase_of_mem hqe]; omega)
        have hie : i ∈ e.erase (Sum.inr q) := hi ▸ Finset.mem_singleton_self i
        exact ⟨i, ⟨(Finset.mem_erase.1 hie).1, hsub (Finset.mem_erase.1 hie).2⟩,
          by rw [← hi, Finset.insert_erase hqe]⟩
      · rintro ⟨i, ⟨hne, hi⟩, rfl⟩
        have hsub : ({Sum.inr q, i} : Finset (Fin 4 ⊕ PositionSide c.2)) ⊆ S' := by
          simp [Finset.insert_subset_iff, hq', hi]
        exact ⟨⟨by simp, ⟨j, hsub.trans hj⟩, by rw [Finset.card_pair hne.symm]⟩, hsub⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_erase_of_mem hq', h3]
    intro i hi i' _ he
    have : i ∈ ({Sum.inr q, i'} : Finset (Fin 4 ⊕ PositionSide c.2)) :=
      (show ({Sum.inr q, i} : Finset (Fin 4 ⊕ PositionSide c.2)) = {Sum.inr q, i'} from he) ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self i)
    exact Finset.mem_singleton.1
      ((Finset.mem_insert.1 this).resolve_left (Finset.mem_erase.1 hi).1)
  have hE : ∀ e ∈ ℰ, (𝒱.bipartiteBelow (fun v e => e ⊆ v) e).card = 2 := by
    intro e he
    obtain ⟨hqe, hj, he2⟩ := (Finset.mem_filter.1 he).2
    refine Eq.trans ?_ (ncard_forms_side h hqe hj (by omega))
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S'
    simp only [Finset.bipartiteBelow, h𝒱, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq, Fin.val_zero, add_zero]
    exact ⟨fun g => ⟨g.2, g.1.2.1, g.1.2.2⟩, fun g => ⟨⟨g.1 hqe, g.2.1, g.2.2⟩, g.1⟩⟩
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := 𝒱) (t := ℰ) (fun v e => e ⊆ v)
  rw [Finset.sum_const_nat hV, Finset.sum_const_nat hE] at key
  rw [← Set.ncard_coe_finset 𝒱, ← Set.ncard_coe_finset ℰ] at key
  simp only [h𝒱, hℰ, Finset.coe_filter, Finset.mem_univ, true_and] at key
  omega

omit h in
/-- **Every face on a band end lies in a polygon.** -/
theorem exists_polygon_above (h : IsLabelledNumbers V x) {k : Fin 3} {C : Finset (Fin N → ℝ)}
    (hC : C ∈ endFaces V x k) : ∃ D ∈ endFaces V x 2, C ⊆ D := by
  classical
  obtain ⟨c, S, q, hq, hS, hcard, rfl⟩ := exists_forms_of_mem_endFaces h hC
  have hS₀ : ∃ j, ({Sum.inr q} : Finset (Fin 4 ⊕ PositionSide c.2)) ⊆ positionSides c j :=
    hS.imp fun j hj => (Finset.singleton_subset_iff.2 hq).trans hj
  refine ⟨_, (faceSet_mem_endFaces_iff h (Finset.mem_singleton_self _) hS₀ 2).2 (by simp),
    ((mem_endBelow_iff h (Finset.mem_singleton_self _) hS₀).2
      ⟨S, Finset.singleton_subset_iff.2 hq, hS, hcard, rfl⟩).2⟩

omit h in
/-- A face in a face of the same kind is that face; kinds grow with inclusion. -/
theorem eq_of_endFaces_subset (h : IsLabelledNumbers V x) {k k' : Fin 3}
    {C D : Finset (Fin N → ℝ)} (hC : C ∈ endFaces V x k) (hD : D ∈ endFaces V x k')
    (hsub : C ⊆ D) : k ≤ k' ∧ (k = k' → C = D) := by
  classical
  obtain ⟨c, S, q, hq, hS, hcard, rfl⟩ := exists_forms_of_mem_endFaces h hD
  obtain ⟨S', hSS, -, hcard', rfl⟩ := (mem_endBelow_iff h hq hS).1 ⟨hC, hsub⟩
  have := Finset.card_le_card hSS
  refine ⟨Fin.le_def.2 (by omega), ?_⟩
  rintro rfl
  rw [Finset.eq_of_subset_of_card_le hSS (by omega)]

end LowDimensionalTopology.Tower
