/-
The cells of a complex of tetrahedra cut along flat discs.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CellFamily
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.FlatCells
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers

/-!
# The cells of a cut complex

Let tetrahedra be placed in the space of weights on their labels, with numbers of flat discs that
agree on common edges.  Then the cells of all positions meet in faces, their corners are the labels
and the ends of the bands on edges, and their union is what the open bands leave.

## Main results

* `NormalSurfaces.Retriangulate.IsLabelledNumbers.isCellFamily`, `iUnion_cell`.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface Function

namespace NormalSurfaces.Retriangulate

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- The forms of the cell of a position. -/
noncomputable abbrev positionForm (p : Σ t : τ, Position x t) :
    Fin 4 ⊕ PositionSide p.2 → (Fin 4 → ℝ) → ℝ :=
  cutForm (positionCuts p.2)

/-- The corners of the cell of a position. -/
noncomputable instance (p : Σ t : τ, Position x t) : Fintype (CutCorner (positionCuts p.2)) :=
  Fintype.ofFinite _

/-- The forms that vanish at the corners of the cell of a position. -/
noncomputable abbrev positionSides (p : Σ t : τ, Position x t) :
    CutCorner (positionCuts p.2) → Finset (Fin 4 ⊕ PositionSide p.2) :=
  cutSides (positionCuts p.2)

/-- The places of the corners of the cell of a position. -/
noncomputable abbrev positionPoint (p : Σ t : τ, Position x t) :
    CutCorner (positionCuts p.2) → Fin 4 → ℝ :=
  cutPoint (positionCuts p.2)

/-- The corners of the cut complex: labels, and points of the edges at the ends of bands. -/
def cutMarks (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Set (Fin N → ℝ) :=
  {z | (∃ v, z = Pi.single v 1) ∨ ((∃ v w, ∀ i, i ≠ v → i ≠ w → z i = 0) ∧
    ∃ (t : τ) (y : stdSimplex ℝ (Fin 4)), y ∈ flatBand x t {r | |r| ≤ 1 / 4} ∧
      placeMap V t y = z)}

namespace IsLabelledNumbers

variable (h : IsLabelledNumbers V x)
include h

/-- The points of a cell miss the open bands of all tetrahedra at them. -/
theorem notMem_flatBand_of_mem_cell {t u : τ} {p : Position x t} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (positionCuts p)) (he : placeMap V t y = placeMap V u y') :
    y' ∉ flatBand x u {r | |r| < 1 / 4} := by
  obtain ⟨h1, h2, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  rw [h.mem_flatBand_iff h1 h2 he]
  exact notMem_flatBand_of_mem_cutBody hy

omit h in
/-- Different corners of a position are different points. -/
private theorem positionPoint_injective (p : Σ t : τ, Position x t) :
    Injective (positionPoint p) := by
  intro j j' e
  have hsides : cutSides (positionCuts p.2) j = cutSides (positionCuts p.2) j' := Finset.ext
    fun i => by
      have e' : cutPoint (positionCuts p.2) j = cutPoint (positionCuts p.2) j' := e
      constructor <;> intro hi <;> by_contra hn
      · exact ((cutForm_cutPoint j' i).2 hn).ne' (e' ▸ (cutForm_cutPoint j i).1 hi)
      · exact ((cutForm_cutPoint j i).2 hn).ne' (e'.symm ▸ (cutForm_cutPoint j' i).1 hi)
  rcases j with ⟨a, ha⟩ | ⟨⟨i, a, b⟩, ha, hb, hi⟩ <;>
    rcases j' with ⟨a', ha'⟩ | ⟨⟨i', a', b'⟩, ha', hb', hi'⟩
  · have := congrFun e a
    by_cases h' : a = a'
    · subst h'; rfl
    · simp [positionPoint, cutPoint, h'] at this
  · simpa [cutSides] using congrArg (fun s => Sum.inr i' ∈ s) hsides
  · simpa [cutSides] using congrArg (fun s => Sum.inr i ∈ s) hsides
  · have hi0 : i = i' := by simpa [cutSides] using congrArg (fun s => Sum.inr i ∈ s) hsides
    subst hi0
    have hab : a ≠ b := by rintro rfl; linarith
    have hab' : a' ≠ b' := by rintro rfl; linarith
    have key : ∀ c, (c ≠ a ∧ c ≠ b) ↔ (c ≠ a' ∧ c ≠ b') := fun c => by
      simpa [cutSides, and_comm] using congrArg (fun s => Sum.inl c ∈ s) hsides
    have h1 : a = a' := by
      by_contra hne
      have hab2 : a = b' := by by_contra hn; exact ((key a).2 ⟨hne, hn⟩).1 rfl
      subst hab2; linarith
    have h2 : b = b' := by
      by_contra hne
      have hba2 : b = a' := by by_contra hn; exact ((key b).2 ⟨hn, hne⟩).2 rfl
      subst hba2; linarith
    subst h1 h2
    rfl

/-- At a mark of the cut complex no direction keeps the vanishing forms of a cell. -/
private theorem eq_zero_of_mark {p : Σ t : τ, Position x t} {y : Fin 4 → ℝ}
    (hy : y ∈ sumOne) (hbody : y ∈ cutBody (positionCuts p.2))
    (hK : placeMap V p.1 y ∈ cutMarks V x) {d : Fin 4 → ℝ} (hd : ∑ b, d b = 0)
    (hz : ∀ i, cutForm (positionCuts p.2) i y = 0 → cutForm (positionCuts p.2) i d = 0) :
    d = 0 := by
  have hsupp : ∀ b, d b ≠ 0 → y b ≠ 0 := fun b hb h0 => hb (hz (.inl b) h0)
  have hlab : ∀ b, y b ≠ 0 → placeMap V p.1 y (V p.1 b) ≠ 0 := fun b hb => by
    rwa [placeMap_apply_label h.label_injective]
  rcases hK with ⟨v, hv⟩ | ⟨⟨v, w, hvw⟩, t, z, hband, hz'⟩
  · have hone : ∀ b, d b ≠ 0 → V p.1 b = v := fun b hb => by
      by_contra hne
      exact hlab b (hsupp b hb) (by
        rw [show placeMap V p.1 y = Pi.single v 1 from hv]; simp [hne])
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    rw [Finset.sum_eq_single b (fun c _ hc => by_contra fun hdc => hc
      (h.label_injective p.1 ((hone c hdc).trans (hone b hb).symm))) (by simp)] at hd
    exact hb hd
  · obtain ⟨-, -, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
    obtain ⟨q, hq⟩ := exists_side_of_mem_flatBand
      (y := ⟨y, mem_stdSimplex_of_mem_cutBody hbody⟩)
      hbody ((h.mem_flatBand_iff h3 h4 (t := t) (u := p.1) (y := z) hz').2 hband)
    have hlq : cutForm (positionCuts p.2) (.inr q) d = 0 := hz _ hq
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    have htwo : ∀ c, y c ≠ 0 → V p.1 c = v ∨ V p.1 c = w := fun c hc => by
      by_contra hcon
      push Not at hcon
      exact hlab c hc (hvw _ hcon.1 hcon.2)
    obtain ⟨c, hcb, hdc⟩ : ∃ c, c ≠ b ∧ d c ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_single b (fun c _ hc => hcon c hc) (by simp)] at hd
      exact hb hd
    have hother : ∀ e, e ≠ b → e ≠ c → y e = 0 := fun e heb hec => by
      by_contra hye
      have hinj := h.label_injective p.1
      rcases htwo b (hsupp b hb) with h1 | h1 <;> rcases htwo c (hsupp c hdc) with h2 | h2 <;>
        rcases htwo e hye with h3 | h3 <;>
        first
        | exact hcb (hinj (h2.trans h1.symm))
        | exact heb (hinj (h3.trans h1.symm))
        | exact hec (hinj (h3.trans h2.symm))
    have hdother : ∀ e, e ≠ b → e ≠ c → d e = 0 := fun e heb hec =>
      by_contra fun hde => hsupp e hde (hother e heb hec)
    have hs : ∀ f : Fin 4 → ℝ, (∀ e, e ≠ b → e ≠ c → f e = 0) → ∀ g : Fin 4 → ℝ,
        ∑ e, f e * g e = f b * g b + f c * g c := fun f hf g => by
      rw [← Finset.sum_pair (f := fun e => f e * g e) hcb.symm]
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [hf e he.1 he.2]
    have e1 := hs d hdother (positionCuts p.2 q)
    have e2 := hs y hother (positionCuts p.2 q)
    have e3 := hs d hdother 1
    have e4 := hs y hother 1
    simp only [Pi.one_apply, mul_one, hd, show ∑ e, y e = 1 from hy] at e3 e4
    change ∑ e, d e * positionCuts p.2 q e = 0 at hlq
    change ∑ e, y e * positionCuts p.2 q e = 0 at hq
    rw [e1] at hlq
    rw [e2] at hq
    have h5 : positionCuts p.2 q b = positionCuts p.2 q c := by
      have : d b * (positionCuts p.2 q b - positionCuts p.2 q c) = 0 := by
        rw [show d c = -d b by linarith] at hlq; linarith
      linarith [(mul_eq_zero.1 this).resolve_left hb]
    rw [h5, ← add_mul, ← e4, one_mul] at hq
    exact (h.numbers.isSeparatedCuts_positionCuts p.2).ne_zero q c hq

/-- A point of a cell on the vanishing forms is a point of a meeting cell. -/
private theorem mem_cell_of_meet {p q : Σ t : τ, Position x t} {y₀ y₁ y : Fin 4 → ℝ}
    (hy₀ : y₀ ∈ sumOne) (hy₀' : ∀ i, 0 ≤ positionForm p i y₀) (hy₁ : y₁ ∈ sumOne)
    (hy₁' : ∀ i, 0 ≤ positionForm q i y₁) (he₀ : placeMap V q.1 y₁ = placeMap V p.1 y₀)
    (hy : y ∈ sumOne) (hy' : ∀ i, 0 ≤ positionForm p i y)
    (hzero : ∀ b, (∀ c, V q.1 c ≠ V p.1 b) → y b = 0) :
    placeMap V p.1 y ∈ cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1) q := by
  have hbody : y ∈ cutBody (positionCuts p.2) := ⟨hy, hy'⟩
  set y' : Fin 4 → ℝ := fun c => placeMap V p.1 y (V q.1 c)
  have hpl : placeMap V q.1 y' = placeMap V p.1 y := funext fun v => by
    by_cases hex : ∃ c, V q.1 c = v
    · obtain ⟨c, rfl⟩ := hex
      rw [placeMap_apply_label h.label_injective]
    · push Not at hex
      rw [placeMap_apply_of_notMem _ _ hex]
      by_cases hex' : ∃ b, V p.1 b = v
      · obtain ⟨b, rfl⟩ := hex'
        rw [placeMap_apply_label h.label_injective]
        exact (hzero b hex).symm
      · push Not at hex'
        rw [placeMap_apply_of_notMem _ _ hex']
  have hy'mem : y' ∈ stdSimplex ℝ (Fin 4) := by
    have hpos : ∀ c, 0 ≤ y' c := fun c => by
      by_cases hex : ∃ b, V p.1 b = V q.1 c
      · obtain ⟨b, hb⟩ := hex
        simp only [y', ← hb, placeMap_apply_label h.label_injective]
        exact hy' (.inl b)
      · push Not at hex
        simp only [y', placeMap_apply_of_notMem _ _ hex, le_refl]
    refine ⟨hpos, ?_⟩
    have hall : ∀ (t : τ) (w : Fin 4 → ℝ), ∑ v, placeMap V t w v = ∑ b, w b := fun t w => by
      simp [placeMap, Finset.sum_comm (γ := Fin N), Pi.single_apply]
    rw [← hall q.1 y', hpl, hall]
    exact hy
  refine ⟨y', ⟨hy'mem.2, fun i => ?_⟩, hpl⟩
  refine (mem_cutBody_of_segment (y := ⟨y₁, mem_stdSimplex_of_mem_cutBody ⟨hy₁, hy₁'⟩⟩)
    (z := ⟨y', hy'mem⟩) ⟨hy₁, hy₁'⟩ fun w r hr hw => ?_).2 i
  have hmid : (1 - r) • y₀ + r • y ∈ cutBody (positionCuts p.2) := by
    refine ⟨sumOne_line_mem _ hy₀ _ hy r, fun i => ?_⟩
    rw [isAffineForm_cutForm]
    exact add_nonneg (mul_nonneg (by linarith [hr.2]) (hy₀' i)) (mul_nonneg hr.1 (hy' i))
  refine h.notMem_flatBand_of_mem_cell (y := ⟨_, mem_stdSimplex_of_mem_cutBody hmid⟩) hmid ?_
  show placeMap V p.1 ((1 - r) • y₀ + r • y) = placeMap V q.1 (w : Fin 4 → ℝ)
  rw [hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← he₀]
  exact congrArg (_ + r • ·) hpl.symm

/-- **The cells meet in faces.** -/
theorem isCellFamily :
    IsCellFamily positionSides positionForm (fun _ => sumOne) positionPoint
      (fun p : Σ t : τ, Position x t => placeMap V p.1) (cutMarks V x) where
  model p := (h.numbers.isSeparatedCuts_positionCuts p.2).isCornerModel
  corner_injective p := positionPoint_injective p
  map_injective p := placeMap_injective h.label_injective p.1
  corners p := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨?_, _, ⟨(cutPoint_mem_cutBody j).1, (cutPoint_mem_cutBody j).2⟩, rfl⟩
      rcases j with ⟨a, ha⟩ | ⟨⟨i, a, b⟩, ha, hb, hi⟩
      · refine Or.inl ⟨V p.1 a, funext fun v => ?_⟩
        simp [placeMap, positionPoint, cutPoint, Pi.single_apply, ite_apply]
      · have hab : a ≠ b := by rintro rfl; linarith
        refine Or.inr ⟨⟨V p.1 a, V p.1 b, fun v hva hvb => ?_⟩, p.1,
          ⟨_, mem_stdSimplex_of_mem_cutBody (cutPoint_mem_cutBody (.inr ⟨(i, a, b), ha, hb, hi⟩))⟩,
          mem_flatBand_of_side (q := i) ((cutForm_cutPoint
            (.inr ⟨(i, a, b), ha, hb, hi⟩) (.inr i)).1 (by simp [cutSides])), rfl⟩
        by_cases hex : ∃ c, V p.1 c = v
        · obtain ⟨c, rfl⟩ := hex
          rw [comp_apply, placeMap_apply_label h.label_injective]
          exact (edgeZero_apply hab).2.2 c (fun e => hva (e ▸ rfl)) fun e => hvb (e ▸ rfl)
        · push Not at hex
          exact placeMap_apply_of_notMem _ _ hex
    · rintro ⟨hK, y, ⟨hy, hy0⟩, rfl⟩
      have hbody : y ∈ cutBody (positionCuts p.2) := ⟨hy, hy0⟩
      suffices hrig : ∀ d : Fin 4 → ℝ, ∑ b, d b = 0 →
          (∀ i, cutForm (positionCuts p.2) i y = 0 → cutForm (positionCuts p.2) i d = 0) →
            d = 0 by
        obtain ⟨j, hj⟩ := (h.numbers.isSeparatedCuts_positionCuts p.2).exists_eq_cutPoint hbody hrig
        exact ⟨j, congrArg _ hj⟩
      exact fun d hd hz => h.eq_zero_of_mark hy hbody hK hd hz
  meet p q hne := by
    classical
    obtain ⟨z₀, ⟨y₀, ⟨hy₀, hy₀'⟩, rfl⟩, y₁, ⟨hy₁, hy₁'⟩, he₀⟩ := hne
    refine ⟨(Finset.univ.filter fun b => ∀ c, V q.1 c ≠ V p.1 b).image .inl,
      Subset.antisymm ?_ ?_⟩
    · rintro z ⟨⟨y, hy, rfl⟩, y', -, he⟩
      refine ⟨y, ⟨hy, fun i hi => ?_⟩, rfl⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨b, hb, rfl⟩ := hi
      show y b = 0
      rw [← placeMap_apply_label h.label_injective p.1 y b, ← he]
      exact placeMap_apply_of_notMem _ _ hb
    · rintro _ ⟨y, ⟨⟨hy, hy'⟩, hzero⟩, rfl⟩
      refine ⟨⟨y, ⟨hy, hy'⟩, rfl⟩, h.mem_cell_of_meet hy₀ hy₀' hy₁ hy₁' he₀ hy hy' fun b hb => ?_⟩
      exact hzero (.inl b) (by simp [hb])

omit h in
/-- The cells fill what the open bands leave. -/
theorem iUnion_cell :
    ⋃ p : Σ t : τ, Position x t, cell positionForm (fun _ => sumOne)
      (fun p => placeMap V p.1) p = cutComplement V x := by
  ext z
  simp only [mem_iUnion, cell, cutComplement, mem_image, mem_compl_iff]
  constructor
  · rintro ⟨⟨t, p⟩, y, hy, rfl⟩
    exact ⟨t, ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩, notMem_flatBand_of_mem_cutBody hy, rfl⟩
  · rintro ⟨t, y, hy, rfl⟩
    obtain ⟨p, hp⟩ := exists_position hy
    exact ⟨⟨t, p⟩, _, hp, rfl⟩

end IsLabelledNumbers

end NormalSurfaces.Retriangulate
