/-
The levels of flat discs along an edge, and the position of a point between the bands.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# Levels along an edge and positions

Along an edge the level of a disc that crosses it runs at the speed of the numbering of the points
of the edge, up or down. A point outside the open bands lies in the cell of one position only,
and straight paths outside the open bands keep the position.

## Main definitions

* `LowDimensionalTopology.Tower.edgePoint`: a point of an edge.
* `LowDimensionalTopology.Tower.fullCuts`: the cuts of a position with all pairs of a type and a direction
  as names, constant for those that do not cut.
* `LowDimensionalTopology.Tower.positionOf`: the position of a point.

## Main results

* `LowDimensionalTopology.Tower.exists_level_edge`: the level along an edge.
* `LowDimensionalTopology.Tower.positionOf_eq_of_segment`: a path outside the bands keeps the position.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The point of the edge from `a` to `b` at the weight `s` from `a`. -/
def edgePoint (a b : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  Pi.single a (1 - s) + Pi.single b s

variable {a b : Fin 4}

/-- The coordinates of a point of an edge. -/
theorem edgePoint_apply (hab : a ≠ b) (s : ℝ) :
    edgePoint a b s a = 1 - s ∧ edgePoint a b s b = s ∧
      ∀ c, c ≠ a → c ≠ b → edgePoint a b s c = 0 := by
  refine ⟨?_, ?_, fun c h₁ h₂ => ?_⟩ <;> simp [edgePoint, hab.symm, *]

/-- A weighted sum over the coordinates of a point of an edge. -/
theorem sum_edgePoint_mul (s : ℝ) (w : Fin 4 → ℝ) :
    ∑ c, edgePoint a b s c * w c = (1 - s) * w a + s * w b := by
  simp [edgePoint, add_mul, Finset.sum_add_distrib, Pi.single_apply]

/-- The coordinates sum to one. -/
theorem sum_edgePoint (s : ℝ) : ∑ c, edgePoint a b s c = 1 := by
  simp [edgePoint, Finset.sum_add_distrib]

/-- A point of an edge is in the tetrahedron. -/
theorem edgePoint_mem (hab : a ≠ b) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    edgePoint a b s ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨ha, hb, hc⟩ := edgePoint_apply hab s
  refine ⟨fun c => ?_, sum_edgePoint s⟩
  rcases eq_or_ne c a with rfl | hca
  · rw [ha]; linarith
  rcases eq_or_ne c b with rfl | hcb
  · rw [hb]; exact h₀
  · rw [hc c hca hcb]

/-- The same edge from the other end. -/
theorem edgePoint_comm (s : ℝ) : edgePoint b a (1 - s) = edgePoint a b s := by
  rw [edgePoint, edgePoint, sub_sub_cancel, add_comm]

/-- Between two points of an edge are points of the edge. -/
theorem edgePoint_line (s s' r : ℝ) :
    (1 - r) • edgePoint a b s + r • edgePoint a b s' =
      edgePoint a b ((1 - r) * s + r * s') := by
  funext c
  simp only [edgePoint, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A point of an edge, among the weights on the labels, does not depend on the tetrahedron. -/
theorem placeMap_edgePoint {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (t : τ) (a b : Fin 4)
    (r : ℝ) : placeMap V t (edgePoint a b r) = Pi.single (V t a) (1 - r) + Pi.single (V t b) r := by
  have h : ∀ (c : Fin 4) (s : ℝ), placeMap V t (Pi.single c s) = Pi.single (V t c) s := by
    intro c s
    rw [placeMap, LinearMap.sum_apply,
      Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp [← Pi.single_smul']
  rw [edgePoint, map_add, h, h]

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- An edge has an interval. -/
theorem edgeGaps_pos (hab : a ≠ b) : 0 < edgeGaps x t a b := by
  simp [edgeGaps, hab]

/-- The intervals of an edge from its two ends. -/
theorem edgeGaps_comm (t : τ) (a b : Fin 4) : edgeGaps x t a b = edgeGaps x t b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  rw [edgeGaps_eq_arcSum hab hca hcb, edgeGaps_eq_arcSum hab.symm hcb hca]
  omega

/-- **The bands on an edge, read from a point of it.** -/
theorem mem_flatBand_edgePoint (hx : IsDiscNumbers x) (hab : a ≠ b) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {y : stdSimplex ℝ (Fin 4)} {s : ℝ}
    (hy : (y : Fin 4 → ℝ) = edgePoint a b s) :
    y ∈ flatBand x t R ↔
      ∃ i : ℕ, i + 1 < edgeGaps x t a b ∧ s * edgeGaps x t a b - (i + 1) ∈ R := by
  obtain ⟨-, hb, hc⟩ := edgePoint_apply hab s
  rw [hx.mem_flatBand_iff_edge hneg hsmall hab fun c h₁ h₂ => by rw [hy, hc c h₁ h₂], hy, hb]

/-- A point outside the open bands of an edge. -/
theorem notMem_flatBand_edgePoint (hx : IsDiscNumbers x) (hab : a ≠ b)
    {y : stdSimplex ℝ (Fin 4)} {s : ℝ} (hy : (y : Fin 4 → ℝ) = edgePoint a b s)
    (h : ∀ i : ℕ, i + 1 < edgeGaps x t a b → 1 / 4 ≤ |s * edgeGaps x t a b - (i + 1)|) :
    y ∉ flatBand x t {r | |r| < 1 / 4} := by
  rw [mem_flatBand_edgePoint hx hab (R := {r | |r| < 1 / 4}) (fun r hr => by simpa using hr)
    (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) hy]
  rintro ⟨i, hi, hr⟩
  exact absurd hr (not_lt.2 (h i hi))

/-- **The level of a disc along an edge that it crosses** at the point number `i + 1` moves with
the numbering of the points, in the direction in which it lies from the first end. -/
theorem exists_level_edge (hx : IsDiscNumbers x) (hab : a ≠ b) {k : Fin 7} {j i : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hi : i + 1 < edgeGaps x t a b)
    (hL : discLevel x t k (edgePoint a b ((i + 1 : ℕ) / edgeGaps x t a b)) = j + 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s : ℝ, discLevel x t k (edgePoint a b s) - (j + 1) =
      σ * (s * edgeGaps x t a b - (i + 1)) := by
  set N : ℕ := edgeGaps x t a b with hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (edgeGaps_pos hab)
  set m : ℝ := (discWeight x t k b - discWeight x t k a) / N with hm
  have hlin : ∀ s : ℝ, discLevel x t k (edgePoint a b s) - (j + 1) = m * (s * N - (i + 1)) := by
    intro s
    rw [discLevel_eq_sum, sum_edgePoint_mul] at hL ⊢
    rw [← hL, hm]
    push_cast
    field_simp
    ring
  have hi' : (i : ℝ) + 1 + 1 ≤ N := by exact_mod_cast hi
  set ε : ℝ := 1 / (4 * (|m| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    rw [hε]; gcongr; linarith [abs_nonneg m]
  have hmε : |m| * ε < 1 / 2 := by
    have : |m| * ε ≤ 1 / 4 := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith
    linarith
  set s : ℝ := ((i : ℝ) + 1 + ε) / N with hs
  have hsN : s * N - (i + 1) = ε := by rw [hs]; field_simp; ring
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hN0]; linarith
  let y : stdSimplex ℝ (Fin 4) := ⟨edgePoint a b s, edgePoint_mem hab hs0 hs1⟩
  obtain ⟨k', j', hj', hr⟩ := (mem_flatBand_edgePoint hx hab (R := {r | |r| = ε})
    (fun r hr => by simpa using hr)
    (fun r hr => lt_of_le_of_lt (le_of_eq hr) (by linarith)) (y := y) (s := s) rfl).2
    ⟨i, hi, by rw [mem_ofPred_eq, hsN, abs_of_pos hε0]⟩
  have hy : discLevel x t k y - (j + 1) = m * ε := (hlin s).trans (by rw [hsN])
  obtain ⟨rfl, rfl⟩ := hx.eq_of_near hj hj' (y := y)
    (by rw [hy, abs_mul, abs_of_pos hε0]; exact hmε)
    (lt_of_le_of_lt (le_of_eq hr) (by linarith))
  rw [mem_ofPred_eq, hy, abs_mul, abs_of_pos hε0] at hr
  have hm1 : |m| = 1 := (mul_eq_right₀ hε0.ne').1 hr
  exact ⟨m, (abs_eq zero_le_one).1 hm1, hlin⟩

open Classical in
/-- The cuts of a position, with all pairs as names. -/
def fullCuts (p : Position x t) (q : Fin 7 × Bool) (c : Fin 4) : ℝ :=
  if h : (if q.2 then 0 < (p q.1 : ℕ) else (p q.1 : ℕ) < x (t, q.1.castLE (by norm_num)))
    then positionCuts p ⟨q, h⟩ c else 1

/-- The forms of the named cuts. -/
theorem cutForm_fullCuts (p : Position x t) (q : Fin 7 × Bool) {y : Fin 4 → ℝ}
    (hy : ∑ c, y c = 1) :
    (∃ h, cutForm (fullCuts p) (.inr q) y = cutForm (positionCuts p) (.inr ⟨q, h⟩) y) ∨
      cutForm (fullCuts p) (.inr q) y = 1 := by
  by_cases h : (if q.2 then 0 < (p q.1 : ℕ) else (p q.1 : ℕ) < x (t, q.1.castLE (by norm_num)))
  · exact Or.inl ⟨h, Finset.sum_congr rfl fun c _ => by rw [fullCuts, dif_pos h]⟩
  · refine Or.inr (Eq.trans ?_ hy)
    exact Finset.sum_congr rfl fun c _ => by rw [fullCuts, dif_neg h, mul_one]

/-- A cut that is named by a side of the position is that side. -/
theorem cutForm_fullCuts_side (p : Position x t) (q : PositionSide p) (y : Fin 4 → ℝ) :
    cutForm (fullCuts p) (.inr q.1) y = cutForm (positionCuts p) (.inr q) y :=
  Finset.sum_congr rfl fun c _ => by rw [fullCuts, dif_pos q.2]

/-- The named cuts cut out the cell of the position. -/
theorem cutBody_fullCuts (p : Position x t) : cutBody (fullCuts p) = cutBody (positionCuts p) := by
  ext y
  refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, ?_⟩⟩
  · rintro (c | q)
    · exact hy.2 (.inl c)
    · exact cutForm_fullCuts_side p q y ▸ hy.2 (.inr q.1)
  · rintro (c | q)
    · exact hy.2 (.inl c)
    · rcases cutForm_fullCuts p q hy.1 with ⟨h, e⟩ | e
      · exact e ▸ hy.2 (.inr ⟨q, h⟩)
      · exact e ▸ zero_le_one

/-- **The named cuts are separated.** -/
theorem isSeparatedCuts_fullCuts (hx : IsDiscNumbers x) (p : Position x t) :
    IsSeparatedCuts (fullCuts p) where
  ne_zero q c := by
    by_cases h : (if q.2 then 0 < (p q.1 : ℕ)
        else (p q.1 : ℕ) < x (t, q.1.castLE (by norm_num)))
    · rw [fullCuts, dif_pos h]
      exact (hx.isSeparatedCuts_positionCuts p).ne_zero _ c
    · rw [fullCuts, dif_neg h]
      exact one_ne_zero
  eq_of_zero y hy q q' h h' := by
    rcases cutForm_fullCuts p q hy.1 with ⟨w, e⟩ | e
    · rcases cutForm_fullCuts p q' hy.1 with ⟨w', e'⟩ | e'
      · exact congrArg Subtype.val ((hx.isSeparatedCuts_positionCuts p).eq_of_zero y
          (cutBody_fullCuts p ▸ hy) ⟨q, w⟩ ⟨q', w'⟩ (e.symm.trans h) (e'.symm.trans h'))
      · exact absurd (e'.symm.trans h') one_ne_zero
    · exact absurd (e.symm.trans h) one_ne_zero

/-- A vanishing named cut is on the edge of a band. -/
theorem mem_flatBand_of_fullCuts {p : Position x t} {y : stdSimplex ℝ (Fin 4)}
    {q : Fin 7 × Bool} (h : cutForm (fullCuts p) (.inr q) (y : Fin 4 → ℝ) = 0) :
    y ∈ flatBand x t {r | |r| ≤ 1 / 4} := by
  rcases cutForm_fullCuts p q (coord_sum y) with ⟨w, e⟩ | e
  · exact mem_flatBand_of_side (e.symm.trans h)
  · exact absurd (e.symm.trans h) one_ne_zero

/-- On the edge of a band a named cut vanishes. -/
theorem exists_fullCuts_of_mem_flatBand {p : Position x t} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (fullCuts p)) (h : y ∈ flatBand x t {r | |r| ≤ 1 / 4}) :
    ∃ q, cutForm (fullCuts p) (.inr q) (y : Fin 4 → ℝ) = 0 := by
  obtain ⟨q, hq⟩ := exists_side_of_mem_flatBand (cutBody_fullCuts p ▸ hy) h
  exact ⟨q.1, (cutForm_fullCuts_side p q _).trans hq⟩

/-- **At the edge of the band of a disc one cut vanishes, read from the level alone.** -/
theorem exists_fullCuts_of_level {p : Position x t} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {δ : ℝ} (hδ : δ = 1 / 4 ∨ δ = -(1 / 4))
    {y : Fin 4 → ℝ} (hy : y ∈ cutBody (fullCuts p)) (hL : discLevel x t k y = j + 1 + δ) :
    ∃ q, ∀ z : Fin 4 → ℝ, ∑ c, z c = 1 → discLevel x t k z = j + 1 + δ →
      cutForm (fullCuts p) (.inr q) z = 0 := by
  rw [cutBody_fullCuts] at hy
  have hlow : ∀ h : 0 < (p k : ℕ), ((p k : ℕ) : ℝ) + 1 / 4 ≤ j + 1 + δ := fun h => by
    have := hy.2 (.inr ⟨(k, true), h⟩)
    rw [cutForm_positionCuts p _ hy.1, if_pos rfl, hL] at this
    linarith
  have hhigh : ∀ h : (p k : ℕ) < x (t, k.castLE (by norm_num)),
      (j : ℝ) + 1 + δ ≤ (p k : ℕ) + 1 - 1 / 4 := fun h => by
    have := hy.2 (.inr ⟨(k, false), h⟩)
    rw [cutForm_positionCuts p _ hy.1, if_neg Bool.false_ne_true, hL] at this
    linarith
  rcases hδ with rfl | rfl
  · have hp : (p k : ℕ) = j + 1 := by
      have h₁ : j + 1 ≤ (p k : ℕ) := by
        by_contra hcon
        have := hhigh (by omega)
        have : ((p k : ℕ) : ℝ) ≤ j := by exact_mod_cast (show (p k : ℕ) ≤ j by omega)
        linarith
      refine le_antisymm ?_ h₁
      by_contra hcon
      have := hlow (by omega)
      have : (j : ℝ) + 2 ≤ (p k : ℕ) := by exact_mod_cast (show j + 2 ≤ (p k : ℕ) by omega)
      linarith
    have hv : 0 < (p k : ℕ) := by omega
    refine ⟨(k, true), fun z hz hzL => ?_⟩
    rw [cutForm_fullCuts_side p ⟨(k, true), hv⟩, cutForm_positionCuts p _ hz, if_pos rfl, hzL, hp]
    push_cast
    ring
  · have hp : (p k : ℕ) = j := by
      have h₁ : (p k : ℕ) ≤ j := by
        by_contra hcon
        have := hlow (by omega)
        have : (j : ℝ) + 1 ≤ (p k : ℕ) := by exact_mod_cast (show j + 1 ≤ (p k : ℕ) by omega)
        linarith
      refine le_antisymm h₁ ?_
      by_contra hcon
      have := hhigh (by omega)
      have : ((p k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (show (p k : ℕ) + 1 ≤ j by omega)
      linarith
    have hv : (p k : ℕ) < x (t, k.castLE (by norm_num)) := by omega
    refine ⟨(k, false), fun z hz hzL => ?_⟩
    rw [cutForm_fullCuts_side p ⟨(k, false), hv⟩, cutForm_positionCuts p _ hz,
      if_neg Bool.false_ne_true, hzL, hp]
    ring

/-- A point is in the cell of one position only. -/
theorem position_unique {p p' : Position x t} {y : Fin 4 → ℝ} (hy : y ∈ cutBody (fullCuts p))
    (hy' : y ∈ cutBody (fullCuts p')) : p = p' := by
  rw [cutBody_fullCuts] at hy hy'
  have key : ∀ p p' : Position x t, y ∈ cutBody (positionCuts p) →
      y ∈ cutBody (positionCuts p') → ∀ k, ¬ (p k : ℕ) < (p' k : ℕ) := by
    intro p p' hy hy' k hlt
    have h₁ := hy.2 (.inr ⟨(k, false), show (p k : ℕ) < x (t, k.castLE (by norm_num)) by
      have := (p' k).isLt; omega⟩)
    have h₂ := hy'.2 (.inr ⟨(k, true), show 0 < (p' k : ℕ) by omega⟩)
    rw [cutForm_positionCuts p _ hy.1, if_neg Bool.false_ne_true] at h₁
    rw [cutForm_positionCuts p' _ hy.1, if_pos rfl] at h₂
    have : ((p k : ℕ) : ℝ) + 1 ≤ (p' k : ℕ) := by exact_mod_cast hlt
    linarith
  exact funext fun k => Fin.ext (le_antisymm (not_lt.1 (key p' p hy' hy k))
    (not_lt.1 (key p p' hy hy' k)))

open Classical in
/-- The position of a point outside the open bands. -/
def positionOf (x : τ × Fin 10 → ℕ) (t : τ) (y : Fin 4 → ℝ) : Position x t :=
  if h : ∃ p : Position x t, y ∈ cutBody (fullCuts p) then h.choose else fun _ => 0

/-- A point of a cell has its position. -/
theorem positionOf_eq {p : Position x t} {y : Fin 4 → ℝ} (hy : y ∈ cutBody (fullCuts p)) :
    positionOf x t y = p := by
  have h : ∃ p : Position x t, y ∈ cutBody (fullCuts p) := ⟨p, hy⟩
  rw [positionOf, dif_pos h]
  exact position_unique h.choose_spec hy

/-- A point outside the open bands is in the cell of its position. -/
theorem mem_cutBody_positionOf {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∉ flatBand x t {r | |r| < 1 / 4}) :
    (y : Fin 4 → ℝ) ∈ cutBody (fullCuts (positionOf x t y)) := by
  obtain ⟨p, hp⟩ := exists_position hy
  rw [← cutBody_fullCuts] at hp
  rwa [positionOf_eq hp]

/-- **A straight path outside the open bands keeps the position.** -/
theorem positionOf_eq_of_segment {y z : stdSimplex ℝ (Fin 4)}
    (hseg : ∀ w : stdSimplex ℝ (Fin 4), ∀ r ∈ Icc (0 : ℝ) 1,
      (w : Fin 4 → ℝ) = (1 - r) • (y : Fin 4 → ℝ) + r • (z : Fin 4 → ℝ) →
        w ∉ flatBand x t {r | |r| < 1 / 4}) :
    positionOf x t z = positionOf x t y := by
  have hy : y ∉ flatBand x t {r | |r| < 1 / 4} := hseg y 0 ⟨le_rfl, zero_le_one⟩ (by simp)
  have h := mem_cutBody_positionOf hy
  rw [cutBody_fullCuts] at h
  have := mem_cutBody_of_segment h hseg
  rw [← cutBody_fullCuts] at this
  exact positionOf_eq this

/-- A point of an edge in a cell is a corner if it is an end or a cut vanishes at it. -/
theorem exists_cutPoint_edgePoint (hx : IsDiscNumbers x) {p : Position x t} (hab : a ≠ b) {s : ℝ}
    (hy : edgePoint a b s ∈ cutBody (fullCuts p))
    (h : s = 0 ∨ ∃ q, cutForm (fullCuts p) (.inr q) (edgePoint a b s) = 0) :
    ∃ j : CutCorner (fullCuts p), cutPoint (fullCuts p) j = edgePoint a b s := by
  obtain ⟨ha, hb, hc⟩ := edgePoint_apply hab s
  refine (isSeparatedCuts_fullCuts hx p).exists_eq_cutPoint hy fun d hd hz => ?_
  have h0 : ∀ c, c ≠ a → c ≠ b → d c = 0 := fun c h₁ h₂ => hz (.inl c) (hc c h₁ h₂)
  have hs : ∀ w : Fin 4 → ℝ, ∑ c, d c * w c = d a * w a + d b * w b := fun w => by
    rw [← Finset.sum_pair (f := fun c => d c * w c) hab]
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc' => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
    simp [h0 c hc'.1 hc'.2]
  have e := hs 1
  simp only [Pi.one_apply, mul_one, hd] at e
  have hdb : d b = 0 := by
    rcases h with rfl | ⟨q, hq⟩
    · exact hz (.inl b) hb
    have hl := hz _ hq
    have hne := (isSeparatedCuts_fullCuts hx p).ne_zero q a
    change ∑ c, d c * fullCuts p q c = 0 at hl
    change ∑ c, edgePoint a b s c * fullCuts p q c = 0 at hq
    rw [hs, show d a = -d b by linarith] at hl
    rw [sum_edgePoint_mul] at hq
    by_contra hne'
    have heq : fullCuts p q b = fullCuts p q a := by
      have : d b * (fullCuts p q b - fullCuts p q a) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hne']
    exact hne (by rw [heq] at hq; linarith)
  funext c
  rcases eq_or_ne c a with rfl | hca
  · show d c = 0; linarith
  rcases eq_or_ne c b with rfl | hcb
  · exact hdb
  · exact h0 c hca hcb

end LowDimensionalTopology.Tower
