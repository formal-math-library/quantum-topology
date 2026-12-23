/-
The cells into which flat discs cut a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.FlatBands
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.TruncatedTetrahedron

/-!
# The cells between flat discs

A position in a tetrahedron says, for each type of disc, how many discs of the type are passed.
The points outside the open bands of half width one quarter about the discs fall into the cells of
the positions, each cut out of the tetrahedron by planes that do not meet.

## Main definitions and results

* `NormalSurfaces.Retriangulate.positionCuts`, with `isSeparatedCuts_positionCuts`.
* `NormalSurfaces.Retriangulate.exists_position`: the cells cover the outside.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The numbers of discs passed in a tetrahedron. -/
abbrev Position (x : τ × Fin 10 → ℕ) (t : τ) : Type :=
  ∀ k : Fin 7, Fin (x (t, k.castLE (by norm_num)) + 1)

/-- The planes that bound the cell of a position: above the last disc passed and below the next. -/
abbrev PositionSide (p : Position x t) : Type :=
  {q : Fin 7 × Bool //
    if q.2 then 0 < (p q.1 : ℕ) else (p q.1 : ℕ) < x (t, q.1.castLE (by norm_num))}

/-- The values at the corners of the functions cutting out a cell. -/
noncomputable def positionCuts (p : Position x t) (q : PositionSide p) (b : Fin 4) : ℝ :=
  if q.1.2 then discWeight x t q.1.1 b - ((p q.1.1 : ℕ) + 1 / 4)
  else ((p q.1.1 : ℕ) + 1 - 1 / 4) - discWeight x t q.1.1 b

/-- A cutting function is the distance of a level from its bound. -/
theorem cutForm_positionCuts (p : Position x t) (q : PositionSide p) {y : Fin 4 → ℝ}
    (hy : ∑ b, y b = 1) :
    cutForm (positionCuts p) (.inr q) y =
      if q.1.2 then discLevel x t q.1.1 y - ((p q.1.1 : ℕ) + 1 / 4)
      else ((p q.1.1 : ℕ) + 1 - 1 / 4) - discLevel x t q.1.1 y := by
  rw [discLevel_eq_sum]
  show ∑ b, y b * positionCuts p q b = _
  unfold positionCuts
  split_ifs <;>
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul]

/-- The weights of a level are integers. -/
theorem exists_discWeight_eq_int (t : τ) (k : Fin 7) (b : Fin 4) :
    ∃ m : ℤ, discWeight x t k b = m := by
  unfold discWeight
  split_ifs with h₁ h₂
  · exact ⟨edgeGaps x t ⟨k, h₁⟩ b, by simp⟩
  · exact ⟨-(triangles x t b : ℤ), by simp⟩
  · exact ⟨(triangles x t b : ℤ) + squares x t ⟨k.val - 4, by omega⟩ + 1, by simp⟩

/-- A point of a cell lies in the tetrahedron. -/
theorem mem_stdSimplex_of_mem_cutBody {ι : Type*} {L : ι → Fin 4 → ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ cutBody L) : y ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun a => hy.2 (.inl a), hy.1⟩

/-- **The planes of a cell do not meet.** -/
theorem IsDiscNumbers.isSeparatedCuts_positionCuts (hx : IsDiscNumbers x) (p : Position x t) :
    IsSeparatedCuts (positionCuts p) where
  ne_zero q b h := by
    obtain ⟨m, hm⟩ := exists_discWeight_eq_int (x := x) t q.1.1 b
    unfold positionCuts at h
    rw [hm] at h
    split_ifs at h
    · have h' : ((4 * (m - (p q.1.1 : ℕ)) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective (α := ℝ) h'
      omega
    · have h' : ((4 * (((p q.1.1 : ℕ) + 1 : ℤ) - m)) : ℤ) = ((1 : ℤ) : ℝ) := by
        push_cast; linarith
      have := Int.cast_injective (α := ℝ) h'
      omega
  eq_of_zero y hy q q' h h' := by
    let z : stdSimplex ℝ (Fin 4) := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩
    have key : ∀ q : PositionSide p, cutForm (positionCuts p) (.inr q) y = 0 →
        ∃ j, j < x (t, q.1.1.castLE (by norm_num)) ∧
          discLevel x t q.1.1 z - (j + 1) = (if q.1.2 then 1 / 4 else -(1 / 4)) ∧
          j = (if q.1.2 then (p q.1.1 : ℕ) - 1 else (p q.1.1 : ℕ)) := by
      intro q hq
      rw [cutForm_positionCuts p q hy.1] at hq
      obtain ⟨⟨k, s⟩, hs⟩ := q
      cases s
      · refine ⟨(p k : ℕ), by simpa using hs, ?_, by simp⟩
        simp only [if_false, Bool.false_eq_true] at hq ⊢
        show discLevel x t k y - _ = _
        linarith
      · simp only [if_true] at hs hq ⊢
        refine ⟨(p k : ℕ) - 1, by have := (p k).isLt; omega, ?_, rfl⟩
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega))]
        push_cast
        show discLevel x t k y - _ = _
        linarith
    obtain ⟨j, hj, e, hjp⟩ := key q h
    obtain ⟨j', hj', e', hjp'⟩ := key q' h'
    have hsmall : ∀ s : Bool, |(if s then 1 / 4 else -(1 / 4) : ℝ)| < 1 / 2 := by
      intro s; cases s <;> norm_num [abs_of_pos]
    obtain ⟨hk, hjj⟩ := hx.eq_of_near hj hj' (by rw [e]; exact hsmall _)
      (by rw [e']; exact hsmall _)
    refine Subtype.ext (Prod.ext hk ?_)
    obtain ⟨⟨k, s⟩, hs⟩ := q
    obtain ⟨⟨k', s'⟩, hs'⟩ := q'
    subst hk hjj
    cases s <;> cases s' <;> simp at hjp hjp' e e' ⊢ <;> linarith

/-- A cell misses the open bands. -/
theorem notMem_flatBand_of_mem_cutBody {p : Position x t} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (positionCuts p)) :
    y ∉ flatBand x t {r | |r| < 1 / 4} := by
  rintro ⟨k, j, hj, hr⟩
  rw [mem_ofPred_eq, abs_lt] at hr
  rcases Nat.lt_or_ge j (p k) with h | h
  · have := hy.2 (.inr ⟨(k, true), show 0 < (p k : ℕ) by omega⟩)
    rw [cutForm_positionCuts p _ hy.1, if_pos rfl] at this
    have h' : (j : ℝ) + 1 ≤ (p k : ℕ) := by exact_mod_cast h
    linarith [hr.2]
  · have := hy.2 (.inr ⟨(k, false), show (p k : ℕ) < x (t, k.castLE (by norm_num)) by omega⟩)
    rw [cutForm_positionCuts p _ hy.1, if_neg Bool.false_ne_true] at this
    have h' : ((p k : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    linarith [hr.1]

/-- On the edge of a band a plane of the cell vanishes. -/
theorem exists_side_of_mem_flatBand {p : Position x t} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (positionCuts p)) (h : y ∈ flatBand x t {r | |r| ≤ 1 / 4}) :
    ∃ q, cutForm (positionCuts p) (.inr q) (y : Fin 4 → ℝ) = 0 := by
  obtain ⟨k, j, hj, hr⟩ := h
  rw [mem_ofPred_eq, abs_le] at hr
  rcases Nat.lt_or_ge j (p k) with h | h
  · refine ⟨⟨(k, true), show 0 < (p k : ℕ) by omega⟩, le_antisymm ?_ (hy.2 _)⟩
    rw [cutForm_positionCuts p _ hy.1, if_pos rfl]
    have h' : (j : ℝ) + 1 ≤ (p k : ℕ) := by exact_mod_cast h
    linarith [hr.2]
  · refine ⟨⟨(k, false), show (p k : ℕ) < x (t, k.castLE (by norm_num)) by omega⟩,
      le_antisymm ?_ (hy.2 _)⟩
    rw [cutForm_positionCuts p _ hy.1, if_neg Bool.false_ne_true]
    have h' : ((p k : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    linarith [hr.1]

/-- A vanishing plane of a cell is on the edge of a band. -/
theorem mem_flatBand_of_side {p : Position x t} {y : stdSimplex ℝ (Fin 4)} {q : PositionSide p}
    (h : cutForm (positionCuts p) (.inr q) (y : Fin 4 → ℝ) = 0) :
    y ∈ flatBand x t {r | |r| ≤ 1 / 4} := by
  rw [cutForm_positionCuts p q (coord_sum y)] at h
  obtain ⟨⟨k, s⟩, hs⟩ := q
  cases s
  · simp only [Bool.false_eq_true, if_false] at hs h
    refine ⟨k, p k, hs, ?_⟩
    rw [mem_ofPred_eq, abs_le]
    constructor <;> linarith
  · simp only [if_true] at hs h
    refine ⟨k, (p k : ℕ) - 1, by have := (p k).isLt; omega, ?_⟩
    rw [mem_ofPred_eq, abs_le]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega))]
    push_cast
    constructor <;> linarith

/-- A point outside the open bands is in the cell of some position. -/
theorem exists_position {y : stdSimplex ℝ (Fin 4)} (hy : y ∉ flatBand x t {r | |r| < 1 / 4}) :
    ∃ p : Position x t, (y : Fin 4 → ℝ) ∈ cutBody (positionCuts p) := by
  classical
  let n : Fin 7 → ℕ := fun k => x (t, k.castLE (by norm_num))
  let m : Fin 7 → ℕ := fun k => Nat.findGreatest (fun i => (i : ℝ) < discLevel x t k y) (n k)
  refine ⟨fun k => ⟨m k, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩, coord_sum y, ?_⟩
  rintro (a | ⟨⟨k, s⟩, hs⟩)
  · exact coord_nonneg y a
  rw [cutForm_positionCuts _ _ (coord_sum y)]
  cases s
  · simp only [Bool.false_eq_true, if_false] at hs ⊢
    have hlt : m k < n k := hs
    have hle : ¬((m k + 1 : ℕ) : ℝ) < discLevel x t k y :=
      Nat.findGreatest_is_greatest (P := fun i : ℕ => (i : ℝ) < discLevel x t k y)
        (Nat.lt_succ_self (m k)) hlt
    push_cast at hle
    by_contra hcon
    refine hy ⟨k, m k, hlt, ?_⟩
    rw [mem_ofPred_eq, abs_lt]
    constructor <;> linarith
  · simp only [if_true] at hs ⊢
    have hlt : ((m k : ℕ) : ℝ) < discLevel x t k y :=
      Nat.findGreatest_of_ne_zero (P := fun i : ℕ => (i : ℝ) < discLevel x t k y) (n := n k)
        rfl hs.ne'
    by_contra hcon
    have hn : m k - 1 < n k := by
      have : m k ≤ n k := Nat.findGreatest_le _
      omega
    refine hy ⟨k, m k - 1, hn, ?_⟩
    rw [mem_ofPred_eq, abs_lt]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hs.ne')]
    push_cast
    constructor <;> linarith

/-- A straight path outside the open bands stays in its cell. -/
theorem mem_cutBody_of_segment {p : Position x t} {y z : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (positionCuts p))
    (hseg : ∀ w : stdSimplex ℝ (Fin 4), ∀ r ∈ Icc (0 : ℝ) 1,
      (w : Fin 4 → ℝ) = (1 - r) • (y : Fin 4 → ℝ) + r • (z : Fin 4 → ℝ) →
        w ∉ flatBand x t {r | |r| < 1 / 4}) :
    (z : Fin 4 → ℝ) ∈ cutBody (positionCuts p) := by
  refine ⟨coord_sum z, ?_⟩
  rintro (a | ⟨⟨k, s⟩, hs⟩)
  · exact coord_nonneg z a
  by_contra hcon
  have hy' := hy.2 (.inr ⟨(k, s), hs⟩)
  set L := fun v : Fin 4 → ℝ => cutForm (positionCuts p) (.inr ⟨(k, s), hs⟩) v
  -- the point of the path a quarter behind the plane
  have haff := isAffineForm_cutForm (positionCuts p) (.inr ⟨(k, s), hs⟩) (y : Fin 4 → ℝ)
    (z : Fin 4 → ℝ)
  push Not at hcon
  have hd : 0 < L y - L z := by simp only [L]; linarith
  -- the cutting function is negative there, so the band is entered before
  obtain ⟨r, hr, hneg, hbig⟩ : ∃ r ∈ Icc (0 : ℝ) 1, L ((1 - r) • (y : Fin 4 → ℝ) + r • z) < 0 ∧
      -(1 / 4) < L ((1 - r) • (y : Fin 4 → ℝ) + r • z) := by
    set ε := min (-L z) (1 / 8)
    have hε : 0 < ε := lt_min (by simp only [L]; linarith) (by norm_num)
    refine ⟨(L y + ε) / (L y - L z), ⟨div_nonneg (by linarith [hy']) hd.le, ?_⟩, ?_, ?_⟩
    · rw [div_le_one hd]; linarith [min_le_left (-L z) (1 / 8 : ℝ)]
    all_goals
      show _ < _
      rw [show L ((1 - (L y + ε) / (L y - L z)) • (y : Fin 4 → ℝ) + ((L y + ε) / (L y - L z)) •
        (z : Fin 4 → ℝ)) = (1 - (L y + ε) / (L y - L z)) * L y + (L y + ε) / (L y - L z) * L z
          from haff _]
      generalize L (y : Fin 4 → ℝ) = A, L (z : Fin 4 → ℝ) = B at hd ⊢
      rw [show (1 - (A + ε) / (A - B)) * A + (A + ε) / (A - B) * B = -ε by
        field_simp; ring]
      linarith [min_le_right (-L z) (1 / 8 : ℝ)]
  set w : stdSimplex ℝ (Fin 4) := ⟨(1 - r) • (y : Fin 4 → ℝ) + r • z,
    convex_stdSimplex ℝ (Fin 4) y.2 z.2 (by linarith [hr.2]) hr.1 (by ring)⟩
  refine hseg w r hr rfl ?_
  change cutForm (positionCuts p) (.inr ⟨(k, s), hs⟩) (w : Fin 4 → ℝ) < 0 at hneg
  change -(1 / 4) < cutForm (positionCuts p) (.inr ⟨(k, s), hs⟩) (w : Fin 4 → ℝ) at hbig
  rw [cutForm_positionCuts p _ (coord_sum w)] at hneg hbig
  cases s
  · simp only [Bool.false_eq_true, if_false] at hs hneg hbig
    refine ⟨k, p k, hs, ?_⟩
    rw [mem_ofPred_eq, abs_lt]
    constructor <;> linarith
  · simp only [if_true] at hs hneg hbig
    refine ⟨k, (p k : ℕ) - 1, by have := (p k).isLt; omega, ?_⟩
    rw [mem_ofPred_eq, abs_lt]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega))]
    push_cast
    constructor <;> linarith

end NormalSurfaces.Retriangulate
