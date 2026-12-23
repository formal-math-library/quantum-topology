/-
Charts of the square and of the hexagon with opposite sides paired.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Merge
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.SquareChart

/-!
# The two normal forms

A paired disc with four or six sides, opposite ones paired, is a square glued by translations: of
six sides, two are put on the upper and two on the lower side.  So it has a chart.

## Main results

* `LowDimensionalTopology.Tower.PairedDisc.exists_chart_of_four`.
* `LowDimensionalTopology.Tower.PairedDisc.exists_chart_of_six`.
-/

open Set Metric Relation Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A point of the perimeter, one period later. -/
theorem perimeter_sub_one {a b : ℝ} (h : a = b + 1) : perimeter a = perimeter b := by
  rw [h]
  exact_mod_cast perimeter_add_intCast b 1

/-- The four sides of the square along the perimeter. -/
theorem perimeter_sides {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    perimeter (x / 8) = (1, x) ∧ perimeter (1 / 4 - x / 8) = (x, 1) ∧
      perimeter (1 / 2 - x / 8) = (-1, x) ∧ perimeter (3 / 4 + x / 8) = (x, -1) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_or_gt 0 x with h | h
    · obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
          perimeter_cases (u := x / 8) (by linarith) (by linarith) <;>
          (rw [e]; ext <;> simp only [] <;> linarith)
    · rw [← perimeter_sub_one (b := x / 8) rfl]
      obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
          perimeter_cases (u := x / 8 + 1) (by linarith) (by linarith) <;>
          (rw [e]; ext <;> simp only [] <;> linarith)
  on_goal 1 => obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
    perimeter_cases (u := 1 / 4 - x / 8) (by linarith) (by linarith) <;>
    (rw [e]; ext <;> simp only [] <;> linarith)
  on_goal 1 => obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
    perimeter_cases (u := 1 / 2 - x / 8) (by linarith) (by linarith) <;>
    (rw [e]; ext <;> simp only [] <;> linarith)
  obtain ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ :=
    perimeter_cases (u := 3 / 4 + x / 8) (by linarith) (by linarith) <;>
    (rw [e]; ext <;> simp only [] <;> linarith)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {K : ℕ}

/-- The pieces of a chart from a normal form. -/
def chartBound (K : ℕ) : ℕ := 64 * (K * stepBound)

/-- **Four sides.** -/
theorem PairedDisc.exists_chart_of_four (D : PairedDisc T 4 K) (h : ∀ i, D.pair i = i + 2) :
    ∃ (c : ℂ → W) (d : W → ℂ), Continuous c ∧ range c = T ∧
      (∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I) ∧
      HasPiecesOn (chartBound K) c (Icc 0 1 ×ℂ Icc 0 1) ∧ HasPiecesOn (chartBound K) d T ∧
      ∀ x ∈ T, c (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  obtain ⟨R, R', -, hR'c, hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed (c := 7 / 8) ⟨by norm_num, by norm_num⟩ continuousOn_id
      (strictMono_id.strictMonoOn _) rfl rfl
      ((hasPiecesOn_affine (AffineMap.id ℝ ℝ) _).congr fun u _ => rfl)
  have hle : coneBound (2 * 24 * 1) ≤ stepBound := coneBound_le_stepBound (by norm_num)
  have hs : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 2 * s - 1 ∈ Icc (-1 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hn : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - 2 * s ∈ Icc (-1 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, R (side 4 0 s) = (1, 2 * s - 1) ∧
      R (side 4 1 s) = (1 - 2 * s, 1) ∧ R (side 4 2 s) = (-1, 1 - 2 * s) ∧
      R (side 4 3 s) = (2 * s - 1, -1) := fun s h' => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [side, hRθ _ (sideArg_mem _ h'), id]
    · rw [perimeter_sub_one (b := (2 * s - 1) / 8) (by simp; ring), (perimeter_sides (hs h')).1]
    · rw [perimeter_sub_one (b := 1 / 4 - (1 - 2 * s) / 8) (by simp; ring),
        (perimeter_sides (hn h')).2.1]
    · rw [perimeter_sub_one (b := 1 / 2 - (1 - 2 * s) / 8) (by simp; ring),
        (perimeter_sides (hn h')).2.2.1]
    · rw [perimeter_sub_one (b := 3 / 4 + (2 * s - 1) / 8) (by simp; ring),
        (perimeter_sides (hs h')).2.2.2]
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (1 - s) ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hh : ∀ y ∈ Icc (-1 : ℝ) 1, D.map (R' (1, y)) = D.map (R' (-1, y)) := fun y hy => by
    have ht : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show ((1 : ℝ), y) = R (side 4 0 ((y + 1) / 2)) by rw [(key _ ht).1]; ext <;> simp; ring,
      show ((-1 : ℝ), y) = R (side 4 2 (1 - (y + 1) / 2)) by
        rw [(key _ (hflip ht)).2.2.1]; ext <;> simp; ring,
      hR'R, hR'R, D.map_side 0 _ ht, h]
    rfl
  have hv0 : ∀ x ∈ Icc (-1 : ℝ) 1, D.map (R' (x, -1)) = D.map (R' (x, 1)) := fun x hx => by
    have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [show (x, (-1 : ℝ)) = R (side 4 3 ((x + 1) / 2)) by
        rw [(key _ ht).2.2.2]; ext <;> simp; ring,
      show (x, (1 : ℝ)) = R (side 4 1 (1 - (x + 1) / 2)) by
        rw [(key _ (hflip ht)).2.1]; ext <;> simp; ring,
      hR'R, hR'R, D.map_side 3 _ ht, h]
    rfl
  obtain ⟨c, d, hc, hr, hper, hcK, hdK, hcd⟩ :=
    D.exists_chart_of_square (σ := 0) (.inl rfl) hR'c hR'R hRR' hRn hR'n (hRK.mono hle)
      (hR'K.mono hle) hh (fun x hx x' hx' i hi => by
        have hi' : -1 ≤ i ∧ i ≤ 1 :=
          ⟨by exact_mod_cast (show (-1 : ℝ) ≤ i by push_cast at hi; linarith [hx.2, hx'.1]),
            by exact_mod_cast (show (i : ℝ) ≤ 1 by push_cast at hi; linarith [hx.1, hx'.2])⟩
        rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl <;> push_cast at hi
        · rw [show x = 1 by linarith [hx.2, hx'.1], show x' = -1 by linarith [hx.2, hx'.1],
            hv0 1 ⟨by norm_num, le_rfl⟩, hh 1 ⟨by norm_num, le_rfl⟩]
        · rw [show x' = x by linarith, hv0 x hx]
        · rw [show x = -1 by linarith [hx.1, hx'.2], show x' = 1 by linarith [hx.1, hx'.2],
            hv0 _ ⟨le_rfl, by norm_num⟩, hh 1 ⟨by norm_num, le_rfl⟩])
      fun i s hs' => by
        obtain ⟨a, b, c, d⟩ := key s hs'
        obtain ⟨a', b', c', d'⟩ := key _ (hflip hs')
        rw [h]
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        · rw [show (0 : Fin 4) + 2 = 2 from rfl, a, c']
          exact ⟨1, 0, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (1 : Fin 4) + 2 = 3 from rfl, b, d']
          exact ⟨0, 1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (2 : Fin 4) + 2 = 0 from rfl, c, a']
          exact ⟨-1, 0, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (3 : Fin 4) + 2 = 1 from rfl, d, b']
          exact ⟨0, -1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
  exact ⟨c, d, hc, hr, hper, hcK, hdK.mono (by unfold chartBound; nlinarith), hcd⟩

/-- **Six sides.** -/
theorem PairedDisc.exists_chart_of_six (D : PairedDisc T 6 K) (h : ∀ i, D.pair i = i + 3) :
    ∃ (c : ℂ → W) (d : W → ℂ), Continuous c ∧ range c = T ∧
      (∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I) ∧
      HasPiecesOn (chartBound K) c (Icc 0 1 ×ℂ Icc 0 1) ∧ HasPiecesOn (chartBound K) d T ∧
      ∀ x ∈ T, c (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  have e0 : mergeSpeed 4 0 = 0 := by norm_num [mergeSpeed]
  have e6 : mergeSpeed 4 6 = 8 := by norm_num [mergeSpeed]
  obtain ⟨R, R', -, hR'c, hR'R, hRR', hRn, hR'n, hRK, hR'K, hRθ⟩ :=
    exists_boundary_speed (K := 1 * (3 * 3) * 1) (σ := fun u => mergeSpeed 4 (u * 6) / 8)
      (c := 7 / 8) ⟨by norm_num, by norm_num⟩ (by fun_prop)
      (fun u _ v _ huv => div_lt_div_of_pos_right
        (strictMono_mergeSpeed 4 (mul_lt_mul_of_pos_right huv (by norm_num))) (by norm_num))
      (by simp [e0]) (by simp [e6]) (by
        let A : ℝ →ᵃ[ℝ] ℝ := (6 : ℝ) • AffineMap.id ℝ ℝ
        let B : ℝ →ᵃ[ℝ] ℝ := (8 : ℝ)⁻¹ • AffineMap.id ℝ ℝ
        refine (((hasPiecesOn_affine B univ).comp (hasPiecesOn_mergeSpeed 4 univ)
          (mapsTo_univ _ _)).comp (hasPiecesOn_affine A (Icc (0 : ℝ) 1))
            (mapsTo_univ _ _)).congr fun u _ => ?_
        show (8 : ℝ)⁻¹ * mergeSpeed 4 (6 * u) = mergeSpeed 4 (u * 6) / 8
        rw [inv_mul_eq_div, mul_comm (6 : ℝ)])
  have hle : coneBound (2 * 24 * (1 * (3 * 3) * 1)) ≤ stepBound :=
    coneBound_le_stepBound (by norm_num)
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (1 - s) ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, R (side 6 0 s) = (1, 2 * s - 1) ∧
      R (side 6 1 s) = (1 - s, 1) ∧ R (side 6 2 s) = (-s, 1) ∧
      R (side 6 3 s) = (-1, 1 - 2 * s) ∧ R (side 6 4 s) = (s - 1, -1) ∧
      R (side 6 5 s) = (s, -1) := fun s h' => by
    obtain ⟨s0, s1⟩ := h'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [side, hRθ _ (sideArg_mem _ ⟨s0, s1⟩)] <;>
      simp only [show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
        show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl,
        show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat, div_mul_cancel₀ _ (show (6 : ℝ) ≠ 0 by norm_num), mergeSpeed]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left zero_le_one, perimeter_sub_one (b := (2 * s - 1) / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).1]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_left zero_le_one, perimeter_sub_one (b := 1 / 4 - (1 - s) / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).2.1]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_left zero_le_one, perimeter_sub_one (b := 1 / 4 - -s / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).2.1]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith), perimeter_sub_one (b := 1 / 2 - (1 - 2 * s) / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).2.2.1]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_right (by linarith), perimeter_sub_one (b := 3 / 4 + (s - 1) / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).2.2.2]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_right (by linarith), perimeter_sub_one (b := 3 / 4 + s / 8) (by ring),
        (perimeter_sides ⟨by linarith, by linarith⟩).2.2.2]
  have hh : ∀ y ∈ Icc (-1 : ℝ) 1, D.map (R' (1, y)) = D.map (R' (-1, y)) := fun y hy => by
    have ht : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show ((1 : ℝ), y) = R (side 6 0 ((y + 1) / 2)) by rw [(key _ ht).1]; ext <;> simp; ring,
      show ((-1 : ℝ), y) = R (side 6 3 (1 - (y + 1) / 2)) by
        rw [(key _ (hflip ht)).2.2.2.1]; ext <;> simp; ring,
      hR'R, hR'R, D.map_side 0 _ ht, h]
    rfl
  obtain ⟨c, d, hc, hr, hper, hcK, hdK, hcd⟩ :=
    D.exists_chart_of_square (σ := 1) (.inr rfl) hR'c hR'R hRR' hRn hR'n (hRK.mono hle)
      (hR'K.mono hle) hh (fun x hx x' hx' i hi => by
        push_cast at hi
        have hi' : -2 < i ∧ i < 1 :=
          ⟨by exact_mod_cast (show (-2 : ℝ) < i by linarith [hx.2, hx'.1]),
            by exact_mod_cast (show (i : ℝ) < 1 by linarith [hx.1, hx'.2])⟩
        rcases (show i = -1 ∨ i = 0 by omega) with rfl | rfl <;> push_cast at hi
        · have ht : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx'.1], hx.2⟩
          rw [show (x, (-1 : ℝ)) = R (side 6 5 x) from (key x ht).2.2.2.2.2.symm,
            show (x', (1 : ℝ)) = R (side 6 2 (1 - x)) by
              rw [(key _ (hflip ht)).2.2.1]; ext <;> simp; linarith,
            hR'R, hR'R, D.map_side 5 _ ht, h]
          rfl
        · have ht : x + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx'.2]⟩
          rw [show (x, (-1 : ℝ)) = R (side 6 4 (x + 1)) by
              rw [(key _ ht).2.2.2.2.1]; ext <;> simp,
            show (x', (1 : ℝ)) = R (side 6 1 (1 - (x + 1))) by
              rw [(key _ (hflip ht)).2.1]; ext <;> simp; linarith,
            hR'R, hR'R, D.map_side 4 _ ht, h]
          rfl)
      fun i s hs' => by
        obtain ⟨a, b, c, d, e, f⟩ := key s hs'
        obtain ⟨a', b', c', d', e', f'⟩ := key _ (hflip hs')
        rw [h]
        obtain rfl | rfl | rfl | rfl | rfl | rfl :
            i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        · rw [show (0 : Fin 6) + 3 = 3 from rfl, a, d']
          exact ⟨1, 0, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (1 : Fin 6) + 3 = 4 from rfl, b, e']
          exact ⟨0, 1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (2 : Fin 6) + 3 = 5 from rfl, c, f']
          exact ⟨-1, 1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (3 : Fin 6) + 3 = 0 from rfl, d, a']
          exact ⟨-1, 0, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (4 : Fin 6) + 3 = 1 from rfl, e, b']
          exact ⟨0, -1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
        · rw [show (5 : Fin 6) + 3 = 2 from rfl, f, c']
          exact ⟨1, -1, by apply Complex.ext <;> simp [shearInv] <;> ring⟩
  exact ⟨c, d, hc, hr, hper, hcK, hdK.mono (by unfold chartBound; nlinarith), hcd⟩

end LowDimensionalTopology.Tower
