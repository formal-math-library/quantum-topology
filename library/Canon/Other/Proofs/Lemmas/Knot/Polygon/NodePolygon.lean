import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PolygonRounding

/-!
# Meshes that hold all vertices of a polygon

A polygon read through an increasing change of parameter is drawn exactly by the chords of a mesh
whose nodes hold all its vertices.

## Main results

* `Canon.Polygon.range_chordPolygon_comp`
-/

noncomputable section

open Set Function

namespace Canon.Polygon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {p : ℕ → Space}

/-- On one edge a polygon is linear in the parameter. -/
theorem curve_max_combination (hp : IsTimed m p (uniformTime m)) (q : ℤ) {x y w : ℝ}
    (hx : x ∈ Icc ((q : ℝ) / m) ((q + 1 : ℤ) / m))
    (hy : y ∈ Icc ((q : ℝ) / m) ((q + 1 : ℤ) / m)) (hw : w ∈ Icc (0 : ℝ) 1) :
    curve m p (uniformTime m) (max · 0) ((1 - w) * x + w * y) =
      (1 - w) • curve m p (uniformTime m) (max · 0) x +
        w • curve m p (uniformTime m) (max · 0) y := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hp.pos
  simp only [mem_Icc, div_le_iff₀ hm, le_div_iff₀ hm] at hx hy
  push_cast at hx hy
  have e : ∀ z, z = ((q : ℝ) + (z * m - q)) / m := fun z => by
    rw [add_sub_cancel, mul_div_cancel_right₀ _ hm.ne']
  conv_lhs => rw [e ((1 - w) * x + w * y)]
  conv_rhs => rw [e x, e y]
  rw [curve_max_uniformTime hp q ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩,
    curve_max_uniformTime hp q ⟨by linarith, by linarith⟩,
    curve_max_uniformTime hp q ⟨by linarith, by linarith⟩]
  module

/-- **The chords of a mesh through all vertices draw the polygon.** -/
theorem range_chordPolygon_comp (hp : IsTimed m p (uniformTime m)) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχm : StrictMono χ) (hχp : ∀ x, χ (x + 1) = χ x + 1) {N : ℕ}
    (hN : N ≠ 0) (hcorner : ∀ j : ℤ, ∃ k : ℤ, χ (k / N) = j / m) :
    range (chordPolygon N fun t => curve m p (uniformTime m) (max · 0) (χ t)) = pointSet m p := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hp.pos
  have hN' : (0 : ℝ) < N := by positivity
  set γ := curve m p (uniformTime m) (max · 0)
  rw [← range_curve_max_uniformTime hp]
  -- a piece of the mesh is on one edge
  have hedge : ∀ k : ℤ, ∀ a ∈ Icc (0 : ℝ) 1, chordPolygon N (fun t => γ (χ t)) ((k + a) / N) =
      γ ((1 - a) * χ (k / N) + a * χ ((k + 1) / N)) := fun k a ha => by
    set q := ⌊χ (k / N) * m⌋
    have h0 : (q : ℝ) ≤ χ (k / N) * m := Int.floor_le _
    have h1 : χ (k / N) * m < q + 1 := Int.lt_floor_add_one _
    have hlt : χ ((k : ℝ) / N) < χ ((k + 1) / N) := hχm (by gcongr; linarith)
    have hle : χ ((k + 1) / N) ≤ ((q + 1 : ℤ) : ℝ) / m := not_lt.1 fun h => by
      obtain ⟨l, hl⟩ := hcorner (q + 1)
      rw [← hl] at h
      have h2 : (l : ℝ) / N < (k + 1) / N := hχm.lt_iff_lt.1 h
      have h3 : (k : ℝ) / N < l / N := hχm.lt_iff_lt.1 (by
        rw [hl, lt_div_iff₀ hm]; push_cast; exact h1)
      rw [div_lt_div_iff_of_pos_right hN'] at h2 h3
      have h4 : l < k + 1 := by exact_mod_cast h2
      have h5 : k < l := by exact_mod_cast h3
      omega
    have hcomb := curve_max_combination hp q (x := χ (k / N)) (y := χ ((k + 1) / N)) ?_ ?_ ha
    · rw [chordPolygon_eq hN _ k ha]
      exact hcomb.symm
    · exact ⟨(div_le_iff₀ hm).2 h0, (le_div_iff₀ hm).2 (by push_cast; linarith)⟩
    · exact ⟨((div_le_iff₀ hm).2 h0).trans hlt.le, hle⟩
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    have hs : s = ((⌊(N : ℝ) * s⌋ : ℝ) + Int.fract ((N : ℝ) * s)) / N := by
      rw [Int.floor_add_fract, mul_div_cancel_left₀ _ hN'.ne']
    rw [hs, hedge _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    exact mem_range_self _
  · rintro _ ⟨y, rfl⟩
    have hint : ∀ (x : ℝ) (j : ℤ), χ (x + j) = χ x + j := fun x j => by
      have := (show Periodic (fun x => χ x - x) 1 from fun x => by simp only [hχp]; ring).int_mul
        j x
      simp only [mul_one] at this
      linarith
    obtain ⟨t, ht⟩ : y ∈ range χ := intermediate_value_univ _ _ hχ
      (show y ∈ Icc (χ (⌊y - χ 0⌋ : ℝ)) (χ ((⌊y - χ 0⌋ + 1 : ℤ) : ℝ)) by
        constructor
        · rw [← zero_add (⌊y - χ 0⌋ : ℝ), hint]
          linarith [Int.floor_le (y - χ 0)]
        · rw [← zero_add (((⌊y - χ 0⌋ + 1 : ℤ)) : ℝ), hint]
          push_cast
          linarith [Int.lt_floor_add_one (y - χ 0)])
    set k := ⌊(N : ℝ) * t⌋
    have h0 : χ ((k : ℝ) / N) ≤ y := ht ▸ hχm.monotone (by
      rw [div_le_iff₀ hN']; linarith [Int.floor_le ((N : ℝ) * t)])
    have h1 : y ≤ χ (((k : ℝ) + 1) / N) := ht ▸ hχm.monotone (by
      rw [le_div_iff₀ hN']; linarith [Int.lt_floor_add_one ((N : ℝ) * t)])
    have hlt : χ ((k : ℝ) / N) < χ ((k + 1) / N) := hχm (by gcongr; linarith)
    set a := (y - χ (k / N)) / (χ ((k + 1) / N) - χ (k / N))
    have ha : a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨((k : ℝ) + a) / N, ?_⟩
    rw [hedge k a ha]
    congr 1
    have : a * (χ ((k + 1) / N) - χ (k / N)) = y - χ (k / N) :=
      div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
    linarith

end Canon.Polygon
