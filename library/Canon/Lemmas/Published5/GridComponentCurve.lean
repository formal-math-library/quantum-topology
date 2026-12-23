/-
First properties of the closed curve along a component of a planar grid diagram.
-/
import Canon.Lemmas.Grid.GridCurve
import Canon.Published5.GridComponentCurve

/-!
# The closed curve along a component of a grid diagram: first properties

The curve `Published5.GridDiagram.componentCurve` is the library's standard curve
`Grid.Diagram.gridCurve`, run with period one in place of `2π`.  So everything that is known of
the latter holds for it.

## Main results

* `Published5.GridDiagram.corner_even`, `Published5.GridDiagram.corner_odd`: the corners.
* `Published5.GridDiagram.componentCurve_of_even`, `Published5.GridDiagram.componentCurve_of_odd`:
  the curve along a vertical and along a horizontal segment.
* `Published5.GridDiagram.componentCurve_eq_gridCurve`: the comparison with the standard curve.
* `Published5.GridDiagram.isGridCurve_componentCurve`: the curve is in grid position.
* `Published5.GridDiagram.componentCurve_exchange`: exchanging the two kinds of decorations
  reverses the curve.
-/

open scoped Manifold ContDiff

namespace Published5

namespace GridDiagram

variable {n : ℕ}

/-- The corner of even number `2q` is the centre of the square of the `X` in the `q`-th column
after `i`. -/
theorem corner_even (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    corner G i (2 * q) =
      ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2, ((G.X ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2) := by
  have h1 : (2 * q) / 2 = q := by omega
  simp only [corner, h1, even_two_mul, if_true]

/-- The corner of odd number `2q + 1` is the centre of the square of the `O` in the `q`-th column
after `i`. -/
theorem corner_odd (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    corner G i (2 * q + 1) =
      ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2, ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2) := by
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : ¬ Even (2 * q + 1) := Int.not_even_iff_odd.2 ⟨q, rfl⟩
  simp only [corner, h1, h2, if_false]

/-- The corner of number `2q + 2` lies in the row of the `O` in the `q`-th column after `i`. -/
theorem corner_odd_add_one (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    corner G i (2 * q + 1 + 1) =
      ((((G.next ^ (q + 1)) i : ℕ) : ℝ) + 1 / 2, ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2) := by
  rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, corner_even, Grid.Diagram.X_zpow,
    add_sub_cancel_right]

/-- The curve along the vertical segment of the `q`-th column after `i`. -/
theorem componentCurve_of_even (G : Grid.Diagram n) (i : Fin n) (q : ℤ) {t : ℝ}
    (h : ⌊2 * (Function.minimalPeriod G.next i : ℝ) * t⌋ = 2 * q) :
    componentCurve G i t =
      !₂[(((G.next ^ q) i : ℕ) : ℝ) + 1 / 2,
        AffineMap.lineMap (((G.X ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2)
          (((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2)
          (Real.smoothTransition (2 * Function.minimalPeriod G.next i * t - 2 * q)),
        Real.sin (Real.pi * (2 * Function.minimalPeriod G.next i * t))] := by
  have hf : Int.fract (2 * (Function.minimalPeriod G.next i : ℝ) * t) =
      2 * Function.minimalPeriod G.next i * t - 2 * q := by
    rw [Int.fract, h]
    push_cast
    rfl
  simp only [componentCurve, h, hf, corner_even, corner_odd, AffineMap.lineMap_apply_module',
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    sub_self, smul_zero, zero_add]

/-- The curve along the horizontal segment from the `q`-th column after `i` to the next one. -/
theorem componentCurve_of_odd (G : Grid.Diagram n) (i : Fin n) (q : ℤ) {t : ℝ}
    (h : ⌊2 * (Function.minimalPeriod G.next i : ℝ) * t⌋ = 2 * q + 1) :
    componentCurve G i t =
      !₂[AffineMap.lineMap ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2)
          ((((G.next ^ (q + 1)) i : ℕ) : ℝ) + 1 / 2)
          (Real.smoothTransition (2 * Function.minimalPeriod G.next i * t - 2 * q - 1)),
        ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2,
        Real.sin (Real.pi * (2 * Function.minimalPeriod G.next i * t))] := by
  have hf : Int.fract (2 * (Function.minimalPeriod G.next i : ℝ) * t) =
      2 * Function.minimalPeriod G.next i * t - 2 * q - 1 := by
    rw [Int.fract, h]
    push_cast
    ring
  simp only [componentCurve, h, hf, corner_odd, corner_odd_add_one,
    AffineMap.lineMap_apply_module', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, sub_self, smul_zero, zero_add]

/-- **The curve along a component is the standard curve of the library**, run with period one in
place of `2π`. -/
theorem componentCurve_eq_gridCurve (G : Grid.Diagram n) (i : Fin n) (t : ℝ) :
    componentCurve G i t = G.gridCurve i (2 * Real.pi * t) := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)).ne'
  have hs : 2 * Real.pi * t / (Real.pi / Function.minimalPeriod G.next i) =
      2 * Function.minimalPeriod G.next i * t := by
    field_simp
  have hz : Function.minimalPeriod G.next i * (2 * Real.pi * t) =
      Real.pi * (2 * Function.minimalPeriod G.next i * t) := by
    ring
  rw [Grid.Diagram.gridCurve, hs, hz]
  have h1 := Int.floor_le (2 * (Function.minimalPeriod G.next i : ℝ) * t)
  have h2 := Int.lt_floor_add_one (2 * (Function.minimalPeriod G.next i : ℝ) * t)
  rcases Int.even_or_odd' ⌊2 * (Function.minimalPeriod G.next i : ℝ) * t⌋ with ⟨q, hq | hq⟩
  · rw [componentCurve_of_even G i q hq]
    rw [hq] at h1 h2
    push_cast at h1 h2
    rw [Real.stair_of_mem_Icc _ h1 h2.le,
      Real.stair_eq _ (q := q) (by linarith) (by linarith), Grid.Diagram.X_zpow G (q + 1),
      add_sub_cancel_right, AffineMap.lineMap_apply_ring', add_comm (1 / 2 : ℝ)]
    congr 3
    ring_nf
  · rw [componentCurve_of_odd G i q hq]
    rw [hq] at h1 h2
    push_cast at h1 h2
    rw [Real.stair_eq _ (q := q) (by linarith) (by linarith),
      Real.stair_of_mem_Icc _ (q := q + 1) (by push_cast; linarith) (by push_cast; linarith),
      Grid.Diagram.X_zpow G (q + 1), add_sub_cancel_right, AffineMap.lineMap_apply_ring',
      add_comm (1 / 2 : ℝ) ((G.O ((G.next ^ q) i) : ℕ) : ℝ)]
    congr 2
    ring_nf

/-- The curve along a component, its period stretched to `2π`, is in grid position. -/
theorem isGridCurve_componentCurve (G : Grid.Diagram n) (i : Fin n) :
    G.IsGridCurve i fun s => componentCurve G i (s / (2 * Real.pi)) := by
  have h : (fun s => componentCurve G i (s / (2 * Real.pi))) = G.gridCurve i := by
    funext s
    rw [componentCurve_eq_gridCurve, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [h]
  exact G.isGridCurve_gridCurve i

/-- The period of a point under the inverse of a permutation divides its period under the
permutation. -/
theorem minimalPeriod_inv_dvd (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Function.minimalPeriod (σ⁻¹ : Equiv.Perm (Fin n)) i ∣ Function.minimalPeriod σ i := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  have h := Function.isPeriodicPt_minimalPeriod σ i
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h ⊢
  rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, h]

/-- Exchanging the two kinds of decorations reverses the order of the corners. -/
theorem corner_exchange {G G' : Grid.Diagram n} (hO : G'.O = G.X) (hX : G'.X = G.O)
    (i : Fin n) (m : ℤ) : corner G' i m = corner G i (1 - m) := by
  have hnext : G'.next = G.next⁻¹ := by
    rw [Grid.Diagram.next, Grid.Diagram.next, hO, hX, mul_inv_rev, inv_inv]
  rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [corner_even, show 1 - 2 * q = 2 * (-q) + 1 by ring, corner_odd, hnext, hX, inv_zpow']
  · rw [corner_odd, show 1 - (2 * q + 1) = 2 * (-q) by ring, corner_even, hnext, hO, inv_zpow']

/-- Exchanging the two kinds of decorations reverses the orientation: the curve of the new diagram
starts at the old `O` of column `i` and is the old curve run backwards. -/
theorem componentCurve_exchange {G G' : Grid.Diagram n} (hO : G'.O = G.X) (hX : G'.X = G.O)
    (i : Fin n) (t : ℝ) :
    componentCurve G' i t =
      componentCurve G i (1 / (2 * Function.minimalPeriod G.next i) - t) := by
  have hnext : G'.next = G.next⁻¹ := by
    rw [Grid.Diagram.next, Grid.Diagram.next, hO, hX, mul_inv_rev, inv_inv]
  have hperiod : Function.minimalPeriod G'.next i = Function.minimalPeriod G.next i := by
    rw [hnext]
    refine Nat.dvd_antisymm (minimalPeriod_inv_dvd _ i) ?_
    have h := minimalPeriod_inv_dvd G.next⁻¹ i
    rwa [inv_inv] at h
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Grid.Diagram.minimalPeriod_pos G.next i)).ne'
  have hs : 2 * (Function.minimalPeriod G.next i : ℝ) *
      (1 / (2 * Function.minimalPeriod G.next i) - t) =
      1 - 2 * Function.minimalPeriod G.next i * t := by
    field_simp
  simp only [componentCurve, hperiod, hs, corner_exchange hO hX]
  set s := 2 * (Function.minimalPeriod G.next i : ℝ) * t
  have hsin : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [hsin]
  have hP : AffineMap.lineMap (corner G i (1 - ⌊s⌋)) (corner G i (1 - (⌊s⌋ + 1)))
      (Real.smoothTransition (Int.fract s)) =
      AffineMap.lineMap (corner G i ⌊1 - s⌋) (corner G i (⌊1 - s⌋ + 1))
        (Real.smoothTransition (Int.fract (1 - s))) := by
    rcases eq_or_ne (Int.fract s) 0 with h0 | h0
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, s = m := ⟨⌊s⌋, by
        have := Int.floor_add_fract s
        linarith⟩
      have h1 : (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) := by push_cast; rfl
      rw [hm, h1, Int.floor_intCast, Int.floor_intCast, Int.fract_intCast, Int.fract_intCast,
        Real.smoothTransition.zero, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero]
    · have h1 : ⌊1 - s⌋ = -⌊s⌋ := by
        rw [Int.floor_eq_iff]
        have h2 := Int.floor_add_fract s
        have h3 := Int.fract_lt_one s
        have h4 := lt_of_le_of_ne (Int.fract_nonneg s) h0.symm
        push_cast
        constructor <;> linarith
      have h2 : Int.fract (1 - s) = 1 - Int.fract s := by
        rw [Int.fract, h1, Int.fract]
        push_cast
        ring
      rw [h1, h2, Real.smoothTransition_one_sub, AffineMap.lineMap_apply_one_sub]
      congr 3 <;> ring
  rw [hP]

end GridDiagram

end Published5
