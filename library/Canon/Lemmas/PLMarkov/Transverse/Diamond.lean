/-
The transverse Markov theorem for polygonal links: steps on two different edges.
-/
import Canon.Lemmas.PLMarkov.Transverse.Resolution

/-!
# Transverse sawteeth on two unshaded edges

Two unshaded negative edges of an admissible link carry transverse sawteeth that may be built in
either order: the cells are short, the levels of the two sawteeth have different heights, and the
apexes are close to the axis, so that teeth on different edges meet only in their bases.

* `PolyLink.exists_tStep_diamond`: two steps on different edges that commute.
-/

open Filter Set Topology

namespace PolyLink

variable {n : ℕ}

/-- **Two unshaded negative edges carry transverse sawteeth that commute.** -/
theorem exists_tStep_diamond {Q : PolyLink n} (hQ : Q.Admissible) {i j : Fin n}
    {A B A' B' : R3} {l l' : List R3} (hrot : (Q i).IsRotated (A :: B :: l))
    (hrot' : (Q j).IsRotated (A' :: B' :: l')) (hAB : cross2 A B < 0) (hAB' : cross2 A' B' < 0)
    (hun : Q.Unshaded (A, B)) (hun' : Q.Unshaded (A', B')) (hne : (A, B) ≠ (A', B')) :
    ∃ ts D ts' D', IsTransSawtooth Q A B ts D ∧ IsTransSawtooth Q A' B' ts' D' ∧
      ∃ P P', TStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) P ∧
        TStep (Function.update Q j (A' :: (sawInner A' B' ts' D' ++ B' :: l'))) P' ∧ P.Rot P' := by
  classical
  have hU : (A, B) ∈ Q.negEdges := ⟨mem_edges_of_isRotated hrot, hAB⟩
  have hU' : (A', B') ∈ Q.negEdges := ⟨mem_edges_of_isRotated hrot', hAB'⟩
  have hI : 0 < Knot.contactIncrement A B := hQ.transverse _ hU.1
  have hI' : 0 < Knot.contactIncrement A' B' := hQ.transverse _ hU'.1
  have hz' : A' 2 < B' 2 := hQ.transverse.height_lt hU'
  obtain ⟨w₁, hw₁, hfree₁⟩ :=
    exists_width hQ.embedded hQ.transverse hQ.axisGeneric hU hun
  obtain ⟨w₂, hw₂, hfree₂⟩ :=
    exists_width hQ.embedded hQ.transverse hQ.axisGeneric hU' hun'
  obtain ⟨w₃, hw₃, hpair⟩ := exists_width_pair hQ.embedded hQ.transverse hU hU' hne
    (hun _ hU') (hun' _ hU)
  obtain ⟨L, hsort, hmem, -, hcell⟩ := exists_clear_subdivision hQ.transverse hQ.axisGeneric
    hU hun (lt_min hw₁ hw₃) ∅ (by simp)
  obtain ⟨L', hsort', hmem', -, hcell'⟩ := exists_clear_subdivision hQ.transverse hQ.axisGeneric
    hU' hun' (lt_min hw₂ hw₃) ∅ (by simp)
  have hspec := cells_spec hsort hmem zero_lt_one
  have hspec' := cells_spec hsort' hmem' zero_lt_one
  -- the levels on the second edge avoid the heights of the levels on the first
  set lev : ℝ × ℝ → ℝ := fun c => (c.1 + c.2) / 2 with hlevdef
  have hlev : ∀ c ∈ cells 0 L, lev c ∈ Ioo c.1 c.2 := fun c hc =>
    ⟨left_lt_add_div_two.2 (hspec c hc).2.1, add_div_two_lt_right.2 (hspec c hc).2.1⟩
  set avoid : Finset ℝ := (cells 0 L).toFinset.image fun c =>
    ((AffineMap.lineMap A B (lev c) : R3) 2 - A' 2) / (B' 2 - A' 2) with havoid
  have hex : ∀ c : ℝ × ℝ, ∃ r : ℝ, c.1 < c.2 → r ∈ Ioo c.1 c.2 ∧ r ∉ avoid := fun c => by
    by_cases hc : c.1 < c.2
    · obtain ⟨r, hr, hr'⟩ := (Ioo_infinite hc).exists_notMem_finset avoid
      exact ⟨r, fun _ => ⟨hr, hr'⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose lev' hlev' using hex
  have hne_height : ∀ c ∈ cells 0 L, ∀ c' ∈ cells 0 L',
      (AffineMap.lineMap A B (lev c) : R3) 2 ≠ (AffineMap.lineMap A' B' (lev' c') : R3) 2 := by
    intro c hc c' hc' heq
    refine (hlev' c' (hspec' c' hc').2.1).2 (Finset.mem_image.2 ⟨c, List.mem_toFinset.2 hc, ?_⟩)
    rw [heq, lineMap_height, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hz').ne']
  have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c ∈ {c | c ∈ cells 0 L}, ∀ x ∈ triangle
      (AffineMap.lineMap A B c.1) (AffineMap.lineMap A B c.2)
      (apexAt η (AffineMap.lineMap A B (lev c))), x ∈ Q.carrier →
      x ∈ segment ℝ (AffineMap.lineMap A B c.1 : R3) (AffineMap.lineMap A B c.2) :=
    (eventually_all_finite (cells 0 L).finite_toSet).2 fun c hc =>
      (hfree₁ c.1 c.2 (hspec c hc).1 (hspec c hc).2.1 (hspec c hc).2.2.1
        ((hcell c hc).1.trans_le (min_le_left _ _)) (hcell c hc).2 _ _ (hlev c hc).1 le_rfl
        (hlev c hc).2).mono fun η hη => hη _ (right_mem_Icc.2 le_rfl)
  have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c ∈ {c | c ∈ cells 0 L'}, ∀ x ∈ triangle
      (AffineMap.lineMap A' B' c.1) (AffineMap.lineMap A' B' c.2)
      (apexAt η (AffineMap.lineMap A' B' (lev' c))), x ∈ Q.carrier →
      x ∈ segment ℝ (AffineMap.lineMap A' B' c.1 : R3) (AffineMap.lineMap A' B' c.2) :=
    (eventually_all_finite (cells 0 L').finite_toSet).2 fun c hc =>
      have hl := (hlev' c (hspec' c hc).2.1).1
      (hfree₂ c.1 c.2 (hspec' c hc).1 (hspec' c hc).2.1 (hspec' c hc).2.2.1
        ((hcell' c hc).1.trans_le (min_le_left _ _)) (hcell' c hc).2 _ _ hl.1 le_rfl
        hl.2).mono fun η hη => hη _ (right_mem_Icc.2 le_rfl)
  have hev₃ : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c ∈ {c | c ∈ cells 0 L}, ∀ c' ∈ {c | c ∈ cells 0 L'},
      ∀ x ∈ triangle (AffineMap.lineMap A B c.1) (AffineMap.lineMap A B c.2)
        (apexAt η (AffineMap.lineMap A B (lev c))),
      x ∈ triangle (AffineMap.lineMap A' B' c'.1) (AffineMap.lineMap A' B' c'.2)
        (apexAt η (AffineMap.lineMap A' B' (lev' c'))) →
      x ∈ segment ℝ (AffineMap.lineMap A B c.1 : R3) (AffineMap.lineMap A B c.2) ∧
        x ∈ segment ℝ (AffineMap.lineMap A' B' c'.1 : R3) (AffineMap.lineMap A' B' c'.2) := by
    refine (eventually_all_finite (cells 0 L).finite_toSet).2 fun c hc =>
      (eventually_all_finite (cells 0 L').finite_toSet).2 fun c' hc' => ?_
    have hl := (hlev' c' (hspec' c' hc').2.1).1
    exact (hpair c.1 c.2 c'.1 c'.2 (hspec c hc).1 (hspec c hc).2.1 (hspec c hc).2.2.1
      ((hcell c hc).1.trans_le (min_le_right _ _)) (hspec' c' hc').1 (hspec' c' hc').2.1
      (hspec' c' hc').2.2.1 ((hcell' c' hc').1.trans_le (min_le_right _ _))
      (lev c) (lev c) (lev' c') (lev' c') (hlev c hc).1 (hlev c hc).2 hl.1 hl.2
      fun ℓ hℓ ℓ' hℓ' => by
        rw [le_antisymm hℓ.2 hℓ.1, le_antisymm hℓ'.2 hℓ'.1]
        exact hne_height c hc c' hc').mono fun η hη =>
      hη _ (right_mem_Icc.2 le_rfl) _ (right_mem_Icc.2 le_rfl)
  obtain ⟨η, ⟨⟨hη₁, hη₂⟩, hη₃⟩, hη⟩ :=
    (((hev₁.and hev₂).and hev₃).and self_mem_nhdsWithin).exists
  obtain ⟨ts, D, hs, -, hteeth⟩ := exists_isTransSawtooth_cells hI hAB hη hsort hmem hlev hη₁
  obtain ⟨ts', D', hs', -, hteeth'⟩ := exists_isTransSawtooth_cells hI' hAB' hη hsort' hmem'
    (fun c hc => (hlev' c (hspec' c hc).2.1).1) hη₂
  refine ⟨ts, D, ts', D', hs, hs',
    hs.tStep_comm hQ.embedded hrot hAB hun hs' hrot' hAB' hun' hne ?_ ?_⟩
  all_goals
    rw [hteeth, hteeth']
    intro T hT U hU x hx hxe
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hU
  · exact (hη₃ c hc c' hc' x hx (hxe.elim (fun h => segment_left_subset_triangle _ _ _ h)
      fun h => segment_right_subset_triangle _ _ _ h)).1
  · exact (hη₃ c hc c' hc' x (hxe.elim (fun h => segment_left_subset_triangle _ _ _ h)
      fun h => segment_right_subset_triangle _ _ _ h) hx).2

end PolyLink
