import Canon.Other.Proofs.Lemmas.Knot.Polygon.NodePolygon

/-!
# Arcs between nodes

Two families of disjoint simple closed curves with one image that agree at the nodes of a mesh of
more than two steps run along the same arcs between nodes. Along a mesh that holds all vertices
of a polygon these arcs are segments.

## Main results

* `Canon.image_Icc_eq_of_nodes`: the arcs between nodes.
* `Canon.Polygon.curve_image_Icc_eq_segment`: the segments of a mesh through the vertices.
-/

noncomputable section

open Set Function

namespace Canon

variable {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X] {c d : ι → ℝ → X} {N : ℕ}

/-- One step of the first family lies in the same step of the second. -/
private theorem image_step_subset (hc : ∀ i, Continuous (c i)) (hd : ∀ i, Continuous (d i))
    (hdp : ∀ i, Periodic (d i) 1)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ m : ℤ, t = s + m)
    (hdinj : ∀ i j s t, d i s = d j t → i = j ∧ ∃ m : ℤ, t = s + m)
    (himage : ⋃ i, range (c i) ⊆ ⋃ i, range (d i)) (hN : 2 < N)
    (hnode : ∀ i (k : ℤ), c i (k / N) = d i (k / N)) (i : ι) (k : ℤ) :
    c i '' Icc ((k : ℝ) / N) ((k + 1) / N) ⊆ d i '' Icc ((k : ℝ) / N) ((k + 1) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlt : ∀ l : ℤ, (l : ℝ) / N < (l + 1) / N := fun l => by gcongr; linarith
  set U : ι × Fin N → Set X := fun z =>
    d z.1 '' Icc (((z.2 : ℕ) : ℤ) / N : ℝ) ((((z.2 : ℕ) : ℤ) + 1) / N) with hU
  have hclosed : ∀ z, IsClosed (U z) := fun z => (isCompact_Icc.image (hd _)).isClosed
  -- every point of the second family is on a step
  have hstep : ∀ j t, ∃ l : Fin N, d j t ∈ U (j, l) := fun j t => by
    have h0 := Int.fract_nonneg t
    have hl : ⌊(N : ℝ) * Int.fract t⌋ < N := Int.floor_lt.2 (by
      push_cast; nlinarith [Int.fract_lt_one t])
    have hl0 : 0 ≤ ⌊(N : ℝ) * Int.fract t⌋ := Int.floor_nonneg.2 (by positivity)
    refine ⟨⟨⌊(N : ℝ) * Int.fract t⌋.toNat, by omega⟩, Int.fract t, ?_, ?_⟩
    · simp only [Int.toNat_of_nonneg hl0, mem_Icc, div_le_iff₀ hN', le_div_iff₀ hN']
      exact ⟨by linarith [Int.floor_le ((N : ℝ) * Int.fract t)],
        by linarith [Int.lt_floor_add_one ((N : ℝ) * Int.fract t)]⟩
    · show d j (Int.fract t) = d j t
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
      exact (hdp j).sub_int_mul_eq _
  -- an inner time of a step is no node
  have hinner : ∀ (l n : ℤ) (s : ℝ), s ∈ Ioo ((l : ℝ) / N) ((l + 1) / N) → s ≠ n / N := by
    rintro l n _ ⟨h0, h1⟩ rfl
    rw [div_lt_div_iff_of_pos_right hN'] at h0 h1
    have h0' : l < n := by exact_mod_cast h0
    have h1' : n < l + 1 := by exact_mod_cast h1
    omega
  set A := c i '' Ioo ((k : ℝ) / N) ((k + 1) / N)
  -- only inner times of the steps give inner points
  have hmem : ∀ z, ∀ x ∈ A, x ∈ U z →
      ∃ t ∈ Ioo (((z.2 : ℕ) : ℤ) / N : ℝ) ((((z.2 : ℕ) : ℤ) + 1) / N), d z.1 t = x := by
    rintro z _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have hne : ∀ n : ℤ, t ≠ n / N := by
      rintro n rfl
      obtain ⟨-, m, hm⟩ := hcinj _ _ _ _ ((hnode z.1 n).trans e)
      refine hinner k (n + m * N) s hs ?_
      rw [hm]
      push_cast
      field_simp
    refine ⟨t, ⟨ht.1.lt_of_ne (Ne.symm (hne _)), ht.2.lt_of_ne ?_⟩, e⟩
    simpa using hne (((z.2 : ℕ) : ℤ) + 1)
  -- so no inner point is on two steps
  have huniq : ∀ z z', ∀ x ∈ A, x ∈ U z → x ∈ U z' → z = z' := by
    intro z z' x hx hz hz'
    obtain ⟨t, ht, e⟩ := hmem z x hx hz
    obtain ⟨t', ht', e'⟩ := hmem z' x hx hz'
    obtain ⟨hj, m, hm⟩ := hdinj _ _ _ _ (e.trans e'.symm)
    simp only [mem_Ioo, div_lt_iff₀ hN', lt_div_iff₀ hN'] at ht ht'
    rw [hm] at ht'
    push_cast at ht ht'
    have h1 : ((z.2 : ℕ) : ℤ) < (z'.2 : ℕ) + 1 - m * N := by
      have : (((z.2 : ℕ) : ℤ) : ℝ) < (((z'.2 : ℕ) : ℤ) + 1 - m * N : ℤ) := by
        push_cast; nlinarith
      exact_mod_cast this
    have h2 : ((z'.2 : ℕ) : ℤ) - m * N < (z.2 : ℕ) + 1 := by
      have : ((((z'.2 : ℕ) : ℤ) - m * N : ℤ) : ℝ) < (((z.2 : ℕ) : ℤ) + 1 : ℤ) := by
        push_cast; nlinarith
      exact_mod_cast this
    have hm0 : m = 0 := by
      have := z.2.isLt
      have := z'.2.isLt
      rcases lt_trichotomy m 0 with hneg | h | hpos
      · nlinarith
      · exact h
      · nlinarith
    subst hm0
    exact Prod.ext hj (Fin.ext (by omega))
  have hA : A ⊆ ⋃ z, U z := by
    rintro _ ⟨s, -, rfl⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 (himage (mem_iUnion.2 ⟨i, s, rfl⟩))
    obtain ⟨l, hl⟩ := hstep j t
    exact mem_iUnion.2 ⟨(j, l), ht ▸ hl⟩
  obtain ⟨x, hx⟩ : A.Nonempty := (nonempty_Ioo.2 (hlt k)).image _
  obtain ⟨z, hz⟩ := mem_iUnion.1 (hA hx)
  -- the inner points are on one step
  have hAz : A ⊆ U z := by
    intro y hy
    by_contra hy'
    obtain ⟨w, hw, hwz, z', hz'⟩ : ∃ w ∈ A, w ∈ U z ∧ ∃ z' : {z' // z' ≠ z}, w ∈ U z'.1 := by
      have h := isPreconnected_closed_iff.1
        (isPreconnected_Ioo.image (c i) (hc i).continuousOn) (U z)
        (⋃ z' : {z' // z' ≠ z}, U z'.1) (hclosed z)
        (isClosed_iUnion_of_finite fun z' => hclosed z'.1)
        (fun v hv => ?_) ⟨x, hx, hz⟩ ⟨y, hy, ?_⟩
      · obtain ⟨w, hw, hwz, hw'⟩ := h
        exact ⟨w, hw, hwz, mem_iUnion.1 hw'⟩
      · by_cases hv' : v ∈ U z
        · exact .inl hv'
        · obtain ⟨z', hz'⟩ := mem_iUnion.1 (hA hv)
          exact .inr (mem_iUnion.2 ⟨⟨z', fun e => hv' (e ▸ hz')⟩, hz'⟩)
      · obtain ⟨z', hz'⟩ := mem_iUnion.1 (hA hy)
        exact mem_iUnion.2 ⟨⟨z', fun e => hy' (e ▸ hz')⟩, hz'⟩
    exact z'.2 (huniq _ _ w hw hz' hwz)
  have hcl : c i '' Icc ((k : ℝ) / N) ((k + 1) / N) ⊆ U z := by
    rw [← closure_Ioo (hlt k).ne]
    exact (image_closure_subset_closure_image (hc i)).trans (closure_minimal hAz (hclosed z))
  -- the ends of the step are the ends of that one
  have hend : ∀ n : ℤ, c i (n / N) ∈ U z → z.1 = i ∧
      ∃ m : ℤ, n = (z.2 : ℕ) + m * N ∨ n = (z.2 : ℕ) + 1 + m * N := by
    rintro n ⟨t, ht, e⟩
    obtain ⟨hj, m, hm⟩ := hdinj _ _ _ _ (e.trans (hnode i n))
    refine ⟨hj, m, ?_⟩
    simp only [mem_Icc, div_le_iff₀ hN', le_div_iff₀ hN'] at ht
    rw [show t = (n : ℝ) / N - m by linarith] at ht
    rw [sub_mul, div_mul_cancel₀ _ hN'.ne'] at ht
    obtain ⟨h0, h1⟩ := ht
    have h0' : ((z.2 : ℕ) : ℤ) ≤ n - m * N := by exact_mod_cast h0
    have h1' : n - m * N ≤ (z.2 : ℕ) + 1 := by exact_mod_cast h1
    omega
  obtain ⟨hzi, m, hm⟩ := hend k (hcl ⟨_, left_mem_Icc.2 (hlt k).le, rfl⟩)
  obtain ⟨-, m', hm'⟩ := hend (k + 1)
    (by push_cast; exact hcl ⟨_, right_mem_Icc.2 (hlt k).le, rfl⟩)
  have hk : k = (z.2 : ℕ) + m * N := by
    rcases hm with h | h
    · exact h
    · rcases lt_trichotomy m' m with hlt' | rfl | hlt'
      · have : (m' + 1) * (N : ℤ) ≤ m * N := mul_le_mul_of_nonneg_right hlt' (by positivity)
        rcases hm' with h' | h' <;> nlinarith
      · omega
      · have : (m + 1) * (N : ℤ) ≤ m' * N := mul_le_mul_of_nonneg_right hlt' (by positivity)
        rcases hm' with h' | h' <;> nlinarith
  refine hcl.trans ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t + m, ?_, ?_⟩
  · simp only [mem_Icc, div_le_iff₀ hN', le_div_iff₀ hN'] at ht ⊢
    rw [hk]
    push_cast at ht ⊢
    constructor <;> nlinarith
  · rw [hzi]
    simpa using (hdp i).int_mul m t

/-- **The arcs between nodes.** Two families of disjoint simple closed curves with one image that
agree at the nodes of a mesh of more than two steps agree on the arcs between nodes. -/
theorem image_Icc_eq_of_nodes (hc : ∀ i, Continuous (c i)) (hd : ∀ i, Continuous (d i))
    (hcp : ∀ i, Periodic (c i) 1) (hdp : ∀ i, Periodic (d i) 1)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ m : ℤ, t = s + m)
    (hdinj : ∀ i j s t, d i s = d j t → i = j ∧ ∃ m : ℤ, t = s + m)
    (himage : ⋃ i, range (c i) = ⋃ i, range (d i)) (hN : 2 < N)
    (hnode : ∀ i (k : ℤ), c i (k / N) = d i (k / N)) (i : ι) {a b : ℤ} (hab : a ≤ b) :
    c i '' Icc ((a : ℝ) / N) (b / N) = d i '' Icc ((a : ℝ) / N) (b / N) := by
  have hstep : ∀ k : ℤ,
      c i '' Icc ((k : ℝ) / N) ((k + 1) / N) = d i '' Icc ((k : ℝ) / N) ((k + 1) / N) := fun k =>
    (image_step_subset hc hd hdp hcinj hdinj himage.subset hN hnode i k).antisymm
      (image_step_subset hd hc hcp hdinj hcinj himage.symm.subset hN
        (fun i k => (hnode i k).symm) i k)
  induction b, hab using Int.leInduction with
  | base => simp [hnode i a]
  | succ b hab ih =>
    push_cast
    rw [← Icc_union_Icc_eq_Icc (b := (b : ℝ) / N) (by gcongr) (by gcongr; linarith), image_union,
      image_union, ih, hstep b]

namespace Polygon

/-- **The segments of a mesh through the vertices**: a step of such a mesh is one segment. -/
theorem curve_image_Icc_eq_segment {m : ℕ} {p : ℕ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsTimed m p (uniformTime m)) {χ : ℝ → ℝ} (hχm : StrictMono χ) {N : ℕ}
    (hN : N ≠ 0) (hcorner : ∀ j : ℤ, ∃ k : ℤ, χ (k / N) = j / m) (k : ℤ) :
    curve m p (uniformTime m) (max · 0) '' Icc (χ (k / N)) (χ ((k + 1) / N)) =
      segment ℝ (curve m p (uniformTime m) (max · 0) (χ (k / N)))
        (curve m p (uniformTime m) (max · 0) (χ ((k + 1) / N))) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hp.pos
  have hN' : (0 : ℝ) < N := by positivity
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
  have hx : χ (k / N) ∈ Icc ((q : ℝ) / m) ((q + 1 : ℤ) / m) :=
    ⟨(div_le_iff₀ hm).2 h0, (le_div_iff₀ hm).2 (by push_cast; linarith)⟩
  have hy : χ ((k + 1) / N) ∈ Icc ((q : ℝ) / m) ((q + 1 : ℤ) / m) :=
    ⟨hx.1.trans hlt.le, hle⟩
  rw [segment_eq_image, ← segment_eq_Icc hlt.le, segment_eq_image, image_image]
  exact image_congr fun w hw => by
    simpa [smul_eq_mul] using curve_max_combination hp q hx hy hw

end Polygon

end Canon
