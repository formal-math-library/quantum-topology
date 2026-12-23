/-
The transverse Markov theorem for polygonal links: free teeth on negative edges.
-/
import Canon.Lemmas.Knot.Transverse.Coincidences
import Canon.Lemmas.PLMarkov.Transverse.Apex

/-!
# Free transverse teeth on the negative edges

Let `A B` be a negative edge of a transverse polygonal link.  If no negative edge shades it, all
but finitely many of its points are clear, and a short cell of the edge without blocked interior
points carries, for every compact range of levels inside the cell, teeth with apexes just beyond
the axis that meet the link in their bases only.

The proof separates at a vertex: the plane `Knot.contactIncrement A · = 0` has the incoming edge
on one side and every tooth over the edge on the other.  An edge disjoint from `A B` either has a
horizontal radial chord from `A B`, and then it misses the limit teeth of all cells that do not
have the foot of the chord inside, or it has none, and then it misses the limit teeth of all
short cells.  Compactness passes from the limit teeth to thin ones.

* `PolyLink.finite_not_clear`: the blocked points of an unshaded negative edge are finitely many.
* `PolyLink.exists_width`: short clear cells carry free teeth.
* `PolyLink.exists_width_pair`: teeth of two negative edges that do not shade each other, with
  short cells and levels at different heights, meet only in their bases.
-/

open Filter Set Topology

namespace PolyLink

variable {n : ℕ} {Q : PolyLink n} {A B A' B' : R3}

/-- The coordinates of a point of a line. -/
private theorem lineMap_coord (A B : R3) (r : ℝ) (k : Fin 3) :
    (AffineMap.lineMap A B r : R3) k = A k + r * (B k - A k) := by
  simp [AffineMap.lineMap_apply_module]
  ring

/-- A point of a segment by its parameter. -/
private theorem lineMap_mem (A B : R3) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap A B r : R3) ∈ segment ℝ A B := by
  rw [segment_eq_image_lineMap]
  exact ⟨r, hr, rfl⟩

/-- A cell of a segment lies in the segment. -/
private theorem cell_subset (A B : R3) {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) :
    segment ℝ (AffineMap.lineMap A B s : R3) (AffineMap.lineMap A B t) ⊆ segment ℝ A B :=
  (convex_segment A B).segment_subset (lineMap_mem A B ⟨h0, by linarith⟩)
    (lineMap_mem A B ⟨by linarith, h1⟩)

/-- The rise of a transverse negative edge exceeds minus its turning. -/
private theorem neg_cross2_lt (h : 0 < Knot.contactIncrement A B) :
    -cross2 A B < B 2 - A 2 := by
  unfold Knot.contactIncrement at h
  linarith

/-- A radial chord from the edge to another point of the link blocks its foot. -/
private theorem not_clear_of_coincides (hAB : cross2 A B ≠ 0) {r σ : ℝ} {x : R3}
    (hσ : σ ∈ Ico (0 : ℝ) 1) (hx : x ∈ Q.carrier)
    (hco : Knot.Coincides (AffineMap.lineMap A B r) x σ) :
    ¬ Q.Clear (AffineMap.lineMap A B r) := by
  intro hcl
  obtain ⟨h2, h0, h1⟩ := hco
  have hne : x ∈ needle (AffineMap.lineMap A B r) := by
    refine mem_segment_iff.2 ⟨1 - σ, by linarith [hσ.2], by linarith [hσ.1], ?_⟩
    ext k
    fin_cases k <;> simp [h0, h1, h2] <;> ring
  have he := hcl x hne hx
  have h1σ : 1 - σ ≠ 0 := by linarith [hσ.2]
  rcases lineMap_off_axis hAB r with h | h
  · rw [he] at h0
    exact h (mul_left_cancel₀ h1σ (by linarith))
  · rw [he] at h1
    exact h (mul_left_cancel₀ h1σ (by linarith))

/-- A blocked point of an unshaded negative edge sees a positive edge. -/
private theorem exists_coincides_of_not_clear (hG : Q.AxisGeneric) (hU : Q.Unshaded (A, B))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h : ¬ Q.Clear (AffineMap.lineMap A B r)) :
    ∃ e ∈ Q.edges, 0 < cross2 e.1 e.2 ∧ ∃ κ : ℝ, ∃ σ ∈ Ico (0 : ℝ) 1,
      Knot.Coincides (AffineMap.lineMap A B r) (AffineMap.lineMap e.1 e.2 κ) σ := by
  simp only [Clear, not_forall] at h
  obtain ⟨x, hxn, ⟨e, he, hxe⟩, hxp⟩ := h
  obtain ⟨u, hu0, hu1, hxu⟩ := mem_segment_iff.1 hxn
  have hco : Knot.Coincides (AffineMap.lineMap A B r) x (1 - u) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hxu] <;> simp <;> ring
  have hσ : 1 - u ∈ Ico (0 : ℝ) 1 := by
    refine ⟨by linarith, ?_⟩
    rcases hu0.eq_or_lt with h0 | h0
    · exact absurd (by rw [hxu, ← h0]; simp) hxp
    · linarith
  have hxe' := hxe
  rw [segment_eq_image_lineMap] at hxe'
  obtain ⟨κ, -, rfl⟩ := hxe'
  refine ⟨e, he, ?_, κ, 1 - u, hσ, hco⟩
  rcases lt_or_gt_of_ne (hG e he) with hneg | hpos
  · exact absurd ⟨r, hr, 1 - u, hσ, _, hxe, hco⟩ (hU e ⟨he, hneg⟩)
  · exact hpos

/-- A negative and a positive transverse line have at most one radial chord. -/
private theorem param_eq_of_coincides {P R : R3} (hc : cross2 A B < 0)
    (hd : 0 < Knot.contactIncrement A B) (hc' : 0 < cross2 P R)
    (hd' : 0 < Knot.contactIncrement P R) {r r₀ κ κ₀ σ σ₀ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hσ₀ : σ₀ ∈ Icc (0 : ℝ) 1)
    (hco : Knot.Coincides (AffineMap.lineMap A B r) (AffineMap.lineMap P R κ) σ)
    (hco₀ : Knot.Coincides (AffineMap.lineMap A B r₀) (AffineMap.lineMap P R κ₀) σ₀) :
    r = r₀ := by
  obtain ⟨hz, hx, hy⟩ := hco
  obtain ⟨hz₀, hx₀, hy₀⟩ := hco₀
  simp only [lineMap_coord] at hz hx hy hz₀ hx₀ hy₀
  have hid := Knot.sub_mul_cross2_eq hx hy hx₀ hy₀
  obtain ⟨-, -, hne⟩ := Knot.coincidence_bracket_ne (dU := B 2 - A 2) (dX := R 2 - P 2) hc
    (neg_cross2_lt hd) hσ hσ₀ (neg_cross2_lt hd') hc'.ne' fun h => absurd h (not_lt.2 hc'.le)
  have h0 : (r - r₀) * ((B 2 - A 2) * cross2 P R - σ * σ₀ * cross2 A B * (R 2 - P 2)) = 0 := by
    linear_combination (R 2 - P 2) * hid - cross2 P R * hz + cross2 P R * hz₀
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)

/-- **An unshaded negative edge has finitely many blocked points.** -/
theorem finite_not_clear (hT : Q.Transverse) (hG : Q.AxisGeneric) (hAB : (A, B) ∈ Q.negEdges)
    (hU : Q.Unshaded (A, B)) :
    {r ∈ Icc (0 : ℝ) 1 | ¬ Q.Clear (AffineMap.lineMap A B r)}.Finite := by
  refine (Q.finite_edges.biUnion (t := fun e => {r : ℝ | 0 < cross2 e.1 e.2 ∧ e ∈ Q.edges ∧
    ∃ κ : ℝ, ∃ σ ∈ Ico (0 : ℝ) 1,
      Knot.Coincides (AffineMap.lineMap A B r) (AffineMap.lineMap e.1 e.2 κ) σ})
    fun e _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro r ⟨hpos, he, κ, σ, hσ, hco⟩ r₀ ⟨-, -, κ₀, σ₀, hσ₀, hco₀⟩
    exact param_eq_of_coincides hAB.2 (hT _ hAB.1) hpos (hT e he) ⟨hσ.1, hσ.2.le⟩
      ⟨hσ₀.1, hσ₀.2.le⟩ hco hco₀
  · rintro r ⟨hr, hblock⟩
    obtain ⟨e, he, hpos, h⟩ := exists_coincides_of_not_clear hG hU hr hblock
    exact Set.mem_iUnion₂.2 ⟨e, he, hpos, he, h⟩

/-! ### Separation at a vertex -/

/-- The increments from the ends of a segment to a point of it and to an apex over it. -/
private theorem contactIncrement_ends (A B : R3) (η r : ℝ) :
    (Knot.contactIncrement A (AffineMap.lineMap A B r) = r * Knot.contactIncrement A B ∧
        Knot.contactIncrement B (AffineMap.lineMap A B r) =
          (r - 1) * Knot.contactIncrement A B) ∧
      Knot.contactIncrement A (apexAt η (AffineMap.lineMap A B r)) =
          r * (B 2 - A 2 - η * cross2 A B) ∧
        Knot.contactIncrement B (apexAt η (AffineMap.lineMap A B r)) =
          (r - 1) * (B 2 - A 2 - η * cross2 A B) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using contactIncrement_lineMap_lineMap A B 0 r
  · simpa using contactIncrement_lineMap_lineMap A B 1 r
  · simpa using contactIncrement_lineMap_apexAt A B η 0 r
  · simpa using contactIncrement_lineMap_apexAt A B η 1 r

/-- A tooth over a cell of a transverse negative edge lies on one side of the contact plane of
each end of the edge, and meets this plane only in its base. -/
private theorem tooth_side (hc : cross2 A B < 0) (hd : 0 < Knot.contactIncrement A B)
    {η s t ℓ : ℝ} (hη : 0 < η) (h0 : 0 ≤ s) (hℓ : ℓ ∈ Ioo s t) (h1 : t ≤ 1) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
      (apexAt η (AffineMap.lineMap A B ℓ))) :
    (0 ≤ Knot.contactIncrement A x ∧ Knot.contactIncrement B x ≤ 0) ∧
      (Knot.contactIncrement A x = 0 ∨ Knot.contactIncrement B x = 0 →
        x ∈ segment ℝ (AffineMap.lineMap A B s : R3) (AffineMap.lineMap A B t)) := by
  obtain ⟨a, b, c, ha, hb, hc', hsum, rfl⟩ := hx
  rw [contactIncrement_combination _ _ _ _ hsum, contactIncrement_combination _ _ _ _ hsum,
    (contactIncrement_ends A B η s).1.1, (contactIncrement_ends A B η t).1.1,
    (contactIncrement_ends A B η ℓ).2.1, (contactIncrement_ends A B η s).1.2,
    (contactIncrement_ends A B η t).1.2, (contactIncrement_ends A B η ℓ).2.2]
  set I := Knot.contactIncrement A B
  set G := B 2 - A 2 - η * cross2 A B with hGdef
  have hG : 0 < G := by
    have := mul_neg_of_pos_of_neg hη hc
    have := neg_cross2_lt hd
    rw [hGdef]
    linarith
  have hℓ0 : 0 < ℓ * G := mul_pos (by linarith [hℓ.1]) hG
  have hℓ1 : (ℓ - 1) * G < 0 := mul_neg_of_neg_of_pos (by linarith [hℓ.2]) hG
  have hs : 0 ≤ a * (s * I) := by positivity
  have ht : 0 ≤ b * (t * I) := mul_nonneg hb (mul_nonneg (by linarith [hℓ.1, hℓ.2]) hd.le)
  have hc0 : 0 ≤ c * (ℓ * G) := by positivity
  have hs1 : a * ((s - 1) * I) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [hℓ.1, hℓ.2]) hd.le)
  have ht1 : b * ((t - 1) * I) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hc1 : c * ((ℓ - 1) * G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc' hℓ1.le
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  have hcz : c = 0 := by
    rcases h with h | h
    · exact (mul_eq_zero.1 (by linarith : c * (ℓ * G) = 0)).resolve_right hℓ0.ne'
    · exact (mul_eq_zero.1 (by linarith : c * ((ℓ - 1) * G) = 0)).resolve_right hℓ1.ne
  exact ⟨a, b, ha, hb, by linarith, by simp [hcz]⟩

/-! ### The limit teeth -/

/-- The limit apex is the axis point at the level. -/
private theorem apexAt_zero (p : R3) : apexAt 0 p = axisPt (p 2) := by simp [apexAt]

/-- The coordinates of a point of a limit tooth. -/
private theorem limit_coord (A B : R3) {s t ℓ a b c : ℝ} (h : a + b + c = 1) :
    let x := a • (AffineMap.lineMap A B s : R3) + b • (AffineMap.lineMap A B t : R3) +
      c • apexAt 0 (AffineMap.lineMap A B ℓ)
    x 0 = (a + b) * A 0 + (a * s + b * t) * (B 0 - A 0) ∧
      x 1 = (a + b) * A 1 + (a * s + b * t) * (B 1 - A 1) ∧
      x 2 = A 2 + (a * s + b * t + c * ℓ) * (B 2 - A 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [apexAt_zero, lineMap_coord]
  · ring
  · ring
  · linear_combination A 2 * h

/-- The weighted parameters of a point of a tooth lie in the cell. -/
private theorem weights_mem {s t ℓ a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) (hℓ : ℓ ∈ Ioo s t) :
    (a + b) * s ≤ a * s + b * t ∧ a * s + b * t ≤ (a + b) * t ∧
      a * s + b * t + c * ℓ ∈ Icc s t := by
  have hst : 0 ≤ t - s := by linarith [hℓ.1, hℓ.2]
  have h1 := mul_nonneg ha hst
  have h2 := mul_nonneg hb hst
  have h3 := mul_nonneg hc (sub_nonneg.2 hℓ.1.le)
  have h4 := mul_nonneg hc (sub_nonneg.2 hℓ.2.le)
  have h5 : a * s + b * s + c * s = s := by rw [← add_mul, ← add_mul, h, one_mul]
  have h6 : a * t + b * t + c * t = t := by rw [← add_mul, ← add_mul, h, one_mul]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **An edge with a radial chord from `A B` misses the limit teeth** of the cells that do not
have the foot of the chord inside. -/
private theorem limit_free_of_coincides {P R : R3} (hc : cross2 A B < 0)
    (hd : 0 < Knot.contactIncrement A B) (hc' : 0 < cross2 P R)
    (hd' : 0 < Knot.contactIncrement P R)
    (hdisj : Disjoint (segment ℝ A B) (segment ℝ P R)) {r₀ κ₀ σ₀ : ℝ}
    (hσ₀ : σ₀ ∈ Ico (0 : ℝ) 1)
    (hco : Knot.Coincides (AffineMap.lineMap A B r₀) (AffineMap.lineMap P R κ₀) σ₀)
    {s t ℓ : ℝ} (h0 : 0 ≤ s) (hℓ : ℓ ∈ Ioo s t) (h1 : t ≤ 1) (hr₀ : r₀ ∉ Ioo s t) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
      (apexAt 0 (AffineMap.lineMap A B ℓ))) :
    x ∉ segment ℝ P R := by
  obtain ⟨a, b, c, ha, hb, hc0, hsum, rfl⟩ := hx
  intro hxe
  obtain ⟨κ, -, -, hκ⟩ := mem_segment_iff.1 hxe
  obtain ⟨e0, e1, e2⟩ := limit_coord A B (s := s) (t := t) (ℓ := ℓ) hsum
  rw [hκ] at e0 e1 e2
  simp at e0 e1 e2
  obtain ⟨hz, hx, hy⟩ := hco
  simp only [lineMap_coord] at hz hx hy
  set m := a * s + b * t with hm
  have hab : a + b = 1 - c := by linarith
  set u := m - (a + b) * r₀ with hu
  set v := c * (ℓ - r₀) with hv
  set K := (B 2 - A 2) * cross2 P R - σ₀ * cross2 A B * (R 2 - P 2) with hKdef
  have hK : 0 < K := by
    have := (Knot.coincidence_bracket_ne (dU := B 2 - A 2) (dX := R 2 - P 2) (σ := 1) (σ₀ := σ₀)
      hc (neg_cross2_lt hd) ⟨zero_le_one, le_rfl⟩ ⟨hσ₀.1, hσ₀.2.le⟩ (neg_cross2_lt hd') hc'.ne'
      fun h => absurd h (not_lt.2 hc'.le)).1 hc'
    rwa [one_mul] at this
  have hid : (κ - κ₀) * cross2 P R = σ₀ * u * cross2 A B := by
    simp only [cross2, hu]
    linear_combination (P 0 + κ₀ * (R 0 - P 0)) * e1 - (P 1 + κ₀ * (R 1 - P 1)) * e0 +
      ((a + b) * A 1 + m * (B 1 - A 1)) * hx - ((a + b) * A 0 + m * (B 0 - A 0)) * hy
  have hzz : (κ - κ₀) * (R 2 - P 2) = (u + v) * (B 2 - A 2) := by
    rw [hu, hv, hab]
    linear_combination e2 - hz
  have hkey : u * K + v * ((B 2 - A 2) * cross2 P R) = 0 := by
    rw [hKdef]
    linear_combination (R 2 - P 2) * hid - cross2 P R * hzz
  have hW : 0 < (B 2 - A 2) * cross2 P R :=
    mul_pos (by linarith [neg_cross2_lt hd]) hc'
  obtain ⟨hw1, hw2, -⟩ := weights_mem ha hb hc0 hsum hℓ
  have hcz : c = 0 := by
    have hvz : v * ((B 2 - A 2) * cross2 P R) = 0 := by
      rcases le_or_gt r₀ s with h | h
      · have h2 := mul_nonneg (by positivity : 0 ≤ a + b) (sub_nonneg.2 h)
        have hu0 : 0 ≤ u := by rw [hu]; linarith
        have hv0 : 0 ≤ v := mul_nonneg hc0 (by linarith [hℓ.1])
        linarith [mul_nonneg hu0 hK.le, mul_nonneg hv0 hW.le]
      · have hge : t ≤ r₀ := le_of_not_gt fun h' => hr₀ ⟨h, h'⟩
        have h2 := mul_nonneg (by positivity : 0 ≤ a + b) (sub_nonneg.2 hge)
        have hu0 : u ≤ 0 := by rw [hu]; linarith
        have hv0 : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith [hℓ.2])
        linarith [mul_nonpos_of_nonpos_of_nonneg hu0 hK.le,
          mul_nonpos_of_nonpos_of_nonneg hv0 hW.le]
    have hne : ℓ - r₀ ≠ 0 := fun h => hr₀ (by rwa [← sub_eq_zero.1 h])
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hvz).resolve_right hW.ne')).resolve_right hne
  refine Set.disjoint_left.1 hdisj (cell_subset A B h0 (by linarith [hℓ.1, hℓ.2]) h1
    ⟨a, b, ha, hb, by linarith, ?_⟩) hxe
  simp [hcz]

/-- **An edge without radial chords from `A B` misses the limit teeth of short cells.** -/
private theorem eventually_limit_free {P R : R3}
    (hdisj : Disjoint (segment ℝ A B) (segment ℝ P R))
    (hno : ∀ r ∈ Icc (0 : ℝ) 1, ∀ κ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Ico (0 : ℝ) 1,
      ¬ Knot.Coincides (AffineMap.lineMap A B r) (AffineMap.lineMap P R κ) σ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → t ≤ 1 → t - s < w → ∀ ℓ ∈ Ioo s t,
      ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
        (apexAt 0 (AffineMap.lineMap A B ℓ)), x ∉ segment ℝ P R := by
  obtain ⟨θ, hθ, hθle⟩ := Knot.exists_pos_le_coincidenceDefect
    (u := fun r => (AffineMap.lineMap A B r : R3)) (x := fun κ => (AffineMap.lineMap P R κ : R3))
    AffineMap.lineMap_continuous AffineMap.lineMap_continuous (a := 0) (b := 1) (c := 0) (d := 1)
    (S := 1) fun r hr κ hκ σ hσ => by
      rcases hσ.2.eq_or_lt with h | h
      · rintro ⟨h2, h0, h1⟩
        subst h
        refine Set.disjoint_left.1 hdisj (lineMap_mem A B hr) ?_
        have : (AffineMap.lineMap A B r : R3) = AffineMap.lineMap P R κ := by
          ext k
          fin_cases k <;> simp [h0, h1, h2]
        rw [this]
        exact lineMap_mem P R hκ
      · exact hno r hr κ hκ σ ⟨hσ.1, h⟩
  have hpos : 0 < θ / (2 * ‖B - A‖ + 1) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with w hw s t h0 h1 hgap ℓ hℓ
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ hxe
  rw [segment_eq_image_lineMap] at hxe
  obtain ⟨κ, hκ, hκx⟩ := hxe
  obtain ⟨e0, e1, e2⟩ := limit_coord A B (s := s) (t := t) (ℓ := ℓ) hsum
  rw [← hκx] at e0 e1 e2
  obtain ⟨hw1, hw2, hM⟩ := weights_mem ha hb hc hsum hℓ
  set m := a * s + b * t
  set M := m + c * ℓ
  have hσ : a + b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hle := hθle M ⟨by linarith [hM.1], by linarith [hM.2]⟩ κ hκ (a + b) hσ
  have hst : 0 ≤ t - s := by linarith [hℓ.1, hℓ.2]
  have hdiff : |m - (a + b) * M| ≤ t - s := by
    have h3 := mul_le_mul_of_nonneg_left hM.1 hσ.1
    have h4 := mul_le_mul_of_nonneg_left hM.2 hσ.1
    have h5 := mul_le_of_le_one_left hst hσ.2
    rw [abs_le]
    constructor <;> linarith
  have hk : ∀ k : Fin 3, |(m - (a + b) * M) * (B k - A k)| ≤ (t - s) * ‖B - A‖ := by
    intro k
    rw [abs_mul]
    refine mul_le_mul hdiff ?_ (abs_nonneg _) hst
    simpa using Knot.abs_apply_le_norm (B - A) k
  have hsmall : (t - s) * (2 * ‖B - A‖ + 1) < θ :=
    (lt_div_iff₀ (by positivity)).1 (hgap.trans hw)
  simp only [Knot.coincidenceDefect, e0, e1, e2, lineMap_coord] at hle
  rw [show A 2 + M * (B 2 - A 2) - (A 2 + M * (B 2 - A 2)) = 0 by ring, abs_zero,
    show (a + b) * A 0 + m * (B 0 - A 0) - (a + b) * (A 0 + M * (B 0 - A 0)) =
      (m - (a + b) * M) * (B 0 - A 0) by ring,
    show (a + b) * A 1 + m * (B 1 - A 1) - (a + b) * (A 1 + M * (B 1 - A 1)) =
      (m - (a + b) * M) * (B 1 - A 1) by ring] at hle
  linarith [hk 0, hk 1]

/-- A point of the axis depends continuously on its height. -/
theorem continuous_axisPt_height : Continuous axisPt := by
  unfold axisPt
  fun_prop

/-- Thin teeth miss a segment that all limit teeth miss. -/
private theorem eventually_free {P R : R3} {s t l₁ l₂ : ℝ}
    (h : ∀ ℓ ∈ Icc l₁ l₂, ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
      (apexAt 0 (AffineMap.lineMap A B ℓ)), x ∉ segment ℝ P R) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ Icc l₁ l₂, ∀ x ∈ triangle (AffineMap.lineMap A B s)
      (AffineMap.lineMap A B t) (apexAt η (AffineMap.lineMap A B ℓ)), x ∉ segment ℝ P R := by
  set K : Set (ℝ × ℝ × ℝ × ℝ) :=
    (Icc l₁ l₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) ∩
      {z | z.2.1 + z.2.2.1 ≤ 1} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc))).inter_right (isClosed_le (by fun_prop) continuous_const)
  set f : ℝ × (ℝ × ℝ × ℝ × ℝ) → R3 := fun z =>
    (1 - z.2.2.1 - z.2.2.2.1) • (AffineMap.lineMap A B s : R3) +
      z.2.2.1 • (AffineMap.lineMap A B t : R3) +
      z.2.2.2.1 • apexAt z.1 (AffineMap.lineMap A B z.2.1) -
      AffineMap.lineMap P R z.2.2.2.2 with hf
  have hax := continuous_axisPt_height
  have hcont : Continuous f := by
    simp only [hf, apexAt, AffineMap.lineMap_apply_module]
    fun_prop
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ K, f (η, z) ≠ 0 :=
    hKc.eventually_forall_of_forall_eventually fun z hz => by
      obtain ⟨⟨hℓ, hβ, hγ, hκ⟩, hsum⟩ := hz
      refine hcont.continuousAt.eventually_ne fun h0 => ?_
      refine h z.1 hℓ _ ⟨1 - z.2.1 - z.2.2.1, z.2.1, z.2.2.1, ?_, hβ.1, hγ.1, by ring, rfl⟩ ?_
      · simp only [Set.mem_ofPred_eq] at hsum
        linarith
      · simp only [hf, sub_eq_zero] at h0
        rw [h0]
        exact lineMap_mem P R hκ
  filter_upwards [nhdsWithin_le_nhds hev] with η hη ℓ hℓ
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ hxe
  rw [segment_eq_image_lineMap] at hxe
  obtain ⟨κ, hκ, hκx⟩ := hxe
  refine hη (ℓ, b, c, κ) ⟨⟨hℓ, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩, hκ⟩,
    by simp only [Set.mem_ofPred_eq]; linarith⟩ ?_
  simp only [hf, sub_eq_zero]
  rw [show 1 - b - c = a by linarith]
  exact hκx.symm

/-- Two edges of an embedded link with one starting point are equal. -/
theorem Embedded.eq_of_edge_fst (hQ : Q.Embedded) {A B C : R3} (h : (A, B) ∈ Q.edges)
    (h' : (A, C) ∈ Q.edges) : B = C := by
  obtain ⟨i, l, hl⟩ := hQ.exists_isRotated h
  obtain ⟨i', l', hl'⟩ := hQ.exists_isRotated h'
  have := (hQ.eq_of_isRotated_cons hl hl').2
  simp only [List.cons.injEq] at this
  exact this.1

/-- Two edges of an embedded link with one final point are equal. -/
theorem Embedded.eq_of_edge_snd (hQ : Q.Embedded) {A B C : R3} (h : (B, A) ∈ Q.edges)
    (h' : (C, A) ∈ Q.edges) : B = C := by
  obtain ⟨i, l, hl⟩ := hQ.exists_isRotated h
  obtain ⟨i', l', hl'⟩ := hQ.exists_isRotated h'
  have h1 : (Q i).IsRotated (A :: (l ++ [B])) :=
    hl.trans (List.isRotated_append (l := [B]) (l' := A :: l))
  have h2 : (Q i').IsRotated (A :: (l' ++ [C])) :=
    hl'.trans (List.isRotated_append (l := [C]) (l' := A :: l'))
  simpa using congrArg List.getLast? (hQ.eq_of_isRotated_cons h1 h2).2

/-- An edge that neither ends where `A B` starts nor starts where it ends is disjoint from it. -/
private theorem disjoint_edge (hQ : Q.Embedded) (hAB : (A, B) ∈ Q.edges) {e : R3 × R3}
    (he : e ∈ Q.edges) (hne : e ≠ (A, B)) (h2 : e.2 ≠ A) (h1 : e.1 ≠ B) :
    Disjoint (segment ℝ A B) (segment ℝ e.1 e.2) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨hA, he'⟩ := hQ.inter (A, B) hAB e he hne.symm x hx hx'
  obtain ⟨e₁, e₂⟩ := e
  rcases hA with hA | hB <;> rcases he' with h | h
  · obtain rfl : e₁ = A := h.symm.trans hA
    exact hne (Prod.ext rfl (hQ.eq_of_edge_fst hAB he).symm)
  · exact h2 (h.symm.trans hA)
  · exact h1 (h.symm.trans hB)
  · obtain rfl : e₂ = B := h.symm.trans hB
    exact hne (Prod.ext (hQ.eq_of_edge_snd hAB he).symm rfl)

/-- **Short clear cells of an unshaded negative edge carry free teeth**, for every compact range
of levels inside the cell and every small apex parameter. -/
theorem exists_width (hQ : Q.Embedded) (hT : Q.Transverse) (hG : Q.AxisGeneric)
    (hAB : (A, B) ∈ Q.negEdges) (hU : Q.Unshaded (A, B)) :
    ∃ w > 0, ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → t - s < w →
      (∀ r ∈ Ioo s t, Q.Clear (AffineMap.lineMap A B r)) →
      ∀ l₁ l₂ : ℝ, s < l₁ → l₁ ≤ l₂ → l₂ < t →
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ Icc l₁ l₂,
          ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
            (apexAt η (AffineMap.lineMap A B ℓ)), x ∈ Q.carrier →
            x ∈ segment ℝ (AffineMap.lineMap A B s : R3) (AffineMap.lineMap A B t) := by
  have hc : cross2 A B < 0 := hAB.2
  have hd : 0 < Knot.contactIncrement A B := hT _ hAB.1
  have hlim : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ e ∈ Q.edges,
      Disjoint (segment ℝ A B) (segment ℝ e.1 e.2) → ∀ s t : ℝ, 0 ≤ s → t ≤ 1 → t - s < w →
      (∀ r ∈ Ioo s t, Q.Clear (AffineMap.lineMap A B r)) → ∀ ℓ ∈ Ioo s t,
      ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
        (apexAt 0 (AffineMap.lineMap A B ℓ)), x ∉ segment ℝ e.1 e.2 := by
    rw [eventually_all_finite Q.finite_edges]
    intro e he
    by_cases hdisj : Disjoint (segment ℝ A B) (segment ℝ e.1 e.2)
    swap
    · exact Eventually.of_forall fun w h => absurd h hdisj
    by_cases hex : ∃ r ∈ Icc (0 : ℝ) 1, ∃ κ ∈ Icc (0 : ℝ) 1, ∃ σ ∈ Ico (0 : ℝ) 1,
        Knot.Coincides (AffineMap.lineMap A B r) (AffineMap.lineMap e.1 e.2 κ) σ
    · obtain ⟨r₀, hr₀, κ₀, hκ₀, σ₀, hσ₀, hco⟩ := hex
      have hmem := lineMap_mem e.1 e.2 hκ₀
      have hpos : 0 < cross2 e.1 e.2 := by
        rcases lt_or_gt_of_ne (hG e he) with hneg | hpos
        · exact absurd ⟨r₀, hr₀, σ₀, hσ₀, _, hmem, hco⟩ (hU e ⟨he, hneg⟩)
        · exact hpos
      refine Eventually.of_forall fun w _ s t h0 h1 _ hclear ℓ hℓ x hx =>
        limit_free_of_coincides hc hd hpos (hT e he) hdisj hσ₀ hco h0 hℓ h1 (fun hin => ?_) hx
      exact not_clear_of_coincides hc.ne hσ₀ ⟨e, he, hmem⟩ hco (hclear r₀ hin)
    · push Not at hex
      filter_upwards [eventually_limit_free hdisj hex] with w hw _ s t h0 h1 hgap _
      exact hw s t h0 h1 hgap
  obtain ⟨w, hlim, hw⟩ := (hlim.and self_mem_nhdsWithin).exists
  refine ⟨w, hw, fun s t h0 hst h1 hgap hclear l₁ l₂ hl₁ hl₁₂ hl₂ => ?_⟩
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e ∈ Q.edges,
      Disjoint (segment ℝ A B) (segment ℝ e.1 e.2) → ∀ ℓ ∈ Icc l₁ l₂,
      ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
        (apexAt η (AffineMap.lineMap A B ℓ)), x ∉ segment ℝ e.1 e.2 := by
    rw [eventually_all_finite Q.finite_edges]
    intro e he
    by_cases hdisj : Disjoint (segment ℝ A B) (segment ℝ e.1 e.2)
    · filter_upwards [eventually_free (P := e.1) (R := e.2) (l₁ := l₁) (l₂ := l₂) fun ℓ hℓ =>
        hlim e he hdisj s t h0 h1 hgap hclear ℓ
          ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩] with η hη _
      exact hη
    · exact Eventually.of_forall fun η h => absurd h hdisj
  filter_upwards [hev, self_mem_nhdsWithin] with η hfree hη ℓ hℓ x hx hxc
  obtain ⟨e, he, hxe⟩ := hxc
  have hℓ' : ℓ ∈ Ioo s t := ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩
  obtain ⟨hside, hzero⟩ := tooth_side hc hd hη h0 hℓ' h1 hx
  by_cases h2 : e.2 = A
  · have hxe' : x ∈ segment ℝ e.1 A := h2 ▸ hxe
    exact hzero (Or.inl (le_antisymm
      (contactIncrement_nonpos_of_mem_segment (h2 ▸ hT e he).le hxe') hside.1))
  by_cases h1' : e.1 = B
  · have hxe' : x ∈ segment ℝ B e.2 := h1' ▸ hxe
    exact hzero (Or.inr (le_antisymm hside.2
      (contactIncrement_nonneg_of_mem_segment (h1' ▸ hT e he).le hxe')))
  by_cases heU : e = (A, B)
  · subst heU
    have happ : InHalfPlane A B (axisPt (AffineMap.lineMap A B ℓ 2))
        (apexAt η (AffineMap.lineMap A B ℓ)) := inHalfPlane_apexAt A B ℓ hη
    refine mem_segment_of_mem_triangle_of_mem_segment (V := B) (c := 0)
      (fun a => happ.ne_smul hc.ne a) ?_ hx (by simpa using hxe)
    rintro ⟨a', b', -, hab⟩
    exact happ.ne_smul hc.ne (a' + b') (by rw [hab]; module)
  · exact absurd hxe (hfree e he (disjoint_edge hQ hAB.1 he heU h2 h1') ℓ hℓ x hx)

/-! ### The teeth of two edges -/

/-- The limit teeth over short cells of two disjoint negative edges without radial chords between
them, with levels at different heights, are disjoint. -/
private theorem eventually_limit_disjoint (hc : cross2 A B < 0) (hc' : cross2 A' B' < 0)
    (hd : 0 < Knot.contactIncrement A B) (hd' : 0 < Knot.contactIncrement A' B')
    (hU : ¬ Shades (A', B') (A, B)) (hV : ¬ Shades (A, B) (A', B'))
    (hdisj : Disjoint (segment ℝ A B) (segment ℝ A' B')) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ s t s' t' : ℝ, 0 ≤ s → t ≤ 1 → 0 ≤ s' → t' ≤ 1 → t - s < w →
      t' - s' < w → ∀ ℓ ∈ Ioo s t, ∀ ℓ' ∈ Ioo s' t',
      (AffineMap.lineMap A B ℓ : R3) 2 ≠ (AffineMap.lineMap A' B' ℓ' : R3) 2 →
      Disjoint (triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
          (apexAt 0 (AffineMap.lineMap A B ℓ)))
        (triangle (AffineMap.lineMap A' B' s') (AffineMap.lineMap A' B' t')
          (apexAt 0 (AffineMap.lineMap A' B' ℓ'))) := by
  have key : ∀ {A B A' B' : R3}, ¬ Shades (A', B') (A, B) →
      Disjoint (segment ℝ A B) (segment ℝ A' B') → ∃ θ, 0 < θ ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
          θ ≤ Knot.coincidenceDefect (AffineMap.lineMap A B r) (AffineMap.lineMap A' B' r') σ := by
    intro A B A' B' hU hdisj
    refine Knot.exists_pos_le_coincidenceDefect AffineMap.lineMap_continuous
      AffineMap.lineMap_continuous fun r hr r' hr' σ hσ hco => ?_
    rcases hσ.2.eq_or_lt with h | h
    · obtain ⟨h2, h0, h1⟩ := hco
      subst h
      refine Set.disjoint_left.1 hdisj (lineMap_mem A B hr) ?_
      have : (AffineMap.lineMap A B r : R3) = AffineMap.lineMap A' B' r' := by
        ext k
        fin_cases k <;> simp [h0, h1, h2]
      rw [this]
      exact lineMap_mem A' B' hr'
    · exact hU ⟨r, hr, σ, ⟨hσ.1, h⟩, _, lineMap_mem A' B' hr', hco⟩
  obtain ⟨θ₁, hθ₁, hle₁⟩ := key hU hdisj
  obtain ⟨θ₂, hθ₂, hle₂⟩ := key hV hdisj.symm
  set d := B 2 - A 2 with hd_def
  set d' := B' 2 - A' 2 with hd'_def
  have hdpos : 0 < d := by linarith [neg_cross2_lt hd]
  have hd'pos : 0 < d' := by linarith [neg_cross2_lt hd']
  have hpos : 0 < min θ₁ θ₂ / (d + d') := div_pos (lt_min hθ₁ hθ₂) (by linarith)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with w hw s t s' t' h0 h1 h0' h1' hg hg'
    ℓ hℓ ℓ' hℓ' hlev
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨a, b, c, ha, hb, hc0, hsum, rfl⟩ := hx
  obtain ⟨a', b', c', ha', hb', hc0', hsum', hxeq⟩ := hx'
  obtain ⟨e0, e1, e2⟩ := limit_coord A B (s := s) (t := t) (ℓ := ℓ) hsum
  obtain ⟨f0, f1, f2⟩ := limit_coord A' B' (s := s') (t := t') (ℓ := ℓ') hsum'
  rw [← hxeq] at f0 f1 f2
  rw [e0] at f0
  rw [e1] at f1
  rw [e2] at f2
  obtain ⟨hm1, hm2, hM⟩ := weights_mem ha hb hc0 hsum hℓ
  obtain ⟨hm1', hm2', hM'⟩ := weights_mem ha' hb' hc0' hsum' hℓ'
  set σ := a + b with hσdef
  set σ' := a' + b' with hσ'def
  have hσ0 : 0 ≤ σ := by positivity
  have hσ0' : 0 ≤ σ' := by positivity
  -- one weight vanishes exactly when the other does, and then the levels agree
  have hzero : ∀ {A B : R3}, cross2 A B < 0 → ∀ {σ m : ℝ}, σ * A 0 + m * (B 0 - A 0) = 0 →
      σ * A 1 + m * (B 1 - A 1) = 0 → σ = 0 := by
    intro A B hc σ m g0 g1
    have : σ * cross2 A B = 0 := by
      simp only [cross2]
      linear_combination (B 1 - A 1) * g0 - (B 0 - A 0) * g1
    exact (mul_eq_zero.1 this).resolve_right hc.ne
  have hiff : σ = 0 ↔ σ' = 0 := by
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
      simp [hσdef] at f0 f1
      exact hzero hc' f0.symm f1.symm
    · intro h
      obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b' = 0 := ⟨by linarith, by linarith⟩
      simp [hσ'def] at f0 f1
      exact hzero hc f0 f1
  by_cases hσz : σ = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b' = 0 := ⟨by linarith [hiff.1 hσz], by linarith [hiff.1 hσz]⟩
    obtain rfl : c = 1 := by linarith
    obtain rfl : c' = 1 := by linarith
    apply hlev
    simp only [lineMap_coord]
    linear_combination f2
  have hσpos : 0 < σ := hσ0.lt_of_ne' hσz
  have hσpos' : 0 < σ' := hσ0'.lt_of_ne' fun h => hσz (hiff.2 h)
  set r := (a * s + b * t) / σ with hr
  set r' := (a' * s' + b' * t') / σ' with hr'
  have hrm : a * s + b * t = σ * r := by rw [hr, mul_div_cancel₀ _ hσpos.ne']
  have hrm' : a' * s' + b' * t' = σ' * r' := by rw [hr', mul_div_cancel₀ _ hσpos'.ne']
  have hrs : r ∈ Icc s t := by
    rw [hr, mem_Icc, le_div_iff₀ hσpos, div_le_iff₀ hσpos]
    constructor <;> linarith
  have hrs' : r' ∈ Icc s' t' := by
    rw [hr', mem_Icc, le_div_iff₀ hσpos', div_le_iff₀ hσpos']
    constructor <;> linarith
  have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hrs.1], by linarith [hrs.2]⟩
  have hr01' : r' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hrs'.1], by linarith [hrs'.2]⟩
  have hsmall : (t - s) * d + (t' - s') * d' < min θ₁ θ₂ := by
    have h2 := (lt_div_iff₀ (by linarith : 0 < d + d')).1 hw
    have h3 := mul_le_mul_of_nonneg_right hg.le hdpos.le
    have h4 := mul_le_mul_of_nonneg_right hg'.le hd'pos.le
    linarith
  have hheight : |(A' 2 + r' * d') - (A 2 + r * d)| ≤ (t - s) * d + (t' - s') * d' := by
    rw [abs_le]
    have k1 := mul_le_mul_of_nonneg_right hrs.1 hdpos.le
    have k2 := mul_le_mul_of_nonneg_right hrs.2 hdpos.le
    have k3 := mul_le_mul_of_nonneg_right hrs'.1 hd'pos.le
    have k4 := mul_le_mul_of_nonneg_right hrs'.2 hd'pos.le
    have k5 := mul_le_mul_of_nonneg_right hM.1 hdpos.le
    have k6 := mul_le_mul_of_nonneg_right hM.2 hdpos.le
    have k7 := mul_le_mul_of_nonneg_right hM'.1 hd'pos.le
    have k8 := mul_le_mul_of_nonneg_right hM'.2 hd'pos.le
    simp only [← hd_def, ← hd'_def] at f2
    constructor <;> linarith
  rw [hrm, hrm'] at f0 f1
  rcases le_total σ σ' with hle | hle
  · have hρ : σ / σ' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hσpos').2 hle⟩
    have h3 := hle₁ r hr01 r' hr01' (σ / σ') hρ
    simp only [Knot.coincidenceDefect, lineMap_coord] at h3
    rw [show A' 0 + r' * (B' 0 - A' 0) - σ / σ' * (A 0 + r * (B 0 - A 0)) = 0 by
        field_simp; linarith,
      show A' 1 + r' * (B' 1 - A' 1) - σ / σ' * (A 1 + r * (B 1 - A 1)) = 0 by
        field_simp; linarith, abs_zero, add_zero, add_zero] at h3
    rw [← hd_def, ← hd'_def] at h3
    linarith [min_le_left θ₁ θ₂]
  · have hρ : σ' / σ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hσpos).2 hle⟩
    have h3 := hle₂ r' hr01' r hr01 (σ' / σ) hρ
    simp only [Knot.coincidenceDefect, lineMap_coord] at h3
    rw [show A 0 + r * (B 0 - A 0) - σ' / σ * (A' 0 + r' * (B' 0 - A' 0)) = 0 by
        field_simp; linarith,
      show A 1 + r * (B 1 - A 1) - σ' / σ * (A' 1 + r' * (B' 1 - A' 1)) = 0 by
        field_simp; linarith, abs_zero, add_zero, add_zero] at h3
    rw [← hd_def, ← hd'_def, abs_sub_comm] at h3
    linarith [min_le_right θ₁ θ₂]

/-- Thin teeth over two cells are disjoint when all their limits are. -/
private theorem eventually_disjoint {s t s' t' l₁ l₂ l₁' l₂' : ℝ}
    (h : ∀ ℓ ∈ Icc l₁ l₂, ∀ ℓ' ∈ Icc l₁' l₂',
      Disjoint (triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
          (apexAt 0 (AffineMap.lineMap A B ℓ)))
        (triangle (AffineMap.lineMap A' B' s') (AffineMap.lineMap A' B' t')
          (apexAt 0 (AffineMap.lineMap A' B' ℓ')))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ Icc l₁ l₂, ∀ ℓ' ∈ Icc l₁' l₂',
      Disjoint (triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
          (apexAt η (AffineMap.lineMap A B ℓ)))
        (triangle (AffineMap.lineMap A' B' s') (AffineMap.lineMap A' B' t')
          (apexAt η (AffineMap.lineMap A' B' ℓ'))) := by
  set T : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z | z.1 + z.2 ≤ 1} with hT
  have hTc : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_const)
  set K : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := (Icc l₁ l₂ ×ˢ T) ×ˢ (Icc l₁' l₂' ×ˢ T) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod hTc).prod (isCompact_Icc.prod hTc)
  set f : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) → R3 := fun z =>
    (1 - z.2.1.2.1 - z.2.1.2.2) • (AffineMap.lineMap A B s : R3) +
      z.2.1.2.1 • (AffineMap.lineMap A B t : R3) +
      z.2.1.2.2 • apexAt z.1 (AffineMap.lineMap A B z.2.1.1) -
      ((1 - z.2.2.2.1 - z.2.2.2.2) • (AffineMap.lineMap A' B' s' : R3) +
        z.2.2.2.1 • (AffineMap.lineMap A' B' t' : R3) +
        z.2.2.2.2 • apexAt z.1 (AffineMap.lineMap A' B' z.2.2.1)) with hf
  have hax := continuous_axisPt_height
  have hcont : Continuous f := by
    simp only [hf, apexAt, AffineMap.lineMap_apply_module]
    fun_prop
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ K, f (η, z) ≠ 0 :=
    hKc.eventually_forall_of_forall_eventually fun z hz => by
      obtain ⟨⟨hℓ, ⟨hb, hc⟩, hs⟩, ⟨hℓ', ⟨hb', hc'⟩, hs'⟩⟩ := hz
      refine hcont.continuousAt.eventually_ne fun h0 => ?_
      simp only [Set.mem_ofPred_eq] at hs hs'
      simp only [hf, sub_eq_zero] at h0
      refine Set.disjoint_left.1 (h z.1.1 hℓ z.2.1 hℓ')
        ⟨_, _, _, by linarith, hb.1, hc.1, by ring, rfl⟩
        ⟨_, _, _, by linarith, hb'.1, hc'.1, by ring, h0⟩
  filter_upwards [nhdsWithin_le_nhds hev] with η hη ℓ hℓ ℓ' hℓ'
  refine Set.disjoint_left.2 ?_
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ ⟨a', b', c', ha', hb', hc', hsum', hxeq⟩
  refine hη ((ℓ, b, c), (ℓ', b', c'))
    ⟨⟨hℓ, ⟨⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩, by simp only [Set.mem_ofPred_eq]; linarith⟩,
      ⟨hℓ', ⟨⟨hb', by linarith⟩, ⟨hc', by linarith⟩⟩,
        by simp only [Set.mem_ofPred_eq]; linarith⟩⟩ ?_
  simp only [hf, sub_eq_zero]
  rw [show 1 - b - c = a by linarith, show 1 - b' - c' = a' by linarith]
  exact hxeq

/-- **Teeth of two negative edges that do not shade each other.**  Over short cells, with levels
in compact ranges at different heights, thin teeth meet only in points of both bases. -/
theorem exists_width_pair (hQ : Q.Embedded) (hT : Q.Transverse) (hAB : (A, B) ∈ Q.negEdges)
    (hAB' : (A', B') ∈ Q.negEdges) (hne : (A, B) ≠ (A', B'))
    (hU : ¬ Shades (A', B') (A, B)) (hV : ¬ Shades (A, B) (A', B')) :
    ∃ w > 0, ∀ s t s' t' : ℝ, 0 ≤ s → s < t → t ≤ 1 → t - s < w →
      0 ≤ s' → s' < t' → t' ≤ 1 → t' - s' < w →
      ∀ l₁ l₂ l₁' l₂' : ℝ, s < l₁ → l₂ < t → s' < l₁' → l₂' < t' →
      (∀ ℓ ∈ Icc l₁ l₂, ∀ ℓ' ∈ Icc l₁' l₂',
        (AffineMap.lineMap A B ℓ : R3) 2 ≠ (AffineMap.lineMap A' B' ℓ' : R3) 2) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ ∈ Icc l₁ l₂, ∀ ℓ' ∈ Icc l₁' l₂',
        ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
          (apexAt η (AffineMap.lineMap A B ℓ)),
        x ∈ triangle (AffineMap.lineMap A' B' s') (AffineMap.lineMap A' B' t')
          (apexAt η (AffineMap.lineMap A' B' ℓ')) →
        x ∈ segment ℝ (AffineMap.lineMap A B s : R3) (AffineMap.lineMap A B t) ∧
          x ∈ segment ℝ (AffineMap.lineMap A' B' s' : R3) (AffineMap.lineMap A' B' t') := by
  have hc : cross2 A B < 0 := hAB.2
  have hc' : cross2 A' B' < 0 := hAB'.2
  have hd : 0 < Knot.contactIncrement A B := hT _ hAB.1
  have hd' : 0 < Knot.contactIncrement A' B' := hT _ hAB'.1
  by_cases h1 : A' = B
  · subst h1
    refine ⟨1, one_pos, fun s t s' t' h0 _ ht _ h0' _ ht' _ l₁ l₂ l₁' l₂' hl₁ hl₂ hl₁' hl₂' _ => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη ℓ hℓ ℓ' hℓ' x hx hx'
    obtain ⟨hs, hz⟩ := tooth_side hc hd hη h0 ⟨hl₁.trans_le hℓ.1, hℓ.2.trans_lt hl₂⟩ ht hx
    obtain ⟨hs', hz'⟩ := tooth_side hc' hd' hη h0' ⟨hl₁'.trans_le hℓ'.1, hℓ'.2.trans_lt hl₂'⟩
      ht' hx'
    exact ⟨hz (Or.inr (le_antisymm hs.2 hs'.1)), hz' (Or.inl (le_antisymm hs.2 hs'.1))⟩
  by_cases h2 : B' = A
  · subst h2
    refine ⟨1, one_pos, fun s t s' t' h0 _ ht _ h0' _ ht' _ l₁ l₂ l₁' l₂' hl₁ hl₂ hl₁' hl₂' _ => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η hη ℓ hℓ ℓ' hℓ' x hx hx'
    obtain ⟨hs, hz⟩ := tooth_side hc hd hη h0 ⟨hl₁.trans_le hℓ.1, hℓ.2.trans_lt hl₂⟩ ht hx
    obtain ⟨hs', hz'⟩ := tooth_side hc' hd' hη h0' ⟨hl₁'.trans_le hℓ'.1, hℓ'.2.trans_lt hl₂'⟩
      ht' hx'
    exact ⟨hz (Or.inl (le_antisymm hs'.2 hs.1)), hz' (Or.inr (le_antisymm hs'.2 hs.1))⟩
  have hdisj := disjoint_edge hQ hAB.1 hAB'.1 hne.symm h2 h1
  obtain ⟨w, hlim, hw⟩ :=
    ((eventually_limit_disjoint hc hc' hd hd' hU hV hdisj).and self_mem_nhdsWithin).exists
  refine ⟨w, hw, fun s t s' t' h0 _ ht hg h0' _ ht' hg' l₁ l₂ l₁' l₂' hl₁ hl₂ hl₁' hl₂' hlev => ?_⟩
  filter_upwards [eventually_disjoint (l₁ := l₁) (l₂ := l₂) (l₁' := l₁') (l₂' := l₂') fun ℓ hℓ ℓ' hℓ' =>
    hlim s t s' t' h0 ht h0' ht' hg hg' ℓ ⟨hl₁.trans_le hℓ.1, hℓ.2.trans_lt hl₂⟩ ℓ'
      ⟨hl₁'.trans_le hℓ'.1, hℓ'.2.trans_lt hl₂'⟩ (hlev ℓ hℓ ℓ' hℓ')] with η hη ℓ hℓ ℓ' hℓ' x hx hx'
  exact absurd hx' (Set.disjoint_left.1 (hη ℓ hℓ ℓ' hℓ') hx)

end PolyLink
