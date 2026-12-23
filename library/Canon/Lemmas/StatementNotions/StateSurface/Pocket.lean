/-
Pushing a surface out of the pocket over the lower half of a band.
-/
import Canon.Lemmas.StatementNotions.StateSurface.LineMaps
import Canon.Lemmas.StatementNotions.StateSurface.Separation
import Canon.Lemmas.StatementNotions.StateSurface.WideBox
import Canon.Lemmas.Topology.ChartSupportedHomeomorph

/-!
# The pocket over the lower half of a band

In the box of a crossing let `s = u - v` and `w = 2 u`, for the coordinates `(u, v)` of the box. In
the section `s` the band is a segment from the undercrossing arc, at `w = 0`, up to the overcrossing
arc, at `w = 2 s`. Between its lower half and the projection plane is a pocket, open at `w = 0`. A
compact set which lies below the plane, misses the band and stays away from the far end of the
pocket is pushed out of it along the lines of constant `s` and height, without moving the band.

## Main definitions

* `StatementNotions.StateSurfaceGuts.slicePoint`: the point with given coordinates.
* `StatementNotions.StateSurfaceGuts.pocket`: the pocket.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_clear_pocket`
-/

open Set Filter Topology Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- The point with the coordinates `((s, z), w)` over a box: the height is `z`, and the coordinates
`(u, v)` in the box have `s = u - v` and `w = 2 u`. -/
def slicePoint (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : (ℝ × ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  lift (φ (p.2 / 2, p.2 / 2 - p.1.1)) p.1.2

/-- The pocket below the plane and not below the band, between the two arcs. -/
def pocket (a b : ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 < 0 ∧ p.2 ∈ Icc 0 (2 * p.1.1) ∧
    p.2 * (a p.1.1 - b (-p.1.1)) ≤ 2 * p.1.1 * (p.1.2 - b (-p.1.1))}

/-- The coordinates `((s, z), w)` from those in the box and the height. -/
def sliceHomeo : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun p := ((p.2 / 2, p.2 / 2 - p.1.1), p.1.2)
  invFun p := ((p.1.1 - p.1.2, p.2), 2 * p.1.1)
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · simp
    · simp only []
      ring
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The push along one line: it moves `g` to zero, and nothing beyond `G` or before `-r`. -/
def pushFun (r g G w : ℝ) : ℝ :=
  w - g * max 0 (min 1 (min ((w + r) / (r + g)) ((G - w) / (G - g))))

theorem abs_pushFun_sub_le {r g G : ℝ} (hg : 0 ≤ g) (w : ℝ) : |pushFun r g G w - w| ≤ g := by
  have h0 : 0 ≤ max 0 (min 1 (min ((w + r) / (r + g)) ((G - w) / (G - g)))) := le_max_left _ _
  have h1 : max 0 (min 1 (min ((w + r) / (r + g)) ((G - w) / (G - g)))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  rw [pushFun, sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hg h0)]
  exact mul_le_of_le_one_right hg h1

theorem pushFun_strictMono {r g G : ℝ} (hr : 0 < r) (hg : 0 ≤ g) (hG : g < G) :
    StrictMono (pushFun r g G) := by
  intro w w' h
  have hrg : 0 < r + g := by linarith
  have h1 : (w' + r) / (r + g) = (w + r) / (r + g) + (w' - w) / (r + g) := by ring
  have h2 : (G - w') / (G - g) ≤ (G - w) / (G - g) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hd : 0 ≤ (w' - w) / (r + g) := div_nonneg (by linarith) hrg.le
  have h3 : max 0 (min 1 (min ((w' + r) / (r + g)) ((G - w') / (G - g)))) ≤
      max 0 (min 1 (min ((w + r) / (r + g)) ((G - w) / (G - g)))) + (w' - w) / (r + g) := by
    refine max_le (add_nonneg (le_max_left _ _) hd) ?_
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [← min_add_add_right, ← min_add_add_right, h1]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans
      (le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))))
  have h4 : g * ((w' - w) / (r + g)) < w' - w := by
    rw [mul_div_assoc', div_lt_iff₀ hrg]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h3 hg
  rw [mul_add] at h5
  simp only [pushFun]
  linarith

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}

theorem continuous_slicePoint (hφ : Continuous φ) : Continuous (slicePoint φ) :=
  liftHomeo.continuous.comp ((hφ.comp (by fun_prop)).prodMk (by fun_prop))

/-- A continuous family of pushes in the model: it moves the points of `K` in the pocket out of it,
and fixes the band. -/
theorem exists_push (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < a s ∧ b (-s) < 0) {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, p.1.1 ∈ Icc (0 : ℝ) 1 ∧ p.1.2 ≤ 0 ∧ p.2 ∈ Icc 0 (2 * p.1.1) ∧
      p.2 * (a p.1.1 - b (-p.1.1)) ≤ 2 * p.1.1 * (p.1.2 - b (-p.1.1)))
    (hK1 : ∀ p ∈ K, p.1.1 = 1 → p.2 = 0) (hK2 : ∀ p ∈ K, p.1.1 ∈ Ioo (0 : ℝ) 1 → p.1.2 < 0 ∧
      p.2 * (a p.1.1 - b (-p.1.1)) ≠ 2 * p.1.1 * (p.1.2 - b (-p.1.1))) :
    ∃ H : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ, (∀ p, (H p).1 = p.1 ∧ (H p).2 ≤ p.2) ∧
      (∀ p, H p ≠ p → p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ b (-p.1.1) < p.1.2 ∧ p.1.2 < 0 ∧
        p.1.1 - 1 < p.2 ∧ p.2 * (a p.1.1 - b (-p.1.1)) < 2 * p.1.1 * (p.1.2 - b (-p.1.1))) ∧
      ∀ p ∈ K, p.1.1 ∈ Ioo (0 : ℝ) 1 → b (-p.1.1) < p.1.2 → (H p).2 < 0 := by
  let W : Set (ℝ × ℝ) := {y | y.1 ∈ Ioo (0 : ℝ) 1 ∧ b (-y.1) < y.2 ∧ y.2 < 0}
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hC : IsClosed Wᶜ := hW.isClosed_compl
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < a s - b (-s) := fun s hs => by linarith [hab s hs]
  obtain ⟨m, hm⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hb).bddBelow
  have hm' : ∀ s ∈ Ioo (0 : ℝ) 1, m ≤ b (-s) := fun s hs =>
    hm ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
  -- the band
  let B : Set ((ℝ × ℝ) × ℝ) := ((Icc 0 1 ×ˢ Icc m 0) ×ˢ Icc 0 2) ∩
    {p | p.2 * (a p.1.1 - b (-p.1.1)) = 2 * p.1.1 * (p.1.2 - b (-p.1.1))}
  have hB : IsCompact B := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  -- the width of the pocket
  let t : ℝ × ℝ → ℝ := fun y => 2 * y.1 * (y.2 - b (-y.1)) / (a y.1 - b (-y.1))
  have ht : ∀ y ∈ W, t y * (a y.1 - b (-y.1)) = 2 * y.1 * (y.2 - b (-y.1)) := fun y hy =>
    div_mul_cancel₀ _ (hpos _ hy.1).ne'
  have htB : ∀ y ∈ W, 0 < t y ∧ (y, t y) ∈ B := fun y hy => by
    have h0 : 0 < t y :=
      div_pos (mul_pos (by linarith [hy.1.1]) (by linarith [hy.2.1])) (hpos _ hy.1)
    refine ⟨h0, ⟨⟨Ioo_subset_Icc_self hy.1, (hm' _ hy.1).trans hy.2.1.le, hy.2.2.le⟩, h0.le, ?_⟩,
      ht y hy⟩
    rw [div_le_iff₀ (hpos _ hy.1)]
    nlinarith [hy.1.1, hy.1.2, hy.2.2, (hab _ hy.1).1, hpos _ hy.1]
  have hBt : ∀ y ∈ W, ∀ w, (y, w) ∈ B → w = t y := fun y hy w hw =>
    mul_right_cancel₀ (hpos _ hy.1).ne' (Eq.trans hw.2 (ht y hy).symm)
  have hB0 : ∀ y ∈ Wᶜ, ∀ w, (y, w) ∈ B → 0 ≤ w := fun y _ w hw => hw.1.2.1
  obtain ⟨g₀, hg₀, hg₀C, hg₀W⟩ := exists_separating hC hK hB (fun y hy w hw => by
      obtain ⟨hs, hz, hw0, hle⟩ := hK0 _ hw
      rcases hs.1.eq_or_lt with h0 | h0
      · exact hw0.2.trans_eq (by rw [← h0, mul_zero])
      rcases hs.2.eq_or_lt with h1 | h1
      · exact (hK1 _ hw h1).le
      have hz' : y.2 ≤ b (-y.1) := not_lt.1 fun hlt => hy ⟨⟨h0, h1⟩, hlt, (hK2 _ hw ⟨h0, h1⟩).1⟩
      refine nonpos_of_mul_nonpos_left (hle.trans ?_) (hpos _ ⟨h0, h1⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hB0
    fun y hy w w' hw hw' => by
      have hy' : y ∈ W := not_not.1 hy
      have h1 := (hK0 _ hw).2.2.2.lt_of_ne (hK2 _ hw hy'.1).2
      rw [hBt y hy' w' hw']
      exact lt_of_mul_lt_mul_right (h1.trans_eq (ht y hy').symm) (hpos _ hy'.1).le
  let g : ℝ × ℝ → ℝ := fun y => max 0 (g₀ y)
  have hg : Continuous g := continuous_const.max hg₀
  have hg0 : ∀ y, 0 ≤ g y := fun y => le_max_left _ _
  have hgC : ∀ y ∉ W, g y = 0 := fun y hy => by simp [g, hg₀C y hy]
  have hgW : ∀ y ∈ W, g y < t y := fun y hy =>
    max_lt (htB y hy).1 ((hg₀W y (not_not.2 hy)).2 _ (htB y hy).2)
  have hgK : ∀ y ∈ W, ∀ w, (y, w) ∈ K → w < g y := fun y hy w hw =>
    ((hg₀W y (not_not.2 hy)).1 w hw).trans_le (le_max_right _ _)
  obtain ⟨G, hG, -, hGW⟩ := exists_separating hC
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := m) (b := 0))).image
      (continuous_id.prodMk hg)) hB
    (by
      rintro y hy w ⟨y', -, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact (hgC _ hy).le) hB0
    (by
      rintro y hy w w' ⟨y', -, he⟩ hw'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      have hy' : y' ∈ W := not_not.1 hy
      exact (hgW _ hy').trans_eq (hBt _ hy' w' hw').symm)
  have hgG : ∀ y ∈ W, g y < G y := fun y hy => (hGW y (not_not.2 hy)).1 _
    ⟨y, ⟨Ioo_subset_Icc_self hy.1, (hm' _ hy.1).trans hy.2.1.le, hy.2.2.le⟩, rfl⟩
  have hGt : ∀ y ∈ W, G y < t y := fun y hy => (hGW y (not_not.2 hy)).2 _ (htB y hy).2
  -- the push
  let f : ℝ × ℝ → ℝ → ℝ := fun y => pushFun (1 - y.1) (g y) (G y)
  have hfC : ∀ y ∉ W, ∀ w, f y w = w := fun y hy w => by simp [f, pushFun, hgC y hy]
  have hfc : Continuous fun p : (ℝ × ℝ) × ℝ => f p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨y, w⟩ => ?_
    by_cases hy : y ∈ W
    · have h1 : (1 - y.1) + g y ≠ 0 := by linarith [hg0 y, hy.1.2]
      have h2 : G y - g y ≠ 0 := by linarith [hgG y hy]
      have c1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => (p.2 + (1 - p.1.1)) / ((1 - p.1.1) + g p.1))
          (y, w) := ContinuousAt.div (by fun_prop) (by fun_prop) h1
      have c2 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => (G p.1 - p.2) / (G p.1 - g p.1)) (y, w) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) h2
      exact continuousAt_snd.sub ((hg.comp continuous_fst).continuousAt.mul
        (continuousAt_const.max (continuousAt_const.min (c1.min c2))))
    · have h0 : Tendsto (fun p : (ℝ × ℝ) × ℝ => f p.1 p.2 - p.2) (𝓝 (y, w)) (𝓝 0) := by
        refine squeeze_zero_norm (fun p => abs_pushFun_sub_le (hg0 p.1) p.2) ?_
        rw [← hgC y hy]
        exact (hg.comp continuous_fst).continuousAt
      have := h0.add (continuous_snd.tendsto (y, w))
      rw [ContinuousAt, hfC y hy]
      simpa using this
  have hfm : ∀ y, StrictMono (f y) := fun y => by
    by_cases hy : y ∈ W
    · exact pushFun_strictMono (by linarith [hy.1.2]) (hg0 y) (hgG y hy)
    · rw [show f y = id from funext (hfC y hy)]
      exact strictMono_id
  obtain ⟨H, hH⟩ := exists_homeomorph_of_strictMono hfc hfm fun y => surjective_of_abs_sub_le
    (hfc.comp (continuous_const.prodMk continuous_id)) fun w => abs_pushFun_sub_le (hg0 y) w
  refine ⟨H, fun p => by
    rw [hH]
    exact ⟨rfl, sub_le_self _ (mul_nonneg (hg0 p.1) (le_max_left _ _))⟩, fun p hp => ?_,
    fun p hp hs hz => ?_⟩
  · have hpW : p.1 ∈ W := by
      by_contra h
      exact hp (by rw [hH, hfC _ h])
    have hr : 0 < 1 - p.1.1 := by linarith [hpW.1.2]
    have hne : max 0 (min 1 (min ((p.2 + (1 - p.1.1)) / ((1 - p.1.1) + g p.1))
        ((G p.1 - p.2) / (G p.1 - g p.1)))) ≠ 0 := fun h0 => hp (by
      rw [hH]
      exact Prod.ext rfl (by simp only [f, pushFun, h0, mul_zero, sub_zero]))
    have hlt : 0 < min 1 (min ((p.2 + (1 - p.1.1)) / ((1 - p.1.1) + g p.1))
        ((G p.1 - p.2) / (G p.1 - g p.1))) := by
      by_contra h
      exact hne (max_eq_left (not_lt.1 h))
    rw [lt_min_iff, lt_min_iff, div_pos_iff_of_pos_right (by linarith [hg0 p.1]),
      div_pos_iff_of_pos_right (by linarith [hgG _ hpW])] at hlt
    refine ⟨hpW.1, hpW.2.1, hpW.2.2, by linarith [hlt.2.1], ?_⟩
    rw [← ht _ hpW]
    exact mul_lt_mul_of_pos_right (by linarith [hlt.2.2, hGt _ hpW]) (hpos _ hpW.1)
  · have hpW : p.1 ∈ W := ⟨hs, hz, (hK2 p hp hs).1⟩
    have h1 : f p.1 (g p.1) = 0 := by
      have e1 : (1 - p.1.1) + g p.1 ≠ 0 := by linarith [hg0 p.1, hs.2]
      have e2 : G p.1 - g p.1 ≠ 0 := by linarith [hgG _ hpW]
      simp only [f, pushFun]
      rw [add_comm (g p.1), div_self e1, div_self e2]
      norm_num
    rw [hH, ← h1]
    exact hfm _ (hgK _ hpW _ hp)

/-- The part of the column of a box in which the pocket is cleared. -/
def pocketZone (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  slicePoint φ '' {p | p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 < 0 ∧ p.2 ∈ Ioo (p.1.1 - 1) (2 * p.1.1)}

/-- The height of a point with given coordinates. -/
theorem slicePoint_two (p : (ℝ × ℝ) × ℝ) : slicePoint φ p 2 = p.1.2 := by
  simp [slicePoint, lift]

/-- A point of the band in the coordinates of the sections. -/
theorem slicePoint_mem_band {p : (ℝ × ℝ) × ℝ} (hs : p.1.1 ∈ Ioo (0 : ℝ) 1)
    (hw : p.2 ∈ Icc 0 (2 * p.1.1))
    (he : p.2 * (a p.1.1 - b (-p.1.1)) = 2 * p.1.1 * (p.1.2 - b (-p.1.1))) :
    slicePoint φ p ∈ band φ a b := by
  have h0 : 0 < 2 * p.1.1 := by linarith [hs.1]
  have h1 : p.1.1 ≠ 0 := hs.1.ne'
  refine ⟨p.1.1, ⟨by linarith [hs.1], hs.2.le⟩, 1 - p.2 / (2 * p.1.1),
    ⟨sub_nonneg.2 ((div_le_one h0).2 hw.2), sub_le_self _ (div_nonneg hw.1 h0.le)⟩, ?_⟩
  rw [slicePoint]
  congr 2
  · refine Prod.ext ?_ ?_ <;> simp only [] <;> field_simp <;> ring
  · field_simp
    linarith

/-- A band point over the sections of positive parameter in the coordinates of the sections. -/
theorem exists_slicePoint_of_mem_band (s u : ℝ) :
    lift (φ ((1 - u) * s, -(u * s))) ((1 - u) * a s + u * b (-s)) =
      slicePoint φ ((s, (1 - u) * a s + u * b (-s)), 2 * ((1 - u) * s)) := by
  rw [slicePoint]
  congr 2
  refine Prod.ext ?_ ?_ <;> simp only [] <;> ring

/-- The part of the model with its image in the square. -/
theorem mem_square_of_slice {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h1 : s - 1 ≤ w) (h2 : w ≤ 2 * s) :
    (w / 2, w / 2 - s) ∈ square := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [] <;> linarith [hs.1, hs.2]

/-- **Clearing a pocket.** A compact set below the plane which meets the plane over the box in the
corner segments only, meets the band in the plane only and does not reach the far end of the pocket
is pushed out of the pocket by a homeomorphism of space which fixes the band. -/
theorem exists_clear_pocket (h : IsFinBox φ a b) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hlow : ∀ p ∈ K, p 2 ≤ 0)
    (hrim : ∀ q ∈ square, lift (φ q) 0 ∈ K → q ∈ cornerSegments)
    (hband : K ∩ band φ a b ⊆ {p | p 2 = 0})
    (hend : ∀ w ∈ Ioc (0 : ℝ) 2, ∀ᶠ p in 𝓝 (slicePoint φ ((1, 0), w)),
      p ∈ K → p ∉ slicePoint φ '' pocket a b) :
    ∃ k : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ p ∉ pocketZone φ, k p = p) ∧
      (∀ p, k p 2 = p 2) ∧ (∀ p ∈ band φ a b, k p = p) ∧
      Disjoint (k '' K) (slicePoint φ '' pocket a b) := by
  have hab : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < a s ∧ b (-s) < 0 := fun s hs =>
    ⟨(h.signs s ⟨by linarith [hs.1], hs.2⟩).1,
      (h.signs (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2⟩
  -- over the open part of the box the set is below the plane and off the band
  have hneg : ∀ p : (ℝ × ℝ) × ℝ, p.1.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ Icc 0 (2 * p.1.1) →
      slicePoint φ p ∈ K → p.1.2 < 0 ∧
        p.2 * (a p.1.1 - b (-p.1.1)) ≠ 2 * p.1.1 * (p.1.2 - b (-p.1.1)) := fun p hs hw hp => by
    have hne : p.1.2 ≠ 0 := fun h0 => by
      rw [slicePoint, h0] at hp
      obtain ⟨σ, u, hσ, -, he⟩ := hrim _ (mem_square_of_slice (Ioo_subset_Icc_self hs)
        (by linarith [hs.2, hw.1]) hw.2) hp
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
      simp only [] at e1 e2
      rcases hσ with rfl | rfl <;> linarith [hs.1, hs.2]
    refine ⟨((slicePoint_two p).symm.trans_le (hlow _ hp)).lt_of_ne hne, fun he => hne ?_⟩
    exact (slicePoint_two p).symm.trans (hband ⟨hp, slicePoint_mem_band hs hw he⟩)
  obtain ⟨m, hm⟩ := (hK.image (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)).bddBelow
  let N : Set (EuclideanSpace ℝ (Fin 3)) := interior {p | p ∈ K → p ∉ slicePoint φ '' pocket a b}
  have hsc := continuous_slicePoint (φ := φ) h.contDiff.continuous
  have ha := h.continuous_over
  have hb := h.continuous_under
  let K' : Set ((ℝ × ℝ) × ℝ) := ((Icc 0 1 ×ˢ Icc m 0) ×ˢ Icc 0 2) ∩ ({p | p.2 ≤ 2 * p.1.1} ∩
    ({p | p.2 * (a p.1.1 - b (-p.1.1)) ≤ 2 * p.1.1 * (p.1.2 - b (-p.1.1))} ∩
      (slicePoint φ ⁻¹' K ∩ (slicePoint φ ⁻¹' N)ᶜ)))
  have hK' : IsCompact K' := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        ((hK.isClosed.preimage hsc).inter (isOpen_interior.preimage hsc).isClosed_compl)))
  obtain ⟨H, hH1, hH2, hH3⟩ := exists_push ha hb hab hK'
    (fun p hp => ⟨hp.1.1.1, hp.1.1.2.2, ⟨hp.1.2.1, hp.2.1⟩, hp.2.2.1⟩)
    (fun p hp hs => by
      have h1 : p.2 * (a p.1.1 - b (-p.1.1)) ≤ 2 * p.1.1 * (p.1.2 - b (-p.1.1)) := hp.2.2.1
      rw [hs, h.over_one, h.under_neg_one] at h1
      have hz : p.1.2 = 0 := le_antisymm hp.1.1.2.2 (by linarith)
      by_contra hne
      refine hp.2.2.2.2 (mem_interior_iff_mem_nhds.2 ?_)
      rw [show p = ((1, 0), p.2) from Prod.ext (Prod.ext hs hz) rfl]
      exact hend p.2 ⟨hp.1.2.1.lt_of_ne' hne, hp.1.2.2⟩)
    fun p hp hs => hneg p hs ⟨hp.1.2.1, hp.2.1⟩ hp.2.2.2.1
  -- the chart
  obtain ⟨B, hB, hBφ, -⟩ := exists_wideChart h.contDiff h.injOn h.det_ne_zero isOpen_univ
    (subset_univ _)
  let Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) (EuclideanSpace ℝ (Fin 3)) :=
    sliceHomeo.transOpenPartialHomeomorph
      ((B.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph liftHomeo)
  have hΨ : ∀ p, Ψ p = slicePoint φ p := fun p => by rw [← hBφ]; rfl
  have hΨs : ∀ p, p ∈ Ψ.source ↔ (p.2 / 2, p.2 / 2 - p.1.1) ∈ B.source := fun p => by
    simp [Ψ, sliceHomeo]
  have hsq : ∀ p : (ℝ × ℝ) × ℝ, p.1.1 ∈ Icc (0 : ℝ) 1 → p.1.1 - 1 ≤ p.2 → p.2 ≤ 2 * p.1.1 →
      p ∈ Ψ.source := fun p hs h1 h2 => (hΨs p).2 (hB (mem_square_of_slice hs h1 h2))
  -- the support
  obtain ⟨m', hm'⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hb).bddBelow
  let C : Set ((ℝ × ℝ) × ℝ) :=
    ((Icc 0 1 ×ˢ Icc m' 0) ×ˢ Icc (-1) 2) ∩ ({p | p.1.1 - 1 ≤ p.2} ∩ {p | p.2 ≤ 2 * p.1.1})
  have hC : IsCompact C := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have hCc : Convex ℝ C := by
    refine (((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)).inter
      (Convex.inter ?_ ?_)
    · intro x hx y hy α β hα hβ hαβ
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      nlinarith
    · intro x hx y hy α β hα hβ hαβ
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      nlinarith
  have hmove : ∀ p, H p ≠ p → p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 < 0 ∧
      p.2 ∈ Ioo (p.1.1 - 1) (2 * p.1.1) ∧ p ∈ C := fun p hp => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH2 p hp
    have h6 : p.2 < 2 * p.1.1 := by
      have hpos : 0 < a p.1.1 - b (-p.1.1) := by linarith [hab _ h1]
      refine lt_of_mul_lt_mul_right (h5.trans ?_) hpos.le
      have := (hab _ h1).1
      nlinarith [h1.1]
    exact ⟨h1, h3, ⟨h4, h6⟩, ⟨⟨Ioo_subset_Icc_self h1,
      (hm' ⟨-p.1.1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, rfl⟩).trans h2.le, h3.le⟩,
      by linarith [h1.1], by linarith [h1.2]⟩, h4.le, h6.le⟩
  obtain ⟨k, -, hk1, hk2⟩ := Ψ.symm.exists_homeomorph_homotopic_id hC hCc
    (fun p hp => hsq p hp.1.1.1 hp.2.1 hp.2.2) H fun p hp => by
      by_contra hne
      exact hp (hmove p hne).2.2.2
  have hk : ∀ p ∈ Ψ.source, k (slicePoint φ p) = slicePoint φ (H p) := fun p hp => by
    obtain ⟨h1, h2⟩ := hk1 (Ψ p) (Ψ.map_source hp)
    rw [Ψ.left_inv hp] at h2
    rw [← hΨ, ← hΨ, ← h2]
    exact (Ψ.right_inv h1).symm
  have htgt : ∀ x ∈ Ψ.target, ∃ p ∈ Ψ.source, slicePoint φ p = x := fun x hx =>
    ⟨_, Ψ.map_target hx, (hΨ _).symm.trans (Ψ.right_inv hx)⟩
  refine ⟨k, fun x hx => ?_, fun x => ?_, fun x hx => ?_, disjoint_left.2 ?_⟩
  · by_cases hxs : x ∈ Ψ.target
    · obtain ⟨p, hp, rfl⟩ := htgt x hxs
      rw [hk p hp]
      by_contra hne
      obtain ⟨h1, h2, h3, -⟩ := hmove p fun he => hne (by rw [he])
      exact hx ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    · exact hk2 x hxs
  · by_cases hxs : x ∈ Ψ.target
    · obtain ⟨p, hp, rfl⟩ := htgt x hxs
      rw [hk p hp, slicePoint_two, slicePoint_two, (hH1 p).1]
    · rw [hk2 x hxs]
  · obtain ⟨s, hs, u, hu, rfl⟩ := hx
    rw [exists_slicePoint_of_mem_band]
    set p : (ℝ × ℝ) × ℝ := ((s, (1 - u) * a s + u * b (-s)), 2 * ((1 - u) * s)) with hp
    have hps : p ∈ Ψ.source := (hΨs p).2 (hB (by
      have := model_mem_square hs hu
      convert this using 1
      refine Prod.ext ?_ ?_ <;> simp only [hp] <;> ring))
    rw [hk p hps]
    by_contra hne
    have := (hH2 p fun he => hne (by rw [he])).2.2.2.2
    simp only [hp] at this
    nlinarith
  · rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    obtain ⟨hs, hz, hw, hle⟩ := hp
    have hpos : 0 < a p.1.1 - b (-p.1.1) := by linarith [hab _ hs]
    obtain ⟨p', rfl⟩ := H.surjective p
    obtain ⟨h1, h2⟩ := hH1 p'
    rw [h1] at hs hz hw hle hpos
    have hw' : p'.2 ∈ Icc 0 (2 * p'.1.1) ∧
        p'.2 * (a p'.1.1 - b (-p'.1.1)) ≤ 2 * p'.1.1 * (p'.1.2 - b (-p'.1.1)) := by
      by_cases hm : H p' = p'
      · rw [hm] at hw hle
        exact ⟨hw, hle⟩
      · exact ⟨⟨hw.1.trans h2, (hmove p' hm).2.2.1.2.le⟩, (hH2 p' hm).2.2.2.2.le⟩
    have hps : p' ∈ Ψ.source :=
      hsq p' (Ioo_subset_Icc_self hs) (by linarith [hs.2, hw'.1.1]) hw'.1.2
    rw [← hk p' hps] at he
    obtain rfl := k.injective he
    have hbz : b (-p'.1.1) < p'.1.2 := by
      refine lt_of_le_of_ne ?_ fun hb0 => (hneg p' hs hw'.1 hx).2 ?_
      · have : 0 ≤ 2 * p'.1.1 * (p'.1.2 - b (-p'.1.1)) :=
          (mul_nonneg hw.1 hpos.le).trans hle
        linarith [nonneg_of_mul_nonneg_right this (by linarith [hs.1])]
      · have h3 := hw'.2
        rw [← hb0, sub_self, mul_zero] at h3 ⊢
        exact le_antisymm h3 (mul_nonneg hw'.1.1 (hb0 ▸ hpos.le))
    refine absurd (hH3 p' ⟨⟨⟨Ioo_subset_Icc_self hs, ?_, hz.le⟩, hw'.1.1,
      by linarith [hw'.1.2, hs.2]⟩, hw'.1.2, hw'.2, hx, fun hN => ?_⟩ hs hbz) (not_lt.2 hw.1)
    · exact (hm ⟨_, hx, rfl⟩).trans_eq (slicePoint_two p')
    · exact (interior_subset hN) hx ⟨p', ⟨hs, hz, hw'⟩, rfl⟩

end StatementNotions.StateSurfaceGuts

end
