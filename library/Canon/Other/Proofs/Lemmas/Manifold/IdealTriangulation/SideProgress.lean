import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeCusps

/-!
# Straightening the parameters along the sides of a face

The self-map of the standard triangle that moves every point along the lines parallel to the
nearest side so that, on each side, position becomes proportional to the parameter of the edge.
It is continuous, fixes the vertices, is injective on the triangle and, for a margin `e > 0`, is
the identity where all coordinates are at least `e`.
-/

noncomputable section

open Set

namespace Canon

/-- The point of the plane with given barycentric coordinates in the standard triangle. -/
def stdTriangleCombo (b : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  b 0 • stdTriangleVertex 0 + b 1 • stdTriangleVertex 1 + b 2 • stdTriangleVertex 2

/-- The coordinates of a point sum to one. -/
lemma sum_stdTriangleCoord (z : EuclideanSpace ℝ (Fin 2)) :
    stdTriangleCoord 0 z + stdTriangleCoord 1 z + stdTriangleCoord 2 z = 1 := by
  simp [stdTriangleCoord]
  ring

/-- Coordinates summing to one are those of their point. -/
lemma stdTriangleCoord_combo {b : Fin 3 → ℝ} (h : b 0 + b 1 + b 2 = 1) (j : Fin 3) :
    stdTriangleCoord j (stdTriangleCombo b) = b j := by
  fin_cases j <;> simp [stdTriangleCoord, stdTriangleCombo, stdTriangleVertex]
  linarith

/-- A point is determined by its coordinates. -/
lemma eq_of_stdTriangleCoord_eq {z y : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ j, stdTriangleCoord j z = stdTriangleCoord j y) : z = y := by
  have h1 := h 1
  have h2 := h 2
  simp [stdTriangleCoord] at h1 h2
  ext i
  fin_cases i <;> assumption

/-- The triangle is where all coordinates are non-negative. -/
lemma mem_stdTriangle_iff_coord {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ stdTriangle ↔ ∀ j, 0 ≤ stdTriangleCoord j z := by
  simp only [stdTriangle, mem_ofPred_eq, Fin.forall_fin_succ]
  simp [stdTriangleCoord]
  exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, by linarith⟩⟩

/-- The open triangle is where all coordinates are positive. -/
lemma mem_stdTriangleInterior_iff_coord {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ stdTriangleInterior ↔ ∀ j, 0 < stdTriangleCoord j z := by
  simp only [stdTriangleInterior, mem_ofPred_eq, Fin.forall_fin_succ]
  simp [stdTriangleCoord]
  exact ⟨fun ⟨a, b, c⟩ => ⟨by linarith, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, by linarith⟩⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The parameter of the edge along a side, counted from the first end of the side and extended by
constants. -/
def sideProgress (f : Fin T.numFaces) (k : Fin 3) : ℝ → ℝ :=
  IccExtend (zero_le_one' ℝ) fun s =>
    if T.sideParam f k 0 = 0 then T.sideParam f k s else 1 - T.sideParam f k s

/-- The progress along a side is continuous. -/
lemma continuous_sideProgress (f : Fin T.numFaces) (k : Fin 3) :
    Continuous (T.sideProgress f k) := by
  refine Continuous.Icc_extend' ?_
  have h := (T.continuousOn_sideParam f k).comp_continuous continuous_subtype_val fun s => s.2
  by_cases h0 : T.sideParam f k 0 = 0
  · exact h.congr fun s => (if_pos h0).symm
  · exact (continuous_const.sub h).congr fun s => (if_neg h0).symm

/-- The progress along a side on the closed interval. -/
lemma sideProgress_eq (f : Fin T.numFaces) (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.sideProgress f k s =
      if T.sideParam f k 0 = 0 then T.sideParam f k s else 1 - T.sideParam f k s :=
  IccExtend_of_mem _ _ hs

/-- The progress along a side runs from zero to one, injectively. -/
lemma sideProgress_spec (f : Fin T.numFaces) (k : Fin 3) :
    T.sideProgress f k 0 = 0 ∧ T.sideProgress f k 1 = 1 ∧
      InjOn (T.sideProgress f k) (Icc 0 1) ∧ MapsTo (T.sideProgress f k) (Icc 0 1) (Icc 0 1) ∧
        MapsTo (T.sideProgress f k) (Ioo 0 1) (Ioo 0 1) := by
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hbij, hends⟩ := T.sideParam_bijOn_and_ends f k
  have h₀ : T.sideProgress f k 0 = 0 := by
    rw [T.sideProgress_eq f k hl]
    rcases hends with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a]
  have h₁ : T.sideProgress f k 1 = 1 := by
    rw [T.sideProgress_eq f k hr]
    rcases hends with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  have hm : MapsTo (T.sideProgress f k) (Ioo 0 1) (Ioo 0 1) := fun s hs => by
    rw [T.sideProgress_eq f k (Ioo_subset_Icc_self hs)]
    have := hbij.mapsTo hs
    split_ifs
    exacts [this, ⟨by linarith [this.2], by linarith [this.1]⟩]
  refine ⟨h₀, h₁, fun s hs t ht e => ?_, fun s hs => ?_, hm⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht' <;>
      (try rw [h₀] at e) <;> (try rw [h₁] at e)
    · exact e
    · exact absurd e (hm ht').1.ne
    · exact e
    · exact absurd e (hm ht').2.ne'
    · exact absurd e (hm hs').1.ne'
    · exact absurd e (hm hs').2.ne
    · rw [T.sideProgress_eq f k hs, T.sideProgress_eq f k ht] at e
      refine hbij.injOn hs' ht' ?_
      split_ifs at e
      exacts [e, by linarith]
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    exacts [h₀.symm ▸ hl, h₁.symm ▸ hr, Ioo_subset_Icc_self (hm hs')]

/-- The displacement along the `k`-th side, supported in the sector along it. -/
def sideShift (f : Fin T.numFaces) (k : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a := max (stdTriangleCoord k z - stdTriangleCoord (k + 2) z) 0
  let b := max (stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z) 0
  (a + b) * T.sideProgress f k (b / (a + b)) - b

/-- The weight of the straightening at smallest coordinate `m`: one at the boundary, zero from
`e` on. -/
def marginWeight (e m : ℝ) : ℝ := max 0 (min 1 (1 - m / e))

/-- The straightened coordinates of a point of a face. -/
def straightCoord (e : ℝ) (f : Fin T.numFaces) (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 3) : ℝ :=
  stdTriangleCoord j z + marginWeight e (stdTriangleCoord (j + 1) z) * T.sideShift f (j + 2) z -
    marginWeight e (stdTriangleCoord (j + 2) z) * T.sideShift f j z

/-- The straightening of a face. -/
def straighten (e : ℝ) (f : Fin T.numFaces) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  stdTriangleCombo (T.straightCoord e f z)

/-- The weight is between zero and one. -/
lemma marginWeight_mem (e m : ℝ) : marginWeight e m ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The weight is one at the boundary. -/
lemma marginWeight_zero (e : ℝ) : marginWeight e 0 = 1 := by simp [marginWeight]

/-- The weight vanishes from the margin on. -/
lemma marginWeight_eq_zero {e m : ℝ} (he : 0 < e) (hm : e ≤ m) : marginWeight e m = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith [(one_le_div he).2 hm]))

/-- Moving from a parameter towards the progress by a fixed weight is injective on the interval,
keeps it and fixes its ends. -/
lemma blend_spec (f : Fin T.numFaces) (k : Fin 3) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (1 - l) * 0 + l * T.sideProgress f k 0 = 0 ∧ (1 - l) * 1 + l * T.sideProgress f k 1 = 1 ∧
      InjOn (fun t => (1 - l) * t + l * T.sideProgress f k t) (Icc 0 1) ∧
      MapsTo (fun t => (1 - l) * t + l * T.sideProgress f k t) (Icc 0 1) (Icc 0 1) := by
  obtain ⟨h₀, h₁, hi, hm, -⟩ := T.sideProgress_spec f k
  have hmono : StrictMonoOn (T.sideProgress f k) (Icc 0 1) :=
    (T.continuous_sideProgress f k).continuousOn.strictMonoOn_of_injOn_Icc zero_le_one
      (by rw [h₀, h₁]; exact zero_le_one) hi
  refine ⟨by rw [h₀]; ring, by rw [h₁]; ring, StrictMonoOn.injOn fun s hs t ht hst => ?_,
    fun t ht => ?_⟩
  · have := hmono hs ht hst
    rcases hl.1.eq_or_lt with h | h
    · simpa [← h] using hst
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hst.le (by linarith [hl.2]))
        (mul_lt_mul_of_pos_left this h)
  · have := hm ht
    constructor <;> nlinarith [hl.1, hl.2, ht.1, ht.2, this.1, this.2]

/-- The displacement is continuous. -/
lemma continuous_sideShift (f : Fin T.numFaces) (k : Fin 3) : Continuous (T.sideShift f k) := by
  have ha : Continuous fun z =>
      max (stdTriangleCoord k z - stdTriangleCoord (k + 2) z) 0 :=
    ((continuous_stdTriangleCoord k).sub (continuous_stdTriangleCoord _)).max continuous_const
  have hb : Continuous fun z =>
      max (stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z) 0 :=
    ((continuous_stdTriangleCoord _).sub (continuous_stdTriangleCoord _)).max continuous_const
  obtain ⟨-, -, -, hm, -⟩ := T.sideProgress_spec f k
  have hM : ∀ x, |T.sideProgress f k x| ≤ 1 := fun x => by
    have h := hm (projIcc 0 1 zero_le_one x).2
    rw [show T.sideProgress f k (projIcc 0 1 zero_le_one x : ℝ) = T.sideProgress f k x by
      simp [sideProgress, IccExtend, projIcc_val]] at h
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  exact ((continuous_mul_apply_div (T.continuous_sideProgress f k) hM).comp
    ((ha.add hb).prodMk hb)).sub hb

/-- The straightening is continuous. -/
lemma continuous_straighten (e : ℝ) (f : Fin T.numFaces) : Continuous (T.straighten e f) := by
  have hw : ∀ j, Continuous fun z => marginWeight e (stdTriangleCoord j z) := fun j =>
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_stdTriangleCoord j).div_const e)))
  have h : ∀ j, Continuous fun z => T.straightCoord e f z j := fun j =>
    ((continuous_stdTriangleCoord j).add ((hw _).mul (T.continuous_sideShift f _))).sub
      ((hw _).mul (T.continuous_sideShift f _))
  exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
    ((h 2).smul continuous_const)

/-- The coordinates of the straightened point. -/
lemma stdTriangleCoord_straighten (e : ℝ) (f : Fin T.numFaces) (z : EuclideanSpace ℝ (Fin 2))
    (j : Fin 3) : stdTriangleCoord j (T.straighten e f z) = T.straightCoord e f z j := by
  refine stdTriangleCoord_combo ?_ j
  have := sum_stdTriangleCoord z
  simp only [straightCoord, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  linarith

/-- In the closed sector along a side the straightening keeps the coordinate at the opposite
vertex and moves along the side towards the progress by the weight of the margin. -/
lemma straighten_coord_of_mem (e : ℝ) (f : Fin T.numFaces) {k : Fin 3}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleClosedSector k) :
    ∀ m a b t, m = stdTriangleCoord (k + 2) z → a = stdTriangleCoord k z - m →
      b = stdTriangleCoord (k + 1) z - m →
      t = (1 - marginWeight e m) * (b / (a + b)) +
        marginWeight e m * T.sideProgress f k (b / (a + b)) →
      stdTriangleCoord (k + 2) (T.straighten e f z) = m ∧
      stdTriangleCoord k (T.straighten e f z) = m + (a + b) * (1 - t) ∧
      stdTriangleCoord (k + 1) (T.straighten e f z) = m + (a + b) * t := by
  rintro m a b t rfl rfl rfl rfl
  have hk : ∀ j : Fin 3, j + 1 + 2 = j ∧ j + 2 + 2 = j + 1 ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j := by decide
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hk k
  obtain ⟨-, h₁, h₂⟩ := hz
  have s₁ : T.sideShift f (k + 1) z = 0 := by
    simp only [sideShift, e₁, e₃]
    rw [max_eq_right (b := (0 : ℝ)) (a := stdTriangleCoord (k + 2) z - stdTriangleCoord k z)
      (by linarith)]
    rcases eq_or_ne (max (stdTriangleCoord (k + 1) z - stdTriangleCoord k z) 0) 0 with h | h
    · simp [h]
    · simp [(T.sideProgress_spec f (k + 1)).1]
  have s₂ : T.sideShift f (k + 2) z = 0 := by
    simp only [sideShift, e₂, e₄]
    rw [max_eq_right (b := (0 : ℝ)) (a := stdTriangleCoord (k + 2) z - stdTriangleCoord (k + 1) z)
      (by linarith)]
    rcases eq_or_ne (max (stdTriangleCoord k z - stdTriangleCoord (k + 1) z) 0) 0 with h | h
    · simp [h]
    · simp [div_self h, (T.sideProgress_spec f (k + 2)).2.1]
  simp only [T.stdTriangleCoord_straighten, straightCoord, e₁, e₂, e₃, e₄, s₁, s₂]
  have s₀ : T.sideShift f k z =
      (stdTriangleCoord k z - stdTriangleCoord (k + 2) z +
        (stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z)) *
        T.sideProgress f k ((stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z) /
          (stdTriangleCoord k z - stdTriangleCoord (k + 2) z +
            (stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z))) -
        (stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z) := by
    simp only [sideShift, max_eq_left (sub_nonneg.2 h₁), max_eq_left (sub_nonneg.2 h₂)]
  rw [s₀]
  set a := stdTriangleCoord k z - stdTriangleCoord (k + 2) z with ha
  set b := stdTriangleCoord (k + 1) z - stdTriangleCoord (k + 2) z with hb
  have hab : (a + b) * (b / (a + b)) = b := by
    rcases eq_or_ne (a + b) 0 with h | h
    · rw [h, zero_mul]
      linarith [sub_nonneg.2 h₁, sub_nonneg.2 h₂]
    · field_simp
  simp only [mul_zero, add_zero, sub_zero]
  refine ⟨trivial, ?_, ?_⟩
  · linear_combination (1 - marginWeight e (stdTriangleCoord (k + 2) z)) * hab + ha + hb
  · linear_combination -(1 - marginWeight e (stdTriangleCoord (k + 2) z)) * hab - hb

/-- On a side the straightened point has the progress as position. -/
lemma straighten_sidePath (e : ℝ) (f : Fin T.numFaces) (k : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.straighten e f (sidePath k s) = sidePath k (T.sideProgress f k s) := by
  have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide
  obtain ⟨n₁, n₂, n₃⟩ := hne k
  have c₂ : stdTriangleCoord (k + 2) (sidePath k s) = 0 := by
    simp [stdTriangleCoord_sidePath, n₂, n₃]
  have c₀ : stdTriangleCoord k (sidePath k s) = 1 - s := by simp [stdTriangleCoord_sidePath]
  have c₁ : stdTriangleCoord (k + 1) (sidePath k s) = s := by simp [stdTriangleCoord_sidePath, n₁]
  obtain ⟨a, b, c⟩ := T.straighten_coord_of_mem e f (k := k)
    ⟨sidePath_mem_stdTriangle k hs, by rw [c₂, c₀]; linarith [hs.2],
      by rw [c₂, c₁]; exact hs.1⟩ 0 (1 - s) s _ c₂.symm (by rw [c₀]; ring) (by rw [c₁]; ring) rfl
  rw [show 1 - s + s = 1 by ring, div_one, one_mul, zero_add, marginWeight_zero, sub_self,
    zero_mul, zero_add, one_mul] at b c
  refine eq_of_stdTriangleCoord_eq fun j => ?_
  rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
  · simp [b, stdTriangleCoord_sidePath]
  · simp [c, stdTriangleCoord_sidePath, n₁]
  · simp [a, stdTriangleCoord_sidePath, n₂, n₃]

/-- The straightening fixes the vertices. -/
lemma straighten_vertex (e : ℝ) (f : Fin T.numFaces) (n : Fin 3) :
    T.straighten e f (stdTriangleVertex n) = stdTriangleVertex n := by
  have := T.straighten_sidePath e f n (left_mem_Icc.2 zero_le_one)
  rw [(T.sideProgress_spec f n).1, show sidePath n 0 = stdTriangleVertex n by simp [sidePath]]
    at this
  exact this

/-- In a closed sector the straightening moves the position along the side by an injective map
of the unit interval that depends on the coordinate at the opposite vertex only. -/
lemma exists_position_map (e : ℝ) (f : Fin T.numFaces) (k : Fin 3) (m : ℝ) :
    ∃ h : ℝ → ℝ, InjOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) (Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
      ∀ z ∈ stdTriangleClosedSector k, stdTriangleCoord (k + 2) z = m →
        stdTriangleCoord (k + 2) (T.straighten e f z) = m ∧
        stdTriangleCoord k (T.straighten e f z) =
          m + (stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m) *
            (1 - h ((stdTriangleCoord (k + 1) z - m) /
              (stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m))) ∧
        stdTriangleCoord (k + 1) (T.straighten e f z) =
          m + (stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m) *
            h ((stdTriangleCoord (k + 1) z - m) /
              (stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m)) := by
  obtain ⟨h₀, h₁, hi, hm⟩ := T.blend_spec f k (marginWeight_mem e m)
  refine ⟨_, hi, hm, h₀, h₁, fun z hz hzm => ?_⟩
  have := T.straighten_coord_of_mem e f hz m _ _ _ hzm.symm rfl rfl rfl
  rwa [show stdTriangleCoord k z - m + (stdTriangleCoord (k + 1) z - m) =
    stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m by ring] at this

/-- The straightening keeps each closed sector. -/
lemma straighten_mem_closedSector (e : ℝ) (f : Fin T.numFaces) {k : Fin 3}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ stdTriangleClosedSector k) :
    T.straighten e f z ∈ stdTriangleClosedSector k := by
  obtain ⟨h, -, hm, -, -, hc⟩ := T.exists_position_map e f k (stdTriangleCoord (k + 2) z)
  obtain ⟨e₂, e₀, e₁⟩ := hc z hz rfl
  obtain ⟨ht, h₁, h₂⟩ := hz
  set m := stdTriangleCoord (k + 2) z
  set s := stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m with hs
  have hp := hm (show (stdTriangleCoord (k + 1) z - m) / s ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩)
  have hm0 := (mem_stdTriangle_iff_coord.1 ht) (k + 2)
  have p₀ : 0 ≤ s * (1 - h ((stdTriangleCoord (k + 1) z - m) / s)) :=
    mul_nonneg (by linarith) (by linarith [hp.2])
  have p₁ : 0 ≤ s * h ((stdTriangleCoord (k + 1) z - m) / s) := mul_nonneg (by linarith) hp.1
  refine ⟨mem_stdTriangle_iff_coord.2 fun j => ?_, by linarith, by linarith⟩
  rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl <;>
    linarith

/-- The straightening keeps the triangle. -/
lemma straighten_mem_stdTriangle (e : ℝ) (f : Fin T.numFaces) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangle) : T.straighten e f z ∈ stdTriangle := by
  obtain ⟨k, hk⟩ := exists_mem_stdTriangleClosedSector hz
  exact (T.straighten_mem_closedSector e f hk).1

/-- The straightening keeps the open triangle. -/
lemma straighten_mem_interior (e : ℝ) (f : Fin T.numFaces) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ stdTriangleInterior) : T.straighten e f z ∈ stdTriangleInterior := by
  obtain ⟨k, hk⟩ := exists_mem_stdTriangleClosedSector (stdTriangleInterior_subset hz)
  obtain ⟨-, h₁, h₂⟩ := T.straighten_mem_closedSector e f hk
  obtain ⟨e₂, -, -⟩ := T.straighten_coord_of_mem e f hk _ _ _ _ rfl rfl rfl rfl
  have hm := (mem_stdTriangleInterior_iff_coord.1 hz) (k + 2)
  refine mem_stdTriangleInterior_iff_coord.2 fun j => ?_
  rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl <;>
    linarith

/-- The straightening is the identity where all coordinates are at least the margin. -/
lemma straighten_eq_self {e : ℝ} (he : 0 < e) (f : Fin T.numFaces)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ j, e ≤ stdTriangleCoord j z) :
    T.straighten e f z = z :=
  eq_of_stdTriangleCoord_eq fun j => by
    rw [T.stdTriangleCoord_straighten, straightCoord, marginWeight_eq_zero he (hz _),
      marginWeight_eq_zero he (hz _)]
    ring

/-- The straightening is injective on the triangle. -/
theorem straighten_injOn (e : ℝ) (f : Fin T.numFaces) :
    InjOn (T.straighten e f) stdTriangle := by
  intro z hz y hy he
  have same : ∀ k (z y : EuclideanSpace ℝ (Fin 2)), z ∈ stdTriangleClosedSector k →
      y ∈ stdTriangleClosedSector k → T.straighten e f z = T.straighten e f y → z = y := by
    intro k z y hz hy he
    set m := stdTriangleCoord (k + 2) z with hm
    obtain ⟨h, hi, -, -, -, hc⟩ := T.exists_position_map e f k m
    have hmy : stdTriangleCoord (k + 2) y = m := by
      obtain ⟨_, -, -, -, -, hc'⟩ := T.exists_position_map e f k (stdTriangleCoord (k + 2) y)
      rw [← (hc' y hy rfl).1, ← he, (hc z hz rfl).1]
    obtain ⟨-, a₀, a₁⟩ := hc z hz rfl
    obtain ⟨-, b₀, b₁⟩ := hc y hy hmy
    rw [he] at a₀ a₁
    obtain ⟨-, h₁, h₂⟩ := hz
    obtain ⟨-, g₁, g₂⟩ := hy
    set s := stdTriangleCoord k z + stdTriangleCoord (k + 1) z - 2 * m with hs
    set t := stdTriangleCoord k y + stdTriangleCoord (k + 1) y - 2 * m with ht
    have hst : s = t := by linarith
    have hb : stdTriangleCoord (k + 1) z = stdTriangleCoord (k + 1) y := by
      rcases (show 0 ≤ s by linarith).eq_or_lt with h' | h'
      · linarith
      · have key : h ((stdTriangleCoord (k + 1) z - m) / s) =
            h ((stdTriangleCoord (k + 1) y - m) / t) :=
          mul_left_cancel₀ h'.ne' (by rw [hst] at a₁ ⊢; linarith)
        have := hi ⟨div_nonneg (by linarith) h'.le, (div_le_one h').2 (by linarith)⟩
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ key
        rw [← hst, div_left_inj' h'.ne'] at this
        linarith
    refine eq_of_stdTriangleCoord_eq fun j => ?_
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k
      with rfl | rfl | rfl <;> linarith
  obtain ⟨k, hk⟩ := exists_mem_stdTriangleClosedSector hz
  obtain ⟨j, hj⟩ := exists_mem_stdTriangleClosedSector hy
  suffices y ∈ stdTriangleClosedSector k from same k z y hk this he
  by_contra hyk
  obtain ⟨-, c₁, c₂⟩ := he ▸ T.straighten_mem_closedSector e f hk
  obtain ⟨h, hi, hm', h0, h1, hc⟩ := T.exists_position_map e f j (stdTriangleCoord (j + 2) y)
  obtain ⟨b₂, b₀, b₁⟩ := hc y hj rfl
  obtain ⟨hty, g₁, g₂⟩ := hj
  set m := stdTriangleCoord (j + 2) y with hm
  set s := stdTriangleCoord j y + stdTriangleCoord (j + 1) y - 2 * m with hs
  set t := (stdTriangleCoord (j + 1) y - m) / s with ht
  -- on the boundary of its sector the point is fixed
  obtain ⟨e₁, e₂, e₃, e₄⟩ := (show ∀ i : Fin 3, i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 ∧
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i by decide) j
  rcases (show 0 ≤ s by linarith).eq_or_lt with hs0 | hs0
  · rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) k j with rfl | rfl | rfl
    · exact hyk ⟨hty, g₁, g₂⟩
    · exact hyk ⟨hty, by rw [e₁]; linarith, by rw [e₁, e₃]; linarith⟩
    · exact hyk ⟨hty, by rw [e₂]; linarith, by rw [e₂, e₄]; linarith⟩
  have htI : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hs0.le, (div_le_one hs0).2 (by linarith)⟩
  have hts : s * t = stdTriangleCoord (j + 1) y - m := by
    rw [ht]
    field_simp
  have hp := hm' htI
  rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) k j with rfl | rfl | rfl
  · exact hyk ⟨hty, g₁, g₂⟩
  · rw [e₁] at c₁ c₂
    rw [e₃] at c₂
    have : t = 1 := hi htI (right_mem_Icc.2 zero_le_one) (by rw [h1]; nlinarith [hp.2])
    rw [this] at hts
    exact hyk ⟨hty, by rw [e₁]; linarith, by rw [e₁, e₃]; linarith⟩
  · rw [e₂] at c₁ c₂
    rw [e₄] at c₂
    have : t = 0 := hi htI (left_mem_Icc.2 zero_le_one) (by rw [h0]; nlinarith [hp.1])
    rw [this] at hts
    exact hyk ⟨hty, by rw [e₂]; linarith, by rw [e₂, e₄]; linarith⟩

/-- A straightened point is near a vertex when the point is near it. -/
lemma exists_coord_straighten_gt (e : ℝ) (f : Fin T.numFaces) (n : Fin 3) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ z ∈ stdTriangle, 1 - ε < stdTriangleCoord n z →
      1 - η < stdTriangleCoord n (T.straighten e f z) := by
  set K := stdTriangle ∩ {z | stdTriangleCoord n (T.straighten e f z) ≤ 1 - η}
  have hK : IsCompact K := isCompact_stdTriangle.inter_right
    (isClosed_le ((continuous_stdTriangleCoord n).comp (T.continuous_straighten e f))
      continuous_const)
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z hz _ => not_le.1 fun hle => h.subset ⟨hz, hle⟩⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn h (continuous_stdTriangleCoord n).continuousOn
  have hlt : stdTriangleCoord n z₀ < 1 := by
    by_contra hge
    have hnn := mem_stdTriangle_iff_coord.1 hz₀.1
    have hsum := sum_stdTriangleCoord z₀
    have : z₀ = stdTriangleVertex n := eq_of_stdTriangleCoord_eq fun j => by
      rw [stdTriangleCoord_vertex]
      have := hnn 0; have := hnn 1; have := hnn 2
      fin_cases n <;> fin_cases j <;> simp at hge ⊢ <;> linarith
    have h' : stdTriangleCoord n (T.straighten e f z₀) ≤ 1 - η := hz₀.2
    rw [this, T.straighten_vertex e, stdTriangleCoord_vertex, if_pos rfl] at h'
    linarith
  refine ⟨1 - stdTriangleCoord n z₀, by linarith, fun z hz hn => not_le.1 fun hle => ?_⟩
  have := hmax (show z ∈ K from ⟨hz, hle⟩)
  simp only [mem_ofPred_eq] at this
  linarith

end IdealTriangulation

end Canon

end
