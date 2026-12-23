import Canon.Lemmas.Surface.AxisTrack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A track with a branching switch

In the plane without `(-2, 0)`, `(-1, 0)` and `(1, 0)` take the axis and the half parabola
`y = x ^ 2`, `0 ≤ x`.  At the origin three arcs meet tangentially.  The complement has three
components: the lower half-plane, the region above, and the cusped wedge between axis and
parabola.  Their doubles are the plane without three, two and two points.

## Main results

* `BranchTrack.exists_arcs`: the local shape of the carrier.
* `BranchTrack.eulerCharacteristic_component_neg`: every double has negative Euler characteristic.
-/

open Filter Set Topology Real

noncomputable section

namespace BranchTrack

open AxisTrack Surface.TrackDouble

/-- The removed points of the axis. -/
abbrev removed : Finset ℝ := {-2, -1, 1}

/-- The punctured plane. -/
abbrev space : TopologicalSpace.Opens Plane := punctured removed

/-- The upper branch, continued by the axis: the graph of this function. -/
def height (t : ℝ) : ℝ := max t 0 ^ 2

theorem height_of_nonneg {t : ℝ} (h : 0 ≤ t) : height t = t ^ 2 := by simp [height, h]

theorem height_of_nonpos {t : ℝ} (h : t ≤ 0) : height t = 0 := by simp [height, h]

theorem continuous_height : Continuous height := (continuous_id.max continuous_const).pow 2

/-- The axis and the half parabola. -/
def carrier : Set space := {x | (x : Plane) 1 = 0 ∨ (x : Plane) 1 = height ((x : Plane) 0)}

theorem continuous_coord (i : Fin 2) : Continuous fun x : space => (x : Plane) i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem isClosed_carrier : IsClosed carrier :=
  (isClosed_eq (continuous_coord 1) continuous_const).union
    (isClosed_eq (continuous_coord 1) (continuous_height.comp (continuous_coord 0)))

/-- The switch. -/
def origin : space := ⟨pt 0, by
  rintro ⟨a, ha, e⟩
  have : a = 0 := by simpa [pt] using congrArg (fun q : Plane => q 0) e
  simp [this] at ha⟩

/-! ### Local shape -/

/-- Off the origin the carrier has two arcs, and at it three. -/
theorem exists_arcs {x : space} (hx : x ∈ carrier) : ∃ (U : Set space) (n : ℕ)
    (c : Fin n → ℝ → Plane) (v : Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ {origin} ⊆ {x} ∧
      chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      (∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)) ∧
      (x ≠ origin → n = 2) ∧ (x = origin → n = 3) := by
  by_cases hx0 : x = origin
  · subst hx0
    let e : Fin 3 → ℝ := ![1 / 2, -(1 / 2), 1 / 2]
    let k : Fin 3 → ℝ := ![0, 0, 1 / 4]
    let c : Fin 3 → ℝ → Plane := fun i t =>
      t • (e i • (!₂[1, 0] : Plane)) + t ^ 2 • (!₂[0, k i] : Plane)
    have he (i : Fin 3) : e i ≠ 0 := by fin_cases i <;> norm_num [e]
    have hd (i : Fin 3) (t : ℝ) : deriv (c i) t =
        e i • (!₂[1, 0] : Plane) + (2 * t) • (!₂[0, k i] : Plane) := by
      have h := ((hasDerivAt_id t).smul_const (e i • (!₂[1, 0] : Plane))).add
        ((hasDerivAt_pow 2 t).smul_const (!₂[0, k i] : Plane))
      simpa [c, Pi.add_def] using h.deriv
    have hc0 (i : Fin 3) (t : ℝ) : (c i t) 0 = t * e i := by simp [c]
    have hc1 (i : Fin 3) (t : ℝ) : (c i t) 1 = t ^ 2 * k i := by simp [c]
    refine ⟨{y | |(y : Plane) 0| < 1 / 2 ∧ |(y : Plane) 1| < 1 / 2}, 3, c, !₂[1, 0],
      (isOpen_lt (continuous_coord 0).abs continuous_const).inter
        (isOpen_lt (continuous_coord 1).abs continuous_const),
      by simp [origin, pt], by rw [chartAt_source]; exact subset_univ _, inter_subset_right,
      ?_, fun i => ⟨?_, ?_, ?_, ?_, e i, ?_⟩, ?_, ⟨0, 1, ?_⟩, fun h => (h rfl).elim,
      fun _ => rfl⟩
    · ext q
      constructor
      · rintro ⟨y, ⟨hy, h0, h1⟩, rfl⟩
        rw [chartAt_apply, chartAt_apply]
        rcases lt_trichotomy ((y : Plane) 0) 0 with hn | hn | hn
        · have hy1 : (y : Plane) 1 = 0 := hy.elim id fun h => h.trans (height_of_nonpos hn.le)
          refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, -2 * (y : Plane) 0, ?_, ?_⟩)
          · rw [abs_of_neg hn] at h0; exact ⟨by linarith, by linarith⟩
          · ext j; fin_cases j <;> simp [c, e, k, hy1]; ring
        · have hy1 : (y : Plane) 1 = 0 := hy.elim id fun h => h.trans (height_of_nonpos hn.le)
          refine mem_insert_iff.2 (Or.inl ?_)
          ext j; fin_cases j <;> simp [origin, pt, hn, hy1]
        · have ht : 2 * (y : Plane) 0 ∈ Ioo (0 : ℝ) 1 :=
            ⟨by linarith, by rw [abs_of_pos hn] at h0; linarith⟩
          rcases hy with hy | hy
          · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, 2 * (y : Plane) 0, ht, ?_⟩)
            ext j; fin_cases j <;> simp [c, e, k, hy]; ring
          · rw [height_of_nonneg hn.le] at hy
            refine mem_insert_of_mem _ (mem_iUnion.2 ⟨2, 2 * (y : Plane) 0, ht, ?_⟩)
            ext j; fin_cases j <;> simp [c, e, k, hy] <;> ring
      · intro hq
        rw [chartAt_apply] at hq
        rcases mem_insert_iff.1 hq with rfl | hq
        · exact ⟨origin, ⟨Or.inl (by simp [origin, pt]), by simp [origin, pt]⟩, rfl⟩
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
          have hb0 : |(c i t) 0| < 1 / 2 := by
            rw [hc0]; fin_cases i <;> simp [e, abs_mul, abs_of_pos ht.1] <;> linarith [ht.2]
          have hb1 : |(c i t) 1| < 1 / 2 := by
            have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
            rw [hc1]; fin_cases i <;> simp [k]; nlinarith
          have hm : c i t ∈ space := by
            rintro ⟨a, ha, h⟩
            have h' : |(c i t) 0| = |a| := by rw [← h]; simp [pt]
            simp only [removed, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
              mem_singleton_iff] at ha
            rcases ha with rfl | rfl | rfl <;> norm_num [h'] at hb0
          refine ⟨⟨c i t, hm⟩, ⟨?_, hb0, hb1⟩, rfl⟩
          fin_cases i
          · exact Or.inl (by simp [c, k])
          · exact Or.inl (by simp [c, k])
          · refine Or.inr ?_
            show (c 2 t) 1 = height ((c 2 t) 0)
            rw [hc0, hc1, height_of_nonneg (by simp [e]; linarith [ht.1])]
            simp [e, k]; ring
    · ext j; fin_cases j <;> simp [c, chartAt_apply, origin, pt]
    · exact (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
    · intro t h
      rw [hd] at h
      simpa [he i] using congrArg (fun q : Plane => q 0) h
    · intro t _ t' _ h
      have h' := congrArg (fun q : Plane => q 0) h
      simpa [hc0, he i] using h'
    · rw [hd]; simp
    · intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have h0 := congrArg (fun q : Plane => q 0) h
      have h1 := congrArg (fun q : Plane => q 1) h
      simp [hc0] at h0
      simp [hc1] at h1
      fin_cases i <;> fin_cases j <;> simp [e, k] at h0 h1 hij <;>
        nlinarith [ht.1, ht'.1, pow_pos ht.1 2, pow_pos ht'.1 2]
    · rw [hd, hd]
      simpa [e] using SameRay.refl ((2 : ℝ)⁻¹ • (!₂[1, 0] : Plane))
  -- off the origin: a graph
  have hne : (x : Plane) 0 ≠ 0 := by
    intro h
    have h1 : (x : Plane) 1 = 0 := hx.elim id fun hh => hh.trans (height_of_nonpos h.le)
    refine hx0 (Subtype.ext ?_)
    ext j; fin_cases j <;> simp [origin, pt, h, h1]
  have key {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {O : Set Plane} (hO : IsOpen O) (hxO : (x : Plane) ∈ O)
      (hO0 : ∀ q ∈ O, q 0 ≠ 0)
      (hK : ∀ y : space, (y : Plane) ∈ O → (y ∈ carrier ↔ (y : Plane) 1 = g ((y : Plane) 0))) :
      ∃ (U : Set space) (n : ℕ) (c : Fin n → ℝ → Plane) (v : Plane),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ {origin} ⊆ {x} ∧
        chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
        (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
          InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
        Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
        (∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)) ∧
        (x ≠ origin → n = 2) ∧ (x = origin → n = 3) := by
    obtain ⟨U, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_arcs_of_graph (K := carrier) hg
      (hO.inter space.isOpen) inter_subset_right (fun y hy => hK y hy.1) (x := x) ⟨hxO, x.2⟩ hx
    exact ⟨U, 2, c, _, h1, h2, h3, fun y hy => absurd (by rw [hy.2]; simp [origin, pt])
      (hO0 _ (h4 hy.1).1), h5, h6, h7, h8, fun _ => rfl, fun h => absurd h hx0⟩
  have hp : IsOpen {q : Plane | 0 < q 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  rcases lt_or_gt_of_ne hne with hn | hn
  · refine key (g := fun _ => 0) contDiff_const (O := {q | q 0 < 0})
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const) hn
      (fun q hq => ne_of_lt hq) fun y hy => ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
    exact h'.trans (height_of_nonpos (le_of_lt hy))
  rcases hx with hx | hx
  · refine key (g := fun _ => 0) contDiff_const (O := {q | 0 < q 0} ∩ {q | q 1 < q 0 ^ 2})
      (hp.inter (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2)))
      ⟨hn, by show (x : Plane) 1 < _; rw [hx]; positivity⟩
      (fun q hq => ne_of_gt hq.1) fun y hy => ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
    exact absurd (h'.trans (height_of_nonneg (le_of_lt hy.1))) (ne_of_lt hy.2)
  · refine key (g := fun t => t ^ 2) (contDiff_id.pow 2)
      (O := {q | 0 < q 0} ∩ {q | 0 < q 1})
      (hp.inter (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous))
      ⟨hn, by show (0 : ℝ) < (x : Plane) 1; rw [hx, height_of_nonneg hn.le]; positivity⟩
      (fun q hq => ne_of_gt hq.1) fun y hy => ?_
    show _ ↔ (y : Plane) 1 = ((y : Plane) 0) ^ 2
    rw [← height_of_nonneg (le_of_lt hy.1)]
    exact ⟨fun h => h.resolve_left (ne_of_gt hy.2), Or.inr⟩

/-! ### Transverse vectors -/

theorem small_slope {a t u ε : ℝ} (hε : 0 ≤ ε) (hεa : ε * (1 + |a|) ≤ 1 / 8) (hε1 : ε ≤ 1 / 8)
    (hu : |u| ≤ ε * ε) (hut : |u| ≤ |t| * ε) : |2 * a * u + u ^ 2| ≤ |t| * (1 / 2) := by
  have h1 : |a| * |u| ≤ |a| * (|t| * ε) := mul_le_mul_of_nonneg_left hut (abs_nonneg a)
  have h2 : |t| * (ε * (1 + |a|)) ≤ |t| * (1 / 8) :=
    mul_le_mul_of_nonneg_left hεa (abs_nonneg t)
  have h3 : |u| * |u| ≤ ε * (|t| * ε) :=
    mul_le_mul (hu.trans (mul_le_of_le_one_left hε (by linarith))) hut (abs_nonneg u) hε
  have h4 : |t| * (ε * ε) ≤ |t| * (1 / 8 * (1 / 8)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hε1 hε1 hε (by norm_num)) (abs_nonneg t)
  have h5 : 0 ≤ |t| * ε := mul_nonneg (abs_nonneg t) hε
  calc |2 * a * u + u ^ 2| ≤ |2 * a * u| + |u ^ 2| := abs_add_le _ _
    _ ≤ |t| * (1 / 2) := by
      rw [abs_mul, abs_mul, abs_two, abs_pow]
      nlinarith

theorem big_square {a u ε : ℝ} (hε : 0 ≤ ε) (hεa : ε * (1 + |a|) ≤ 1 / 8) (hε1 : ε ≤ a ^ 2 / 16)
    (hu : |u| ≤ ε * ε) : a ^ 2 / 2 ≤ (a + u) ^ 2 := by
  rw [← sq_abs a] at hε1
  have h1 : ε * ε ≤ ε * (|a| ^ 2 / 16) := mul_le_mul_of_nonneg_left hε1 hε
  have h2 : ε * (1 + |a|) * |a| ≤ 1 / 8 * |a| := mul_le_mul_of_nonneg_right hεa (abs_nonneg a)
  have h3 : 0 ≤ ε * |a| := mul_nonneg hε (abs_nonneg a)
  have hsmall : |u| ≤ |a| / 4 := by nlinarith [abs_nonneg a]
  have h4 : |a| * |u| ≤ |a| * (|a| / 4) := mul_le_mul_of_nonneg_left hsmall (abs_nonneg a)
  have h5 := neg_abs_le (a * u)
  rw [abs_mul] at h5
  nlinarith [sq_nonneg u, sq_abs a]

/-- Vertical vectors cross the carrier. -/
theorem isTransverse_vertical {x : space} (hx : x ∈ carrier) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsTransverse carrier x (normalVec σ) := by
  set a := (x : Plane) 0 with ha
  have hb : (x : Plane) 1 = 0 ∨ (0 ≤ a ∧ (x : Plane) 1 = a ^ 2) := by
    rcases hx with h | h
    · exact Or.inl h
    · rcases le_total a 0 with h' | h'
      · exact Or.inl (h.trans (height_of_nonpos h'))
      · exact Or.inr ⟨h', h.trans (height_of_nonneg h')⟩
  let ε : ℝ := if a = 0 then 1 / 8 else min (1 / (8 * (1 + |a|))) (a ^ 2 / 16)
  have hε : 0 < ε := by
    simp only [ε]; split_ifs with h
    · norm_num
    · exact lt_min (by positivity) (by positivity)
  have hε8 : ε * (1 + |a|) ≤ 1 / 8 := by
    simp only [ε]; split_ifs with h
    · simp [h]
    · have := mul_le_mul_of_nonneg_right (min_le_left (1 / (8 * (1 + |a|))) (a ^ 2 / 16))
        (show (0 : ℝ) ≤ 1 + |a| by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
  refine isTransverse_of_forall hε fun t ht htε w hw y hy e => ?_
  have hεle : ε ≤ 1 / 8 := by nlinarith [abs_nonneg a]
  have hcoord (i : Fin 2) : |w i - (normalVec σ) i| < ε := by
    rw [dist_eq_norm] at hw
    have := PiLp.norm_apply_le (w - normalVec σ) i
    rw [Real.norm_eq_abs] at this
    simpa using this.trans_lt hw
  have h0 : |w 0| < ε := by simpa [normalVec] using hcoord 0
  have h1 : |w 1 - σ| < ε := by simpa [normalVec] using hcoord 1
  have hw1 : 1 / 2 < |w 1| ∧ |w 1| < 2 := by
    have := abs_lt.1 h1
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  have e0 : (y : Plane) 0 = a + t * w 0 := by rw [e]; simp [ha]
  have e1 : (y : Plane) 1 = (x : Plane) 1 + t * w 1 := by rw [e]; simp
  have hpos : 0 < |t| * (1 / 2) := by positivity
  have htw : |t| * (1 / 2) < |t * w 1| := by
    rw [abs_mul]; exact mul_lt_mul_of_pos_left hw1.1 (abs_pos.2 ht)
  have hfar : a ≠ 0 → |t * w 1| < a ^ 2 / 4 := fun h => by
    have hε' : ε ≤ a ^ 2 / 16 := by simp only [ε, if_neg h]; exact min_le_right _ _
    rw [abs_mul]
    nlinarith [abs_nonneg t, hw1.2, sq_nonneg a]
  have hy' : (y : Plane) 1 = 0 ∨ (0 ≤ a + t * w 0 ∧ (y : Plane) 1 = (a + t * w 0) ^ 2) := by
    rcases hy with h | h
    · exact Or.inl h
    · rw [e0] at h
      rcases le_total (a + t * w 0) 0 with h' | h'
      · exact Or.inl (h.trans (height_of_nonpos h'))
      · exact Or.inr ⟨h', h.trans (height_of_nonneg h')⟩
  have htw0 : |t * w 0| ≤ ε * ε := by
    rw [abs_mul]; exact mul_le_mul htε.le h0.le (abs_nonneg _) hε.le
  -- on the same branch the slope of the segment is too steep
  have hsame : |2 * a * (t * w 0) + (t * w 0) ^ 2| ≤ |t| * (1 / 2) :=
    small_slope hε.le hε8 hεle htw0 (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0.le (abs_nonneg t))
  rcases hb with hb | ⟨ha0, hb⟩
  · rw [hb, zero_add] at e1
    rcases hy' with h | ⟨-, h⟩
    · rw [e1] at h; rw [h] at htw; simp at htw; linarith
    · rw [e1] at h
      by_cases ha' : a = 0
      · rw [ha', zero_add] at h
        simp only [ha', mul_zero, zero_mul, zero_add] at hsame
        rw [h] at htw
        linarith
      · have hbig : a ^ 2 / 2 ≤ (a + t * w 0) ^ 2 :=
          big_square hε.le hε8 (by simp only [ε, if_neg ha']; exact min_le_right _ _) htw0
        have := le_abs_self (t * w 1)
        nlinarith [hfar ha', sq_nonneg a]
  · rw [hb] at e1
    rcases hy' with h | ⟨-, h⟩
    · by_cases ha' : a = 0
      · rw [h, ha'] at e1; simp at e1
        rcases e1 with e1 | e1
        · exact ht e1
        · rw [e1] at hw1; norm_num at hw1
      · have := hfar ha'
        have h' : t * w 1 = -(a ^ 2) := by linarith
        rw [h', abs_neg, abs_of_nonneg (sq_nonneg a)] at this
        nlinarith [sq_nonneg a]
    · have h' : t * w 1 = 2 * a * (t * w 0) + (t * w 0) ^ 2 := by linarith [h]
      rw [h'] at htw
      linarith

/-! ### The three regions -/

/-- Below the axis. -/
def lower : Set space := half removed (-1)

/-- Above axis and parabola. -/
def top : Set space := {x | height ((x : Plane) 0) < (x : Plane) 1}

/-- The wedge between axis and parabola. -/
def wedge : Set space :=
  {x | 0 < (x : Plane) 0 ∧ 0 < (x : Plane) 1 ∧ (x : Plane) 1 < (x : Plane) 0 ^ 2}

theorem isOpen_lower : IsOpen lower :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_coord 1))

theorem isOpen_top : IsOpen top :=
  isOpen_lt (continuous_height.comp (continuous_coord 0)) (continuous_coord 1)

theorem isOpen_wedge : IsOpen wedge :=
  (isOpen_lt continuous_const (continuous_coord 0)).inter
    ((isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt (continuous_coord 1) ((continuous_coord 0).pow 2)))

theorem lower_lt {x : space} (h : x ∈ lower) : (x : Plane) 1 < 0 := by
  have h' : 0 < (-1 : ℝ) * (x : Plane) 1 := h
  linarith

theorem height_nonneg (t : ℝ) : 0 ≤ height t := sq_nonneg _

theorem subset_compl {x : space} (h : x ∈ lower ∨ x ∈ top ∨ x ∈ wedge) : x ∉ carrier := by
  rintro (hc | hc) <;> rcases h with h | h | ⟨h0, h1, h2⟩
  · exact (lower_lt h).ne hc
  · exact absurd hc (ne_of_gt ((height_nonneg _).trans_lt h))
  · exact h1.ne' hc
  · exact ((lower_lt h).trans_le (height_nonneg _)).ne hc
  · exact (ne_of_gt h) hc
  · exact absurd (hc.trans (height_of_nonneg h0.le)) h2.ne

/-- The plane shear that levels the upper boundary. -/
def level (q : Plane) : Plane := !₂[q 0, q 1 - height (q 0)]

/-- The inverse of `level`. -/
def unlevel (q : Plane) : Plane := !₂[q 0, q 1 + height (q 0)]

/-- The inverse of the straightening of the wedge to a strip. -/
def unstrip (q : Plane) : Plane := !₂[q 0, q 1 * q 0 ^ 2]

theorem continuous_level : Continuous level :=
  continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
      (continuous_height.comp (EuclideanSpace.proj (0 : Fin 2)).continuous))

theorem continuous_unlevel : Continuous unlevel :=
  continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      (continuous_height.comp (EuclideanSpace.proj (0 : Fin 2)).continuous))

theorem continuous_unstrip : Continuous unstrip :=
  continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2))

theorem mem_space_of_height {q : Plane} (h : q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1 ∧ q 0 ≠ 1)) :
    q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  simp [pt] at h ha
  rcases ha with rfl | rfl | rfl <;> simp at h

theorem ne_of_mem_space {x : space} (h : (x : Plane) 1 = 0) :
    (x : Plane) 0 ≠ -2 ∧ (x : Plane) 0 ≠ -1 ∧ (x : Plane) 0 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;>
    exact x.2 ⟨(x : Plane) 0, by simp [e], by ext i; fin_cases i <;> simp [pt, h]⟩

theorem isPreconnected_of_eq {R : Set space} {f : Plane → Plane} (hf : Continuous f)
    {C : Set Plane} (hC : Convex ℝ C) (h : Subtype.val '' R = f '' C) : IsPreconnected R :=
  Topology.IsInducing.subtypeVal.isPreconnected_image.1
    ((congrArg IsPreconnected h).mpr (hC.isPreconnected.image f hf.continuousOn))

theorem convex_above : Convex ℝ {q : Plane | 0 < q 1} := by
  simpa using convex_half (σ := 1)

theorem convex_strip : Convex ℝ {q : Plane | 0 < q 0 ∧ q 1 ∈ Ioo (0 : ℝ) 1} :=
  ((convex_Ioi 0).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo 0 1).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

theorem isPreconnected_top : IsPreconnected top := by
  refine isPreconnected_of_eq continuous_unlevel convex_above ?_
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨level x, by simpa [level] using (show height _ < _ from hx),
      by ext i; fin_cases i <;> simp [level, unlevel]⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : 0 < p 1 := hp
    have h1 : 0 < (unlevel p) 1 := by simp [unlevel]; linarith [height_nonneg (p 0)]
    exact ⟨⟨_, mem_space_of_height (Or.inl h1.ne')⟩, by
      show height ((unlevel p) 0) < (unlevel p) 1
      simp [unlevel, hp'], rfl⟩

theorem isPreconnected_wedge : IsPreconnected wedge := by
  refine isPreconnected_of_eq continuous_unstrip convex_strip ?_
  ext q
  constructor
  · rintro ⟨x, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨!₂[(x : Plane) 0, (x : Plane) 1 / (x : Plane) 0 ^ 2], ⟨by simpa using h0, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by positivity, (div_lt_one (by positivity)).2 h2⟩
    · ext i; fin_cases i <;> simp [unstrip]; field_simp
  · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    have hpos : 0 < (unstrip p) 1 := by simp [unstrip]; positivity
    refine ⟨⟨_, mem_space_of_height (Or.inl hpos.ne')⟩,
      ⟨by simpa [unstrip] using h0, hpos, ?_⟩, rfl⟩
    show (unstrip p) 1 < (unstrip p) 0 ^ 2
    simp [unstrip]; nlinarith [pow_pos h0 2]

theorem component_eq {K R R' : Set space} (hR : IsOpen R) (hR' : IsOpen R')
    (hd : Disjoint R R') (hc : IsPreconnected R) (hsub : R ⊆ K) (hcover : K ⊆ R ∪ R') {x : space}
    (hx : x ∈ R) : connectedComponentIn K x = R :=
  Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union hR hR' hd
      ((connectedComponentIn_subset _ _).trans hcover) ⟨x, mem_connectedComponentIn (hsub hx), hx⟩)
    (hc.subset_connectedComponentIn hx hsub)

theorem compl_subset (x : space) (hx : x ∉ carrier) : x ∈ lower ∨ x ∈ top ∨ x ∈ wedge := by
  simp only [carrier, mem_ofPred_eq, not_or] at hx
  rcases lt_or_gt_of_ne hx.1 with h | h
  · exact Or.inl (show (0 : ℝ) < -1 * (x : Plane) 1 by linarith)
  rcases lt_or_gt_of_ne hx.2 with h' | h'
  · refine Or.inr (Or.inr ?_)
    rcases le_or_gt ((x : Plane) 0) 0 with h0 | h0
    · rw [height_of_nonpos h0] at h'; linarith
    · exact ⟨h0, h, by rwa [height_of_nonneg h0.le] at h'⟩
  · exact Or.inr (Or.inl h')

theorem not_mem_top_wedge {x : space} (h : x ∈ wedge) : x ∉ top := fun h' => by
  have h'' : height ((x : Plane) 0) < (x : Plane) 1 := h'
  rw [height_of_nonneg h.1.le] at h''
  linarith [h.2.2]

/-! ### The doubles -/

theorem mem_closed_of_startsIn {R Y : Set space} (hY : IsClosed Y) (hRY : R ⊆ Y)
    {p : space × Plane} (hp : StartsIn p R) : p.1 ∈ Y :=
  hY.mem_of_tendsto (tendsto_ray_nhds p) (hp.mono fun _ h => hRY h)

theorem startsIn_of_forall {R : Set space} {x : space} {v : Plane}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y : space, (y : Plane) = x + t • v → y ∈ R) :
    StartsIn (x, v) R := by
  filter_upwards [h, eventually_mem x v] with t ht hm
  rw [coe_ray x v t hm]
  exact ht _ rfl

theorem eulerCharacteristic_lower :
    AlgebraicTopology.eulerCharacteristic (Double carrier lower) = -2 := by
  let T : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1 ∧ q 0 ≠ 1)}
  let e : {x : space // (x : Plane) 1 ≤ 0} ≃ₜ ↥(T ∩ {q | 0 ≤ q 1}) :=
    { toFun := fun x => ⟨turn (-1) x.1, by
        refine ⟨?_, by simpa [turn] using x.2⟩
        by_cases h : (x.1 : Plane) 1 = 0
        · exact Or.inr (by simpa [turn] using ne_of_mem_space h)
        · exact Or.inl (by simpa [turn] using h)⟩
      invFun := fun q => ⟨⟨turn (-1) q, mem_space_of_height (by simpa [turn, T] using q.2.1)⟩,
        by simpa [turn] using q.2.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (turn_turn (Or.inr rfl) _))
      right_inv := fun q => Subtype.ext (turn_turn (Or.inr rfl) _)
      continuous_toFun := by exact (continuous_turn.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by exact
        ((continuous_turn.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfModel
    (τ := carrier) (R := lower) (Y := {x : space | (x : Plane) 1 ≤ 0})
    (fun x _ W hW => exists_isPreconnected_inter (Φ := id) (Ψ := id) isOpen_univ continuousOn_id
      continuous_id (convex_half (σ := -1)) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => Iff.rfl) trivial hW)
    (fun p => mem_closed_of_startsIn (isClosed_le (continuous_coord 1) continuous_const)
      (fun y hy => (lower_lt hy).le) p.2.1)
    (fun x => ⟨normalVec (-1), startsIn_normalVec (Or.inr rfl)
      (by have : (x.1 : Plane) 1 ≤ 0 := x.2; linarith), by
      rcases lt_or_eq_of_le (show (x.1 : Plane) 1 ≤ 0 from x.2) with h | h
      · exact Or.inl (show (0 : ℝ) < -1 * (x.1 : Plane) 1 by linarith)
      · exact Or.inr ⟨Or.inl h, isTransverse_vertical (Or.inl h) (Or.inr rfl)⟩⟩)
    (T := T) (fun q h => Or.inl h) e (fun x => by
      show x.1 ∈ carrier ↔ (turn (-1) (x.1 : Plane)) 1 = 0
      refine ⟨fun h => ?_, fun h => Or.inl (by simpa [turn] using h)⟩
      rcases h with h | h
      · simp [turn, h]
      · have : (x.1 : Plane) 1 ≤ 0 := x.2
        have := height_nonneg ((x.1 : Plane) 0)
        simp [turn]; linarith))]
  exact eulerCharacteristic_thricePunctured (by norm_num) (by norm_num) fun _ => Iff.rfl

theorem eulerCharacteristic_top :
    AlgebraicTopology.eulerCharacteristic (Double carrier top) = -1 := by
  let T : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ -2 ∧ q 0 ≠ -1)}
  let e : {x : space // height ((x : Plane) 0) ≤ (x : Plane) 1} ≃ₜ ↥(T ∩ {q | 0 ≤ q 1}) :=
    { toFun := fun x => ⟨level x.1, by
        refine ⟨?_, by simpa [level] using x.2⟩
        by_cases h : (x.1 : Plane) 1 = height ((x.1 : Plane) 0)
        · rcases le_or_gt ((x.1 : Plane) 0) 0 with h0 | h0
          · have h' := ne_of_mem_space (h.trans (height_of_nonpos h0))
            exact Or.inr ⟨by simpa [level] using h'.1, by simpa [level] using h'.2.1⟩
          · exact Or.inr ⟨by simp [level]; linarith, by simp [level]; linarith⟩
        · exact Or.inl (by simpa [level, sub_eq_zero] using h)⟩
      invFun := fun q => ⟨⟨unlevel q, mem_space_of_height (by
          have hq : (0 : ℝ) ≤ (q : Plane) 1 := q.2.2
          have := height_nonneg ((q : Plane) 0)
          by_cases h1 : (q : Plane) 1 + height ((q : Plane) 0) = 0
          · obtain ⟨h2, h3⟩ : (q : Plane) 1 = 0 ∧ height ((q : Plane) 0) = 0 :=
              ⟨by linarith, by linarith⟩
            have h4 : (q : Plane) 0 ≤ 0 := by simpa [height] using h3
            obtain ⟨h5, h6⟩ := q.2.1.resolve_left fun h => h h2
            exact Or.inr ⟨by simpa [unlevel] using h5, by simpa [unlevel] using h6,
              by simp [unlevel]; linarith⟩
          · exact Or.inl (by simpa [unlevel] using h1))⟩, by simpa [unlevel] using q.2.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        ext i; fin_cases i <;> simp [level, unlevel]))
      right_inv := fun q => Subtype.ext (by ext i; fin_cases i <;> simp [level, unlevel])
      continuous_toFun := by exact (continuous_level.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by exact
        ((continuous_unlevel.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfModel
    (τ := carrier) (R := top) (Y := {x : space | height ((x : Plane) 0) ≤ (x : Plane) 1})
    (fun x _ W hW => exists_isPreconnected_inter (Φ := level) (Ψ := unlevel)
      (C := {q | 0 < q 1}) isOpen_univ continuous_level.continuousOn
      continuous_unlevel convex_above
      (fun q _ => by ext i; fin_cases i <;> simp [level, unlevel])
      (fun q _ => by ext i; fin_cases i <;> simp [level, unlevel])
      (fun y _ => by simp [top, level]) trivial hW)
    (fun p => mem_closed_of_startsIn
      (isClosed_le (continuous_height.comp (continuous_coord 0)) (continuous_coord 1))
      (fun y (hy : height _ < _) => le_of_lt hy) p.2.1)
    (fun x => ⟨normalVec 1, startsIn_of_forall (by
        filter_upwards [self_mem_nhdsWithin] with t ht y hy
        have ht' : (0 : ℝ) < t := ht
        have hx : height ((x.1 : Plane) 0) ≤ (x.1 : Plane) 1 := x.2
        show height ((y : Plane) 0) < (y : Plane) 1
        rw [hy]; simp [normalVec]; linarith), by
      rcases lt_or_eq_of_le (show height ((x.1 : Plane) 0) ≤ (x.1 : Plane) 1 from x.2) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Or.inr h.symm, isTransverse_vertical (Or.inr h.symm) (Or.inl rfl)⟩⟩)
    (T := T) (fun q h => Or.inl h) e (fun x => by
      show x.1 ∈ carrier ↔ (level (x.1 : Plane)) 1 = 0
      have hx : height ((x.1 : Plane) 0) ≤ (x.1 : Plane) 1 := x.2
      have := height_nonneg ((x.1 : Plane) 0)
      refine ⟨fun h => ?_, fun h => Or.inr (by simpa [level, sub_eq_zero] using h)⟩
      rcases h with h | h <;> simp [level] <;> linarith))]
  exact eulerCharacteristic_twicePunctured (by norm_num) fun _ => Iff.rfl

/-- The map that opens the wedge up to a half-plane. -/
def spread (q : Plane) : Plane :=
  q 0 • !₂[cos (π * (q 1 / q 0 ^ 2)), sin (π * (q 1 / q 0 ^ 2))]

/-- The inverse of `spread`. -/
def fanIn (q : Plane) : Plane := unstrip !₂[‖q‖, arccos (q 0 / ‖q‖) / π]

theorem norm_spread {q : Plane} (h : 0 ≤ q 0) : ‖spread q‖ = q 0 := by
  simp [spread, norm_smul, EuclideanSpace.norm_eq, abs_of_nonneg h]

theorem fanIn_spread {q : Plane} (h : 0 < q 0) (h0 : 0 ≤ q 1) (h1 : q 1 ≤ q 0 ^ 2) :
    fanIn (spread q) = q := by
  have hs : q 1 / q 0 ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h1
  have hdiv : (spread q) 0 / q 0 = cos (π * (q 1 / q 0 ^ 2)) := by
    simp [spread]; field_simp
  have h2 : arccos ((spread q) 0 / q 0) = π * (q 1 / q 0 ^ 2) := by
    rw [hdiv, arccos_cos (by positivity)
      (by nlinarith [pi_pos, show (0 : ℝ) ≤ q 1 / q 0 ^ 2 by positivity])]
  ext i
  fin_cases i
  · simp [fanIn, unstrip, norm_spread h.le]
  · simp [fanIn, unstrip, h2, norm_spread h.le]; field_simp

theorem spread_fanIn {q : Plane} (hq : q ≠ 0) (h : 0 ≤ q 1) : spread (fanIn q) = q := by
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hb : -1 ≤ q 0 / ‖q‖ ∧ q 0 / ‖q‖ ≤ 1 := by
    rw [le_div_iff₀ hn, div_le_one hn]
    constructor <;> nlinarith [sq_nonneg (q 1)]
  have hang : π * ((fanIn q) 1 / (fanIn q) 0 ^ 2) = arccos (q 0 / ‖q‖) := by
    simp [fanIn, unstrip]; field_simp
  have h0 : (fanIn q) 0 = ‖q‖ := by simp [fanIn, unstrip]
  have hsin : sin (arccos (q 0 / ‖q‖)) = q 1 / ‖q‖ := by
    rw [sin_arccos]
    refine (Real.sqrt_eq_iff_mul_self_eq (by nlinarith [hb.1, hb.2])
      (div_nonneg h hn.le)).2 ?_
    field_simp; linarith
  rw [spread, hang, h0]
  ext i
  fin_cases i <;> simp [cos_arccos hb.1 hb.2, hsin] <;> field_simp

theorem eulerCharacteristic_wedge :
    AlgebraicTopology.eulerCharacteristic (Double carrier wedge) = -1 := by
  let T : Set Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ 0 ∧ q 0 ≠ 1)}
  let Y : Set space :=
    {x | 0 < (x : Plane) 0 ∧ 0 ≤ (x : Plane) 1 ∧ (x : Plane) 1 ≤ (x : Plane) 0 ^ 2}
  have hbd (x : Y) : x.1 ∈ carrier ↔ (spread x.1) 1 = 0 := by
    obtain ⟨h0, h1, h2⟩ := x.2
    have hle : π * ((x.1 : Plane) 1 / (x.1 : Plane) 0 ^ 2) ≤ π :=
      mul_le_of_le_one_right pi_pos.le ((div_le_one (by positivity)).2 h2)
    constructor
    · rintro (h | h)
      · simp [spread, h]
      · rw [height_of_nonneg h0.le] at h
        simp [spread, h, div_self (pow_ne_zero 2 h0.ne')]
    · intro h
      by_contra hc
      simp only [carrier, mem_ofPred_eq, not_or, height_of_nonneg h0.le] at hc
      have hpos : 0 < π * ((x.1 : Plane) 1 / (x.1 : Plane) 0 ^ 2) :=
        mul_pos pi_pos (div_pos (lt_of_le_of_ne h1 (Ne.symm hc.1)) (by positivity))
      have hlt : π * ((x.1 : Plane) 1 / (x.1 : Plane) 0 ^ 2) < π := mul_lt_of_lt_one_right pi_pos
        ((div_lt_one (by positivity)).2 (lt_of_le_of_ne h2 hc.2))
      have := sin_pos_of_pos_of_lt_pi hpos hlt
      simp [spread, h0.ne'] at h
      linarith
  have hto (x : Y) : spread x.1 ∈ T ∩ {q | 0 ≤ q 1} := by
    obtain ⟨h0, h1, h2⟩ := x.2
    have h01 : 0 ≤ (spread (x.1 : Plane)) 1 := by
      simp [spread]
      exact mul_nonneg h0.le (sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (mul_le_of_le_one_right pi_pos.le ((div_le_one (by positivity)).2 h2)))
    refine ⟨?_, h01⟩
    by_cases h : (spread (x.1 : Plane)) 1 = 0
    · have hn : ‖spread (x.1 : Plane)‖ = (x.1 : Plane) 0 := norm_spread h0.le
      refine Or.inr ⟨fun e => ?_, fun e => ?_⟩
      · have : spread (x.1 : Plane) = 0 := by ext i; fin_cases i <;> simp [e, h]
        rw [this, norm_zero] at hn; linarith
      · have hp : spread (x.1 : Plane) = pt 1 := by ext i; fin_cases i <;> simp [pt, e, h]
        have hx : (x.1 : Plane) = pt 1 := by
          rw [← fanIn_spread h0 h1 h2, hp]
          ext i; fin_cases i <;> simp [fanIn, unstrip, pt, EuclideanSpace.norm_eq]
        exact x.1.2 ⟨1, by simp [removed], hx.symm⟩
    · exact Or.inl h
  have hne (q : ↥(T ∩ {q | 0 ≤ q 1})) : (q : Plane) ≠ 0 := fun e => by
    rcases q.2.1 with h | ⟨h, -⟩ <;> simp [e] at h
  have hfrom (q : ↥(T ∩ {q | 0 ≤ q 1})) : 0 < (fanIn q) 0 ∧ 0 ≤ (fanIn q) 1 ∧
      (fanIn q) 1 ≤ (fanIn q) 0 ^ 2 := by
    have hn : 0 < ‖(q : Plane)‖ := norm_pos_iff.2 (hne q)
    simp [fanIn, unstrip, hn]
    exact ⟨by have := arccos_nonneg ((q : Plane) 0 / ‖(q : Plane)‖); positivity,
      (div_le_one pi_pos).2 (arccos_le_pi _)⟩
  have hmem (q : ↥(T ∩ {q | 0 ≤ q 1})) : fanIn q ∈ space := by
    refine mem_space_of_height ?_
    obtain ⟨h0, -, -⟩ := hfrom q
    by_cases h : (fanIn q) 1 = 0
    · refine Or.inr ⟨by linarith, by linarith, fun e => ?_⟩
      have := spread_fanIn (hne q) q.2.2
      rcases q.2.1 with hT | ⟨-, hT⟩ <;> rw [← this] at hT <;>
        exact hT (by simp [spread, h, e])
    · exact Or.inl h
  have hc : Continuous fun x : Y => spread x.1 := by
    have hd : Continuous fun x : Y => π * ((x.1 : Plane) 1 / (x.1 : Plane) 0 ^ 2) :=
      continuous_const.mul (((continuous_coord 1).comp continuous_subtype_val).div
        (((continuous_coord 0).comp continuous_subtype_val).pow 2)
        fun x => pow_ne_zero 2 x.2.1.ne')
    exact ((continuous_coord 0).comp continuous_subtype_val).smul
      (continuous_vec₂ (continuous_cos.comp hd) (continuous_sin.comp hd))
  have hc' : Continuous fun q : ↥(T ∩ {q | 0 ≤ q 1}) => fanIn q :=
    continuous_unstrip.comp (continuous_vec₂ (continuous_norm.comp continuous_subtype_val)
      ((continuous_arccos.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        continuous_subtype_val).div (continuous_norm.comp continuous_subtype_val)
          fun q => norm_ne_zero_iff.2 (hne q))).div_const π))
  let e : Y ≃ₜ ↥(T ∩ {q | 0 ≤ q 1}) :=
    { toFun := fun x => ⟨spread x.1, hto x⟩
      invFun := fun q => ⟨⟨fanIn q, hmem q⟩, hfrom q⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (fanIn_spread x.2.1 x.2.2.1 x.2.2.2))
      right_inv := fun q => Subtype.ext (spread_fanIn (hne q) q.2.2)
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := (hc'.subtype_mk _).subtype_mk _ }
  have hp : IsOpen {q : Plane | 0 < q 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorphOfModel
    (τ := carrier) (R := wedge) (Y := Y)
    (fun x hx W hW => exists_isPreconnected_inter (O := {q : Plane | 0 < q 0})
      (Φ := fun q => !₂[q 0, q 1 / q 0 ^ 2]) (Ψ := unstrip)
      (C := {q | 0 < q 0 ∧ q 1 ∈ Ioo (0 : ℝ) 1}) hp
      (fun q hq => (ContinuousAt.continuousWithinAt (by
        have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous.continuousAt (x := q)
        have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous.continuousAt (x := q)
        exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => by
          fin_cases i
          · simpa using h0
          · simpa using h1.div₀ (h0.pow 2) (pow_ne_zero 2 (ne_of_gt hq))))))
      continuous_unstrip convex_strip
      (fun q (hq : 0 < q 0) => by ext i; fin_cases i <;> simp [unstrip]; field_simp)
      (fun q (hq : 0 < (unstrip q) 0) => by
        have hq' : 0 < q 0 := by simpa [unstrip] using hq
        ext i; fin_cases i <;> simp [unstrip]; field_simp)
      (fun y (hy : 0 < (y : Plane) 0) => by
        simp [wedge, hy, div_lt_one (pow_pos hy 2), div_pos_iff_of_pos_right (pow_pos hy 2)])
      hx.1 hW)
    (fun p => by
      obtain ⟨h0, h1, h2⟩ := mem_closed_of_startsIn
        (Y := {x : space | 0 ≤ (x : Plane) 0 ∧ 0 ≤ (x : Plane) 1 ∧
          (x : Plane) 1 ≤ (x : Plane) 0 ^ 2})
        ((isClosed_le continuous_const (continuous_coord 0)).inter
          ((isClosed_le continuous_const (continuous_coord 1)).inter
            (isClosed_le (continuous_coord 1) ((continuous_coord 0).pow 2))))
        (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩) p.2.1
      refine ⟨lt_of_le_of_ne h0 fun e => ?_, h1, h2⟩
      refine not_startsIn_cusp (R := wedge) (fun y hy => hy.2) (x := p.1.1) ?_ p.1.2 p.2.1
      rw [← e] at h2
      ext i; fin_cases i <;> simp [pt, ← e]; linarith)
    (fun x => by
      obtain ⟨h0, h1, h2⟩ := x.2
      have hsq : 0 < (x.1 : Plane) 0 ^ 2 := by positivity
      by_cases h : (x.1 : Plane) 1 = (x.1 : Plane) 0 ^ 2
      · refine ⟨normalVec (-1), startsIn_of_forall ?_, ?_⟩
        · filter_upwards [Ioo_mem_nhdsGT hsq] with t ht y hy
          show 0 < (y : Plane) 0 ∧ 0 < (y : Plane) 1 ∧ (y : Plane) 1 < (y : Plane) 0 ^ 2
          rw [hy]; simp [normalVec, h]
          exact ⟨h0, ht.2, ht.1⟩
        · have hx : x.1 ∈ carrier := Or.inr (h.trans (height_of_nonneg h0.le).symm)
          exact Or.inr ⟨hx, isTransverse_vertical hx (Or.inr rfl)⟩
      · have hlt : 0 < (x.1 : Plane) 0 ^ 2 - (x.1 : Plane) 1 :=
          sub_pos.2 (lt_of_le_of_ne h2 h)
        refine ⟨normalVec 1, startsIn_of_forall ?_, ?_⟩
        · filter_upwards [Ioo_mem_nhdsGT hlt] with t ht y hy
          show 0 < (y : Plane) 0 ∧ 0 < (y : Plane) 1 ∧ (y : Plane) 1 < (y : Plane) 0 ^ 2
          rw [hy]; simp [normalVec]
          exact ⟨h0, by linarith [ht.1], by linarith [ht.2]⟩
        · rcases lt_or_eq_of_le h1 with h' | h'
          · exact Or.inl ⟨h0, h', lt_of_le_of_ne h2 h⟩
          · exact Or.inr ⟨Or.inl h'.symm, isTransverse_vertical (Or.inl h'.symm) (Or.inl rfl)⟩)
    (T := T) (fun q h => Or.inl h) e hbd)]
  exact eulerCharacteristic_twicePunctured zero_lt_one fun _ => Iff.rfl

/-- The double of every component of the complement has negative Euler characteristic. -/
theorem eulerCharacteristic_component_neg {x : space} (hx : x ∉ carrier) :
    AlgebraicTopology.eulerCharacteristic
      (Double carrier (connectedComponentIn carrierᶜ x)) < 0 := by
  rcases compl_subset x hx with h | h | h
  · rw [component_eq (K := carrierᶜ) isOpen_lower (isOpen_top.union isOpen_wedge)
      (Set.disjoint_left.2 fun y hy hy' => ?_) isPreconnected_half
      (fun y hy => subset_compl (Or.inl hy)) (fun y hy => compl_subset y hy) h,
      eulerCharacteristic_lower]
    · norm_num
    · have := lower_lt hy
      rcases hy' with hy' | hy'
      · have hy'' : height ((y : Plane) 0) < (y : Plane) 1 := hy'
        linarith [height_nonneg ((y : Plane) 0)]
      · linarith [hy'.2.1]
  · rw [component_eq (K := carrierᶜ) isOpen_top (isOpen_lower.union isOpen_wedge)
      (Set.disjoint_left.2 fun y hy hy' => ?_) isPreconnected_top
      (fun y hy => subset_compl (Or.inr (Or.inl hy))) (fun y hy => ?_) h, eulerCharacteristic_top]
    · norm_num
    · rcases hy' with hy' | hy'
      · have := lower_lt hy'
        have hy'' : height ((y : Plane) 0) < (y : Plane) 1 := hy
        linarith [height_nonneg ((y : Plane) 0)]
      · exact not_mem_top_wedge hy' hy
    · rcases compl_subset y hy with h' | h' | h'
      exacts [Or.inr (Or.inl h'), Or.inl h', Or.inr (Or.inr h')]
  · rw [component_eq (K := carrierᶜ) isOpen_wedge (isOpen_lower.union isOpen_top)
      (Set.disjoint_left.2 fun y hy hy' => ?_) isPreconnected_wedge
      (fun y hy => subset_compl (Or.inr (Or.inr hy))) (fun y hy => ?_) h,
      eulerCharacteristic_wedge]
    · norm_num
    · rcases hy' with hy' | hy'
      · linarith [lower_lt hy', hy.2.1]
      · exact not_mem_top_wedge hy hy'
    · rcases compl_subset y hy with h' | h' | h'
      exacts [Or.inr (Or.inl h'), Or.inr (Or.inr h'), Or.inl h']

end BranchTrack
