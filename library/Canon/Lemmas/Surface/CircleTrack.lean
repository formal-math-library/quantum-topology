import Canon.Lemmas.Surface.AxisTrack
import Canon.Surface.TrainTrack
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A closed branch

The unit circle in the plane without `(0, 0)`, `(1/2, 0)` and `(2, 0)` is a train track without
switches.  The inversion in the circle exchanges its two sides, so the double of each side is the
whole punctured plane, of Euler characteristic `-2`.

## Main results

* `CircleTrack.exists_trainTrack`: the unit circle is a train track.
-/

open Filter Set Topology Real
open scoped InnerProductSpace NNReal

noncomputable section

namespace CircleTrack

open AxisTrack Surface.TrackDouble

/-- The removed points of the axis. -/
abbrev removed : Finset ℝ := {0, 1 / 2, 2}

/-- The punctured plane. -/
abbrev space : TopologicalSpace.Opens Plane := punctured removed

/-- The unit circle. -/
def carrier : Set space := {x | ‖(x : Plane)‖ = 1}

/-- The open side of the circle with sign `σ`: the inner one for `σ = 1`. -/
def region (σ : ℝ) : Set space := {x | 0 < σ * (1 - ‖(x : Plane)‖)}

/-- A quarter turn. -/
def turnLeft (q : Plane) : Plane := !₂[-q 1, q 0]

/-- A point of the plane is in the space exactly when it is none of the three removed points. -/
theorem mem_space_iff {q : Plane} :
    q ∈ space ↔ q 1 ≠ 0 ∨ (q 0 ≠ 0 ∧ q 0 ≠ 1 / 2 ∧ q 0 ≠ 2) := by
  change q ∉ pt '' ↑removed ↔ _
  constructor
  · intro h
    by_cases h1 : q 1 = 0
    · have key (a : ℝ) (ha : a ∈ removed) : q 0 ≠ a := fun e =>
        h ⟨a, ha, by ext i; fin_cases i <;> simp [pt, e, h1]⟩
      exact Or.inr ⟨key 0 (by simp), key _ (by simp), key 2 (by simp)⟩
    · exact Or.inl h1
  · rintro h ⟨a, ha, rfl⟩
    simp [removed] at ha
    rcases ha with rfl | rfl | rfl <;> simp [pt] at h

/-- The open ring between the radii one half and two lies in the space. -/
theorem mem_space_of_norm {q : Plane} (h0 : 1 / 2 < ‖q‖) (h2 : ‖q‖ < 2) : q ∈ space := by
  rintro ⟨a, ha, rfl⟩
  simp [removed] at ha
  rw [norm_pt] at h0 h2
  rcases ha with rfl | rfl | rfl
  · norm_num at h0
  · norm_num at h0
  · norm_num at h2

/-- No point of the space is the origin. -/
theorem norm_pos (x : space) : 0 < ‖(x : Plane)‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have := mem_space_iff.1 x.2
  simp [h] at this

/-- The distance from the origin is continuous on the space. -/
theorem continuous_norm_coe : Continuous fun x : space => ‖(x : Plane)‖ :=
  continuous_norm.comp continuous_subtype_val

/-- The circle is closed in the space. -/
theorem isClosed_carrier : IsClosed carrier := isClosed_eq continuous_norm_coe continuous_const

/-- The circle is compact. -/
theorem isCompact_carrier : IsCompact carrier := by
  have heq : Subtype.val '' carrier = Metric.sphere (0 : Plane) 1 := by
    ext q
    rw [mem_sphere_zero_iff_norm]
    refine ⟨?_, fun h => ⟨⟨q, mem_space_of_norm (by rw [h]; norm_num) (by rw [h]; norm_num)⟩, h,
        rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx
  exact IsInducing.subtypeVal.isCompact_iff.2 (heq ▸ isCompact_sphere 0 1)

/-- The inner product with a quarter turn of a vector, in coordinates. -/
theorem inner_turnLeft (n y : Plane) : ⟪turnLeft n, y⟫_ℝ = -n 1 * y 0 + n 0 * y 1 := by
  simp [turnLeft, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The inner product of two vectors, in coordinates. -/
theorem inner_eq (n y : Plane) : ⟪n, y⟫_ℝ = n 0 * y 0 + n 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The squared norm, in coordinates. -/
theorem norm_sq_eq (q : Plane) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

/-- A unit vector and its quarter turn form an orthonormal basis. -/
theorem decomp {n : Plane} (hn : ‖n‖ = 1) (y : Plane) :
    ⟪n, y⟫_ℝ • n + ⟪turnLeft n, y⟫_ℝ • turnLeft n = y ∧
      ‖y‖ ^ 2 = ⟪n, y⟫_ℝ ^ 2 + ⟪turnLeft n, y⟫_ℝ ^ 2 := by
  have h : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_eq, hn, one_pow]
  rw [inner_turnLeft, inner_eq, norm_sq_eq]
  refine ⟨?_, by linear_combination (-(y 0 ^ 2) - y 1 ^ 2) * h⟩
  ext i
  fin_cases i <;> simp [turnLeft]
  · linear_combination y 0 * h
  · linear_combination y 1 * h

/-- The coordinates of a combination of a unit vector and its quarter turn. -/
theorem combination {n : Plane} (hn : ‖n‖ = 1) (a b : ℝ) :
    ⟪n, a • n + b • turnLeft n⟫_ℝ = a ∧ ⟪turnLeft n, a • n + b • turnLeft n⟫_ℝ = b ∧
      ‖a • n + b • turnLeft n‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h : n 0 ^ 2 + n 1 ^ 2 = 1 := by rw [← norm_sq_eq, hn, one_pow]
  rw [inner_turnLeft, inner_eq, norm_sq_eq]
  simp [turnLeft]
  exact ⟨by linear_combination a * h, by linear_combination b * h,
    by linear_combination (a ^ 2 + b ^ 2) * h⟩

/-- Two arcs leave each point of the circle. -/
theorem exists_arcs {x : space} (hx : x ∈ carrier) : ∃ (U : Set space) (c : Fin 2 → ℝ → Plane)
    (v : Plane), IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧
      chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0) := by
  let n : Plane := x
  have hn : ‖n‖ = 1 := hx
  let s : Fin 2 → ℝ := ![1, -1]
  have hs (i : Fin 2) : s i * s i = 1 := by fin_cases i <;> simp [s]
  let c : Fin 2 → ℝ → Plane := fun i t => cos (t / 2) • n + (s i * sin (t / 2)) • turnLeft n
  have hd (i : Fin 2) (t : ℝ) :
      deriv (c i) t = (-sin (t / 2) / 2) • n + (s i * cos (t / 2) / 2) • turnLeft n := by
    have h := ((((hasDerivAt_id t).div_const 2).cos).smul_const n).add
      (((((hasDerivAt_id t).div_const 2).sin).const_mul (s i)).smul_const (turnLeft n))
    exact ((h.deriv).trans (by simp [div_eq_mul_inv, mul_assoc]))
  have hcos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t / 2 ∧ t / 2 ≤ π := by
    constructor <;> linarith [ht.1, ht.2, pi_gt_three]
  have hc1 (i : Fin 2) (t : ℝ) : ⟪n, c i t⟫_ℝ = cos (t / 2) ∧
      ⟪turnLeft n, c i t⟫_ℝ = s i * sin (t / 2) ∧ ‖c i t‖ = 1 := by
    obtain ⟨h, h', h''⟩ := combination hn (cos (t / 2)) (s i * sin (t / 2))
    refine ⟨h, h', ?_⟩
    rw [mul_pow, sq (s i), hs, one_mul, cos_sq_add_sin_sq] at h''
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h''
  refine ⟨{y | cos (1 / 2) < ⟪n, (y : Plane)⟫_ℝ}, c, turnLeft n,
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val), ?_,
    by rw [chartAt_source]; exact subset_univ _, ?_, fun i => ⟨?_, ?_, ?_, ?_, s i / 2, ?_⟩, ?_,
    0, 1, ?_⟩
  · show cos (1 / 2) < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
    exact (cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three]) one_half_pos).trans_eq
      cos_zero
  · ext q
    constructor
    · rintro ⟨y, ⟨hy, hyU⟩, rfl⟩
      rw [chartAt_apply, chartAt_apply]
      obtain ⟨hdec, hsq⟩ := decomp hn (y : Plane)
      rw [show ‖(y : Plane)‖ = 1 from hy, one_pow] at hsq
      set a := ⟪n, (y : Plane)⟫_ℝ
      set b := ⟪turnLeft n, (y : Plane)⟫_ℝ
      have ha : a ≤ 1 := by nlinarith [sq_nonneg b]
      have ha' : -1 ≤ a := by nlinarith [sq_nonneg b]
      rcases eq_or_ne b 0 with hb | hb
      · refine mem_insert_iff.2 (Or.inl ?_)
        have hU : cos (1 / 2) < a := hyU
        have hpos : 0 < cos (1 / 2) := cos_pos_of_mem_Ioo
          ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
        have : a = 1 := by rw [hb] at hsq; nlinarith
        rw [← hdec, this, hb, one_smul, zero_smul, add_zero]
      · have hsin : sin (arccos a) = |b| := by
          rw [sin_arccos, ← sqrt_sq_eq_abs]; congr 1; linarith
        have ht : 2 * arccos a ∈ Ioo (0 : ℝ) 1 := by
          constructor
          · refine mul_pos two_pos (arccos_pos.2 (lt_of_le_of_ne ha fun e => hb ?_))
            rw [e] at hsq; nlinarith
          · by_contra hh
            have := cos_le_cos_of_nonneg_of_le_pi one_half_pos.le (arccos_le_pi a)
              (by linarith [not_lt.1 hh])
            rw [cos_arccos ha' ha] at this
            exact absurd hyU (not_lt.2 this)
        refine mem_insert_of_mem _ (mem_iUnion.2 ?_)
        rcases lt_or_gt_of_ne hb with hb | hb
        · refine ⟨1, 2 * arccos a, ht, ?_⟩
          rw [← hdec]
          simp [c, s, cos_arccos ha' ha, hsin, abs_of_neg hb]
        · refine ⟨0, 2 * arccos a, ht, ?_⟩
          rw [← hdec]
          simp [c, s, cos_arccos ha' ha, hsin, abs_of_pos hb]
    · intro hq
      rw [chartAt_apply] at hq
      rcases mem_insert_iff.1 hq with rfl | hq
      · refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        show cos (1 / 2) < ⟪n, n⟫_ℝ
        rw [real_inner_self_eq_norm_sq, hn, one_pow]
        exact (cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three])
          one_half_pos).trans_eq cos_zero
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        refine ⟨⟨c i t, mem_space_of_norm (by rw [(hc1 i t).2.2]; norm_num)
          (by rw [(hc1 i t).2.2]; norm_num)⟩, ⟨(hc1 i t).2.2, ?_⟩, rfl⟩
        show cos (1 / 2) < ⟪n, c i t⟫_ℝ
        rw [(hc1 i t).1]
        exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [pi_gt_three])
          (by linarith [ht.2])
  · simp [c, n, chartAt_apply]
  · exact ((contDiff_cos.comp (contDiff_id.div_const 2)).smul contDiff_const).add
      (((contDiff_const (c := s i)).mul (contDiff_sin.comp (contDiff_id.div_const 2))).smul
        contDiff_const)
  · intro t h
    rw [hd] at h
    obtain ⟨ha, hb, -⟩ := combination hn (-sin (t / 2) / 2) (s i * cos (t / 2) / 2)
    rw [h, inner_zero_right] at ha hb
    have : cos (t / 2) = 0 := by
      have h2 : s i * cos (t / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have := hs i; rw [h3] at this; simp at this
      · exact h3
    nlinarith [cos_sq_add_sin_sq (t / 2)]
  · intro t ht t' ht' h
    have := congrArg (fun q => ⟪n, q⟫_ℝ) h
    simp only [(hc1 _ _).1] at this
    linarith [injOn_cos (hcos ht) (hcos ht') this]
  · rw [hd]; simp [div_eq_mul_inv]
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    have := congrArg (fun q => ⟪turnLeft n, q⟫_ℝ) h
    simp only [(hc1 _ _).2.1] at this
    have hp {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < sin (t / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_gt_three])
    have := hp ht
    have := hp ht'
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (simp [s] at *; linarith)
  · rw [hd, hd]; simp [s, neg_div, neg_smul]; exact SameRay.refl _

/-- Inversion in the unit circle. -/
def invert (q : Plane) : Plane := (‖q‖ ^ 2)⁻¹ • q

/-- Inversion inverts the norm. -/
theorem norm_invert (q : Plane) : ‖invert q‖ = ‖q‖⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [invert]
  · rw [invert, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- Inversion is its own inverse away from the origin. -/
theorem invert_invert {q : Plane} (hq : q ≠ 0) : invert (invert q) = q := by
  have : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [invert, norm_invert, invert, smul_smul]
  rw [show ((‖q‖⁻¹ ^ 2)⁻¹ * (‖q‖ ^ 2)⁻¹ : ℝ) = 1 by field_simp, one_smul]

/-- Inversion maps the space into itself. -/
theorem invert_mem (x : space) : invert x ∈ space := by
  rintro ⟨a, ha, e⟩
  have hx : (x : Plane) ≠ 0 := norm_ne_zero_iff.1 (norm_pos x).ne'
  have h : (x : Plane) = invert (pt a) := by rw [e, invert_invert hx]
  have := mem_space_iff.1 x.2
  rw [h] at this
  simp [removed] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num [invert, norm_pt] at this <;> simp [pt] at this <;>
    norm_num at this

/-- The inversion as a homeomorphism of the punctured plane. -/
def inversion : space ≃ₜ space :=
  have hc : Continuous fun x : space => invert x :=
    ((continuous_norm_coe.pow 2).inv₀ fun x => (pow_pos (norm_pos x) 2).ne').smul
      continuous_subtype_val
  { toFun := fun x => ⟨invert x, invert_mem x⟩
    invFun := fun x => ⟨invert x, invert_mem x⟩
    left_inv := fun x => Subtype.ext (invert_invert (norm_ne_zero_iff.1 (norm_pos x).ne'))
    right_inv := fun x => Subtype.ext (invert_invert (norm_ne_zero_iff.1 (norm_pos x).ne'))
    continuous_toFun := hc.subtype_mk _
    continuous_invFun := hc.subtype_mk _ }

/-- Inversion changes the sign of the side and divides by the norm. -/
theorem side_inversion (σ : ℝ) (x : space) :
    σ * (1 - ‖(inversion x : Plane)‖) = -(σ * (1 - ‖(x : Plane)‖)) / ‖(x : Plane)‖ := by
  show σ * (1 - ‖invert x‖) = _
  have := (norm_pos x).ne'
  rw [norm_invert]
  field_simp
  ring

/-- Inversion exchanges the two sides. -/
theorem inversion_mem_region {σ : ℝ} {x : space} (h : x ∈ region σ) :
    inversion x ∈ region (-σ) := by
  show 0 < -σ * (1 - ‖(inversion x : Plane)‖)
  rw [neg_mul, side_inversion, neg_div, neg_neg]
  exact div_pos h (norm_pos x)

/-- Inversion fixes the circle. -/
theorem inversion_eq_self {x : space} (h : x ∈ carrier) : inversion x = x := by
  refine Subtype.ext ?_
  show invert x = x
  simp [invert, show ‖(x : Plane)‖ = 1 from h]

variable {σ : ℝ}

/-- The points of the side value zero are on the circle. -/
theorem mem_carrier_of_eq_zero (hσ : σ = 1 ∨ σ = -1) {x : space}
    (h : σ * (1 - ‖(x : Plane)‖) = 0) : x ∈ carrier := by
  show ‖(x : Plane)‖ = 1
  rcases hσ with rfl | rfl <;> linarith

/-- A side is open. -/
theorem isOpen_region (σ : ℝ) : IsOpen (region σ) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub continuous_norm_coe))

/-- A side misses the circle. -/
theorem region_subset_compl (σ : ℝ) : region σ ⊆ carrierᶜ := fun x hx h => by
  simp [region, show ‖(x : Plane)‖ = 1 from h] at hx

/-- A point off the circle is on one of the sides. -/
theorem compl_subset {x : space} (hx : x ∉ carrier) : x ∈ region 1 ∪ region (-1) := by
  rcases lt_or_gt_of_ne (show ‖(x : Plane)‖ ≠ 1 from hx) with h | h
  · exact Or.inl (show 0 < 1 * (1 - ‖(x : Plane)‖) by linarith)
  · exact Or.inr (show 0 < -1 * (1 - ‖(x : Plane)‖) by linarith)

/-- Every point off the circle has a side. -/
theorem exists_side {x : space} (hx : x ∉ carrier) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x ∈ region σ :=
  (compl_subset hx).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩

/-- Each side is connected. -/
theorem isPreconnected_region (hσ : σ = 1 ∨ σ = -1) : IsPreconnected (region σ) := by
  have h1 : IsPreconnected (region 1) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    let g := OpenPartialHomeomorph.univUnitBall (E := Plane)
    have hA : (g ⁻¹' (pt '' ↑removed))ᶜ.Nonempty ∧ IsPreconnected (g ⁻¹' (pt '' ↑removed))ᶜ := by
      have hfin : (g ⁻¹' (pt '' ↑removed)).Finite :=
        (removed.finite_toSet.image pt).preimage
          (g.injOn.mono (fun _ _ => by rw [OpenPartialHomeomorph.univUnitBall_source]; trivial))
      have h := hfin.countable.isConnected_compl_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      exact ⟨h.nonempty, h.isPreconnected⟩
    have heq : Subtype.val '' region 1 = g '' (g ⁻¹' (pt '' ↑removed))ᶜ := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : 0 < 1 * (1 - ‖(x : Plane)‖) := hx
        have hb : (x : Plane) ∈ g.target := by
          show (x : Plane) ∈ Metric.ball (0 : Plane) 1
          rw [mem_ball_zero_iff]; linarith
        refine ⟨g.symm x, ?_, g.right_inv hb⟩
        rw [mem_compl_iff, mem_preimage, g.right_inv hb]
        exact x.2
      · rintro ⟨p, hp, rfl⟩
        have : g p ∈ Metric.ball (0 : Plane) 1 :=
          g.map_source (by rw [OpenPartialHomeomorph.univUnitBall_source]; trivial)
        rw [mem_ball_zero_iff] at this
        exact ⟨⟨g p, hp⟩, show 0 < 1 * (1 - ‖g p‖) by linarith, rfl⟩
    exact (congrArg IsPreconnected heq).mpr (hA.2.image _ (g.continuousOn.mono
      (fun _ _ => by rw [OpenPartialHomeomorph.univUnitBall_source]; trivial)))
  rcases hσ with rfl | rfl
  · exact h1
  · have heq : region (-1) = inversion '' region 1 := by
      refine Subset.antisymm (fun x hx => ⟨inversion x, ?_, ?_⟩)
        (image_subset_iff.2 fun x hx => inversion_mem_region hx)
      · simpa using inversion_mem_region hx
      · exact Subtype.ext (invert_invert (norm_ne_zero_iff.1 (norm_pos x).ne'))
    rw [heq]
    exact h1.image _ inversion.continuous.continuousOn

/-- The component of a point off the circle is its side. -/
theorem connectedComponentIn_compl (hσ : σ = 1 ∨ σ = -1) {x : space} (hx : x ∈ region σ) :
    connectedComponentIn carrierᶜ x = region σ := by
  refine Subset.antisymm ?_
    ((isPreconnected_region hσ).subset_connectedComponentIn hx (region_subset_compl σ))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_region σ)
    (isOpen_region (-σ)) (Set.disjoint_left.2 fun y h h' => ?_) ?_
    ⟨x, mem_connectedComponentIn (region_subset_compl σ hx), hx⟩
  · simp only [region, mem_ofPred_eq] at h h'
    linarith
  · intro y hy
    rcases hσ with rfl | rfl
    · exact compl_subset (connectedComponentIn_subset _ _ hy)
    · rw [neg_neg, union_comm]; exact compl_subset (connectedComponentIn_subset _ _ hy)

/-- Near each point the two sides are connected. -/
theorem exists_isPreconnected_inter_region (hσ : σ = 1 ∨ σ = -1) (x : space) {W : Set space}
    (hW : W ∈ 𝓝 x) : ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ region σ) := by
  have h1 : ∀ (x : space), ∀ W ∈ 𝓝 x,
      ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ region 1) := fun x W hW =>
    exists_isPreconnected_inter (Φ := id) (Ψ := id) isOpen_univ continuousOn_id continuous_id
      (convex_ball (0 : Plane) 1) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun y _ => by simp [region]) trivial hW
  rcases hσ with rfl | rfl
  · exact h1 x W hW
  · obtain ⟨V, hVW, hV, hxV, hpre⟩ := h1 (inversion x) (inversion.symm ⁻¹' W)
      (inversion.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hW))
    refine ⟨inversion ⁻¹' V, fun y hy => by simpa using hVW hy,
      hV.preimage inversion.continuous, hxV, ?_⟩
    have heq : inversion ⁻¹' V ∩ region (-1) = inversion.symm '' (V ∩ region 1) := by
      rw [Homeomorph.image_symm, preimage_inter]
      congr 1
      ext y
      refine ⟨fun h => by simpa using inversion_mem_region h, fun h => ?_⟩
      have := inversion_mem_region h
      rwa [show inversion (inversion y) = y from
        Subtype.ext (invert_invert (norm_ne_zero_iff.1 (norm_pos y).ne'))] at this
    rw [heq]
    exact hpre.image _ inversion.symm.continuous.continuousOn

/-- A radial vector crosses the circle. -/
theorem isTransverse_radial (hσ : σ = 1 ∨ σ = -1) {x : space} (hx : x ∈ carrier) :
    IsTransverse carrier x (-σ • (x : Plane)) := by
  refine isTransverse_of_forall (show (0 : ℝ) < 1 / 4 by norm_num) fun t ht htε w hw y hy e => ?_
  have hxn : ‖(x : Plane)‖ = 1 := hx
  have hv : ‖-σ • (x : Plane)‖ = 1 := by
    rw [norm_smul, hxn, mul_one]; rcases hσ with rfl | rfl <;> simp
  rw [dist_eq_norm] at hw
  have hw2 : ‖w‖ ≤ 5 / 4 := by
    have := norm_le_norm_add_norm_sub' w (-σ • (x : Plane))
    linarith
  have hip : |⟪(x : Plane), w⟫_ℝ| ≥ 3 / 4 := by
    have h := abs_real_inner_le_norm (x : Plane) (w - -σ • (x : Plane))
    rw [hxn, one_mul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxn,
      one_pow, mul_one] at h
    rw [ge_iff_le, le_abs]
    rw [abs_le] at h
    rcases hσ with rfl | rfl
    · right; norm_num at h hw ⊢; linarith [h.1, h.2]
    · left; norm_num at h hw ⊢; linarith [h.1, h.2]
  have hsq : ‖(x : Plane) + t • w‖ ^ 2 = 1 := by
    rw [← e, show ‖(y : Plane)‖ = 1 from hy, one_pow]
  rw [norm_add_sq_real, hxn, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at hsq
  have h0 : 2 * ⟪(x : Plane), w⟫_ℝ + t * ‖w‖ ^ 2 = 0 :=
    (mul_eq_zero.1 (show t * (2 * ⟪(x : Plane), w⟫_ℝ + t * ‖w‖ ^ 2) = 0 by linarith)).resolve_left
      ht
  have : |t * ‖w‖ ^ 2| ≤ 1 / 4 * (5 / 4) ^ 2 := by
    rw [abs_mul, abs_pow, abs_norm]; gcongr
  rw [show t * ‖w‖ ^ 2 = -(2 * ⟪(x : Plane), w⟫_ℝ) by linarith, abs_neg, abs_mul, abs_two] at this
  nlinarith

/-- Radial segments start on their side. -/
theorem startsIn_radial (hσ : σ = 1 ∨ σ = -1) {x : space}
    (hx : 0 ≤ σ * (1 - ‖(x : Plane)‖)) : StartsIn (x, -σ • (x : Plane)) (region σ) := by
  filter_upwards [eventually_mem x (-σ • (x : Plane)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht ht'
  rw [coe_ray x _ t ht]
  show 0 < σ * (1 - ‖(x : Plane) + t • -σ • (x : Plane)‖)
  rw [smul_smul, show (x : Plane) + (t * -σ) • (x : Plane) = (1 + t * -σ) • (x : Plane) by
    rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs]
  have hp := norm_pos x
  have h : |1 + t * -σ| = 1 + t * -σ := abs_of_pos (by
    rcases hσ with rfl | rfl <;> linarith [ht'.1, ht'.2])
  rw [h]
  rcases hσ with rfl | rfl <;> nlinarith [mul_pos ht'.1 hp]

/-- The double of either side is the punctured plane. -/
theorem eulerCharacteristic_double (hσ : σ = 1 ∨ σ = -1) :
    AlgebraicTopology.eulerCharacteristic (Double carrier (region σ)) = -2 := by
  let Y : Set space := {x | 0 ≤ σ * (1 - ‖(x : Plane)‖)}
  have hY : IsClosed Y :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.sub continuous_norm_coe))
  have hconn : ∀ x ∈ Y, ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ region σ) :=
    fun x _ W hW => exists_isPreconnected_inter_region hσ x hW
  have hfoot : ∀ p : CutPoint carrier (region σ), p.1.1 ∈ Y := fun p =>
    hY.mem_of_tendsto (tendsto_ray_nhds p.1)
      (p.2.1.mono fun t (h : ray p.1 t ∈ region σ) => show ray p.1 t ∈ Y from le_of_lt (α := ℝ) h)
  have hside : ∀ x : Y, ∃ v, StartsIn ((x : space), v) (region σ) ∧
      ((x : space) ∈ region σ ∨ (x : space) ∈ carrier ∧ IsTransverse carrier (x : space) v) :=
    fun x => ⟨_, startsIn_radial hσ x.2, (lt_or_eq_of_le (show (0 : ℝ) ≤ σ * (1 - ‖((x : space) :
        Plane)‖) from x.2)).imp id fun h =>
      ⟨mem_carrier_of_eq_zero hσ h.symm,
        isTransverse_radial hσ (mem_carrier_of_eq_zero hσ h.symm)⟩⟩
  have hside' : ∀ x : space, x ∉ Y → inversion x ∈ Y := fun x hx => by
    show 0 ≤ σ * (1 - ‖(inversion x : Plane)‖)
    rw [side_inversion]
    exact div_nonneg (neg_nonneg.2 (not_le.1 hx).le) (norm_pos x).le
  let u : space → Y := fun x => if h : x ∈ Y then ⟨x, h⟩ else ⟨inversion x, hside' x h⟩
  have hu : Continuous u := by
    refine continuous_induced_rng.2 ?_
    have : Subtype.val ∘ u = fun x : space =>
        if 0 ≤ σ * (1 - ‖(x : Plane)‖) then x else inversion x := funext fun x => by
      by_cases h : x ∈ Y
      · have h' : (0 : ℝ) ≤ σ * (1 - ‖(x : Plane)‖) := h
        simp [u, h, h']
      · have h' : ¬ (0 : ℝ) ≤ σ * (1 - ‖(x : Plane)‖) := h
        simp [u, h, h']
    rw [this]
    exact continuous_if_le continuous_const
      (continuous_const.mul (continuous_const.sub continuous_norm_coe))
      continuous_id.continuousOn inversion.continuous.continuousOn
      fun x hx => (inversion_eq_self (mem_carrier_of_eq_zero hσ hx.symm)).symm
  let Φ : Double carrier (region σ) ≃ₜ space :=
    { toFun := Quot.lift (fun p => bif p.2 then inversion p.1.1.1 else p.1.1.1) (by
        rintro ⟨p, a⟩ ⟨q, b⟩ ⟨⟨hpq, -⟩, hab⟩
        dsimp only at hab ⊢
        have hfeet : p.1.1 = q.1.1 := hpq
        rcases hab with rfl | hτ
        · rw [hfeet]
        · cases a <;> cases b <;> simp [← hfeet, inversion_eq_self hτ])
      invFun := fun x => if 0 ≤ σ * (1 - ‖(x : Plane)‖)
        then Quot.mk _ (pointOver hside (u x), false)
        else Quot.mk _ (pointOver hside (u x), true)
      left_inv := by
        rintro ⟨p, b⟩
        dsimp only
        have hu' : u (bif b then inversion p.1.1 else p.1.1) = ⟨p.1.1, hfoot p⟩ := by
          cases b
          · exact dif_pos (hfoot p)
          · by_cases h : inversion p.1.1 ∈ Y
            · refine Subtype.ext ?_
              simp only [u, cond_true, dif_pos h]
              refine inversion_eq_self (mem_carrier_of_eq_zero hσ ?_)
              have h' : 0 ≤ σ * (1 - ‖(inversion p.1.1 : Plane)‖) := h
              rw [side_inversion] at h'
              rw [le_div_iff₀ (norm_pos p.1.1), zero_mul] at h'
              have h'' : 0 ≤ σ * (1 - ‖(p.1.1 : Plane)‖) := hfoot p
              linarith
            · refine Subtype.ext ?_
              simp only [u, cond_true, dif_neg h]
              exact inversion.symm_apply_apply p.1.1
        have hsame : SameSide (pointOver hside
            (u (bif b then inversion p.1.1 else p.1.1))) p :=
          sameSide_of_foot_eq hconn hfoot _ _ (congrArg Subtype.val hu')
        split_ifs with h <;> refine Quot.sound ⟨hsame, ?_⟩ <;> cases b
        · exact Or.inl rfl
        · refine Or.inr ?_
          rw [show (pointOver hside (u (bif true then inversion p.1.1 else p.1.1))).1.1 = p.1.1
            from congrArg Subtype.val hu']
          refine mem_carrier_of_eq_zero hσ ?_
          have h' : 0 ≤ σ * (1 - ‖(inversion p.1.1 : Plane)‖) := h
          rw [side_inversion] at h'
          rw [le_div_iff₀ (norm_pos p.1.1), zero_mul] at h'
          have h'' : 0 ≤ σ * (1 - ‖(p.1.1 : Plane)‖) := hfoot p
          linarith
        · exact absurd (hfoot p) h
        · exact Or.inl rfl
      right_inv := fun x => by
        by_cases h : 0 ≤ σ * (1 - ‖(x : Plane)‖)
        · simp only [if_pos h]
          show ((u x : Y) : space) = x
          simp [u, dif_pos (show x ∈ Y from h)]
        · simp only [if_neg h]
          show inversion ((u x : Y) : space) = x
          simp only [u, dif_neg (show x ∉ Y from h)]
          exact inversion.symm_apply_apply x
      continuous_toFun := by
        refine continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun b => ?_)
        have h : Continuous fun p : CutPoint carrier (region σ) => p.1.1 :=
          continuous_foot_of_model hconn hfoot
        cases b
        · exact h
        · exact inversion.continuous.comp h
      continuous_invFun := by
        have hc (b : Bool) : Continuous fun x : space =>
            (Quot.mk _ (pointOver hside (u x), b) : Double carrier (region σ)) :=
          continuous_quot_mk.comp (((continuous_pointOver hconn hside).comp hu).prodMk
            continuous_const)
        refine continuous_if_le continuous_const
          (continuous_const.mul (continuous_const.sub continuous_norm_coe))
          (hc false).continuousOn (hc true).continuousOn fun x hx => ?_
        refine Quot.sound ⟨sameSide_of_foot_eq hconn hfoot _ _ rfl, Or.inr ?_⟩
        have hxY : x ∈ Y := hx.le
        show ((u x : Y) : space) ∈ carrier
        simp only [u, dif_pos hxY]
        exact mem_carrier_of_eq_zero hσ hx.symm }
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph Φ]
  exact eulerCharacteristic_thricePunctured (T := (space : Set Plane))
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 2 by norm_num)
    fun q => mem_space_iff

/-- The unit circle is a train track without switches. -/
theorem exists_trainTrack :
    ∃ τ : Surface.TrainTrack space, τ.carrier = carrier ∧ τ.switches = ∅ := by
  refine ⟨⟨carrier, ∅, empty_subset _, ⟨isClosed_carrier, fun x hx => ?_, fun γ hγ hmem => ?_⟩,
    fun x hx => ?_⟩, rfl, rfl⟩
  · obtain ⟨U, c, v, h1, h2, h3, h4, h5, h6, h7⟩ := exists_arcs hx
    exact ⟨U, 2, c, v, h1, h2, h3, by simp, h4, h5, h6, h7, fun _ => rfl⟩
  · exact absurd ((hγ.isCompact_preimage isCompact_carrier).of_isClosed_subset isClosed_univ
      fun t _ => (hmem t).1) fun h => not_bddAbove_univ h.bddAbove
  · obtain ⟨σ, hσ, hxσ⟩ := exists_side hx
    rw [connectedComponentIn_compl hσ hxσ, eulerCharacteristic_double hσ]
    norm_num

end CircleTrack
