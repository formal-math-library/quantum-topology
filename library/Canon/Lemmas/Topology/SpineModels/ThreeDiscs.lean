import Canon.Lemmas.Topology.SpineModels.PlanarPoint
import Canon.Lemmas.Topology.SpineModels.SquareChart
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Three discs with one boundary circle

The space of three discs glued along their boundary circles.  The circle is a triple line without
vertices, and the three regions are open discs.
-/

noncomputable section

open Topology Set Filter

namespace SpineWitness.ThreeDiscs

/-- The ends of the three wings of a triple line. -/
def wing : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![0, -1, -1]]

theorem norm_wing (k : Fin 3) : ‖wing k‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases k <;> fin_cases i <;> simp [wing]
  · fin_cases k
    · simpa [wing] using norm_le_pi_norm (wing 0) 1
    · simpa [wing] using norm_le_pi_norm (wing 1) 2
    · simpa [wing] using norm_le_pi_norm (wing 2) 1

/-- A linear form that is positive on one wing only. -/
def form (k : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  (![y 1, y 2, -y 1 - y 2] : Fin 3 → ℝ) k

theorem continuous_form (k : Fin 3) : Continuous (form k) := by
  have h : Continuous fun y : Fin 3 → ℝ => (![y 1, y 2, -y 1 - y 2] : Fin 3 → ℝ) := by fun_prop
  exact (continuous_apply k).comp h

theorem form_smul (k : Fin 3) (c : ℝ) (y : Fin 3 → ℝ) : form k (c • y) = c * form k y := by
  fin_cases k <;> simp [form, mul_sub]

theorem form_wing_pos (k : Fin 3) : 0 < form k (wing k) := by
  fin_cases k <;> simp [form, wing]

theorem form_wing_nonpos {k j : Fin 3} (h : j ≠ k) : form k (wing j) ≤ 0 := by
  fin_cases k <;> fin_cases j <;> simp_all [form, wing]

/-- Three discs glued along their boundary: over the point `z` of the unit disc there is a point on
each of three wings, at the distance of `z` from the circle. -/
def space : Set (ℂ × (Fin 3 → ℝ)) :=
  {p | ‖p.1‖ + ‖p.2‖ = 1 ∧ ∃ k, p.2 = ‖p.2‖ • wing k}

/-- A point on a wing is determined by the point of the disc. -/
theorem snd_eq {p : ℂ × (Fin 3 → ℝ)} (hp : p ∈ space) {k : Fin 3} (h : 0 < form k p.2) :
    p.2 = (1 - ‖p.1‖) • wing k := by
  obtain ⟨h1, j, hj⟩ := hp
  rw [← eq_sub_iff_add_eq'] at h1
  obtain rfl | hne := eq_or_ne j k
  · rw [← h1, ← hj]
  · rw [hj, form_smul] at h
    exact absurd h (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (form_wing_nonpos hne)).not_gt

/-- A point off the circle lies on a wing. -/
theorem exists_form_pos {p : ℂ × (Fin 3 → ℝ)} (hp : p ∈ space) (h : p.2 ≠ 0) :
    ∃ k, 0 < form k p.2 := by
  obtain ⟨-, k, hk⟩ := hp
  refine ⟨k, ?_⟩
  rw [hk, form_smul]
  exact mul_pos (norm_pos_iff.2 h) (form_wing_pos k)

theorem ne_zero_of_form_pos {k : Fin 3} {y : Fin 3 → ℝ} (h : 0 < form k y) : y ≠ 0 := by
  rintro rfl
  have := form_smul k 0 0
  rw [zero_smul, zero_mul] at this
  exact h.ne' this

/-- The point of the wing `k` over a point of the disc. -/
def lift (k : Fin 3) (z : ℂ) (hz : ‖z‖ ≤ 1) : space :=
  ⟨(z, (1 - ‖z‖) • wing k), by
    have h : ‖(1 - ‖z‖) • wing k‖ = 1 - ‖z‖ := by
      rw [norm_smul, norm_wing, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hz)]
    exact ⟨by rw [h, add_sub_cancel], k, by rw [h]⟩⟩

theorem lift_fst {p : space} {k : Fin 3} (h : 0 < form k p.1.2) (hz : ‖p.1.1‖ ≤ 1) :
    lift k p.1.1 hz = p :=
  Subtype.ext (Prod.ext rfl (snd_eq p.2 h).symm)

theorem norm_fst_le (p : space) : ‖p.1.1‖ ≤ 1 := by
  linarith [p.2.1, norm_nonneg p.1.2]

theorem norm_fst_lt {p : space} (h : p.1.2 ≠ 0) : ‖p.1.1‖ < 1 := by
  linarith [p.2.1, norm_pos_iff.2 h]

theorem form_lift_pos (k : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) : 0 < form k (lift k z hz.le).1.2 := by
  rw [show (lift k z hz.le).1.2 = (1 - ‖z‖) • wing k from rfl, form_smul]
  exact mul_pos (sub_pos.2 hz) (form_wing_pos k)

theorem isCompact_space : IsCompact space := by
  have h (k : Fin 3) : IsCompact ((fun z : ℂ => (z, (1 - ‖z‖) • wing k)) ''
      Metric.closedBall 0 1) := (isCompact_closedBall 0 1).image (by fun_prop)
  convert isCompact_iUnion h using 1
  ext p
  simp only [mem_iUnion, mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨h1, k, hk⟩
    exact ⟨k, p.1, by linarith [norm_nonneg p.2],
      Prod.ext rfl (by rw [← eq_sub_iff_add_eq'.2 h1, ← hk])⟩
  · rintro ⟨k, z, hz, rfl⟩
    exact (lift k z hz).2

instance : CompactSpace space := isCompact_iff_compactSpace.1 isCompact_space

/-- A point off the circle is planar. -/
theorem isPlanarAt {p : space} (h : p.1.2 ≠ 0) : IsPlanarAt p := by
  obtain ⟨k, hk⟩ := exists_form_pos p.2 h
  refine ⟨{q | 0 < form k q.1.2}, (isOpen_lt continuous_const
    ((continuous_form k).comp (by fun_prop))).mem_nhds hk, fun q => (q.1.1.re, q.1.1.im),
    Continuous.continuousOn (by fun_prop), fun q hq q' hq' e => ?_⟩
  have e' : q.1.1 = q'.1.1 := Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact Subtype.ext (Prod.ext e' (by rw [snd_eq q.2 hq, snd_eq q'.2 hq', e']))

/-- A point off the circle has a neighbourhood that is a square. -/
theorem exists_square {p : space} (h : p.1.2 ≠ 0) :
    ∃ N : Set space, N ∈ 𝓝 p ∧ IsClosed N ∧
      ∃ h : N ≃ₜ {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1},
        ∃ hxN : p ∈ N, (h ⟨p, hxN⟩ : Fin 3 → ℝ) = 0 := by
  obtain ⟨k, hk⟩ := exists_form_pos p.2 h
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖p.1.1‖ + ε * 2 = 1 :=
    ⟨(1 - ‖p.1.1‖) / 2, by linarith [norm_fst_lt h], by ring⟩
  let φ (x : {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1}) : space :=
    lift k (p.1.1 + ε * (x.1 0 + x.1 1 * Complex.I)) (by
      have h1 : ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact (add_le_add x.2.2.1 x.2.2.2).trans (by norm_num))
      have h2 : ‖(ε : ℂ) * (x.1 0 + x.1 1 * Complex.I)‖ ≤ ε * 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
        gcongr
      linarith [norm_add_le p.1.1 ((ε : ℂ) * (x.1 0 + x.1 1 * Complex.I))])
  have hφ (x) : (φ x).1.1 = p.1.1 + ε * (x.1 0 + x.1 1 * Complex.I) := rfl
  have hi (i : Fin 3) : Continuous fun x : {x : Fin 3 → ℝ | x 2 = 0 ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1} =>
      (x.1 i : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hc := continuous_const (y := p.1.1) |>.add
    (continuous_const (y := (ε : ℂ)) |>.mul ((hi 0).add ((hi 1).mul_const Complex.I)))
  refine exists_closed_nhds_homeomorph isCompact_square (by simp) φ
    ((hc.prodMk ((continuous_const.sub hc.norm).smul continuous_const)).subtype_mk _)
    (fun x y e => ?_) (Subtype.ext (Prod.ext (by simp [hφ]) ?_)) ?_
  · have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε0.ne')
      (add_left_cancel (congrArg (fun q : space => q.1.1) e))
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · simpa using congrArg Complex.re h1
    · simpa using congrArg Complex.im h1
    · exact x.2.1.trans y.2.1.symm
  · rw [snd_eq p.2 hk]
    simp [φ, lift]
  · have hn : IsOpen {q : space | 0 < form k q.1.2 ∧ ‖q.1.1 - p.1.1‖ < ε} :=
      (isOpen_lt continuous_const ((continuous_form k).comp
        (continuous_snd.comp continuous_subtype_val))).inter
        (isOpen_lt (f := fun q : space => ‖q.1.1 - p.1.1‖) (by fun_prop) continuous_const)
    refine mem_of_superset (hn.mem_nhds ⟨hk, by simpa⟩) fun q ⟨hq, h1⟩ => ?_
    have h2 (t : ℝ) (ht : |t| ≤ ‖q.1.1 - p.1.1‖) : |t / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hε0, div_le_one hε0]
      exact ht.trans h1.le
    refine ⟨⟨![(q.1.1 - p.1.1).re / ε, (q.1.1 - p.1.1).im / ε, 0], rfl,
      h2 _ (Complex.abs_re_le_norm _), h2 _ (Complex.abs_im_le_norm _)⟩, ?_⟩
    have h3 : p.1.1 + ε * (((q.1.1 - p.1.1).re / ε : ℝ) + ((q.1.1 - p.1.1).im / ε : ℝ) *
        Complex.I) = q.1.1 := by
      have hne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
      rw [Complex.ofReal_div, Complex.ofReal_div, mul_add, mul_div_cancel₀ _ hne, ← mul_assoc,
        mul_div_cancel₀ _ hne, Complex.re_add_im, add_sub_cancel]
    exact Subtype.ext (Prod.ext h3 ((congrArg (fun z : ℂ => (1 - ‖z‖) • wing k) h3).trans
      (snd_eq q.2 hq).symm))

/-- The product of an interval with the cone over three points. -/
def tripleSquares : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, ∃ k : Fin 3, ∃ s : ℝ, |t| ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x = t • ![1, 0, 0] + s • wing k}

theorem isCompact_tripleSquares : IsCompact tripleSquares := by
  have h (k : Fin 3) : IsCompact ((fun q : ℝ × ℝ => q.1 • ![1, 0, 0] + q.2 • wing k) ''
      Icc (-1) 1 ×ˢ Icc 0 1) := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  convert isCompact_iUnion h using 1
  ext x
  simp only [tripleSquares, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists,
    abs_le]
  exact ⟨fun ⟨t, k, s, ht, hs, hs', h⟩ => ⟨k, t, s, ⟨ht, hs, hs'⟩, h.symm⟩,
    fun ⟨k, t, s, ⟨ht, hs, hs'⟩, h⟩ => ⟨t, k, s, ht, hs, hs', h.symm⟩⟩

/-- Half the part of a point across the interval. -/
def across (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, x 1 / 2, x 2 / 2]

theorem across_eq (t s : ℝ) (k : Fin 3) :
    across (t • ![1, 0, 0] + s • wing k) = (s / 2) • wing k := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [across, wing] <;> ring

theorem axis_eq (t s : ℝ) (k : Fin 3) : (t • ![1, 0, 0] + s • wing k : Fin 3 → ℝ) 0 = t := by
  fin_cases k <;> simp [wing]

/-- A point of the circle has a neighbourhood that consists of three half squares. -/
theorem exists_tripleSquares {p : space} (h : p.1.2 = 0) :
    ∃ N : Set space, N ∈ 𝓝 p ∧ IsClosed N ∧
      ∃ h : N ≃ₜ tripleSquares, ∃ hxN : p ∈ N, (h ⟨p, hxN⟩ : Fin 3 → ℝ) = 0 := by
  have hp : ‖p.1.1‖ = 1 := by simpa [h] using p.2.1
  have hp0 : p.1.1 ≠ 0 := norm_pos_iff.1 (hp ▸ one_pos)
  have hx (x : tripleSquares) : ‖across x.1‖ ≤ 1 / 2 ∧ ∃ k, across x.1 = ‖across x.1‖ • wing k := by
    obtain ⟨x, t, k, s, -, hs, hs', rfl⟩ := x
    have h1 : ‖across (t • ![1, 0, 0] + s • wing k)‖ = s / 2 := by
      rw [across_eq, norm_smul, norm_wing, mul_one, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [h1]; linarith, k, by rw [h1, across_eq]⟩
  let z (x : tripleSquares) : ℂ :=
    (1 - ‖across x.1‖ : ℝ) * (p.1.1 * Complex.exp (x.1 0 * Complex.I))
  have hz (x : tripleSquares) : ‖z x‖ = 1 - ‖across x.1‖ := by
    simp only [z]
    rw [norm_mul, norm_mul, hp, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(hx x).1]), one_mul, mul_one]
  have hi (i : Fin 3) : Continuous fun x : tripleSquares => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have ha : Continuous fun x : tripleSquares => across x.1 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (hi 1).div_const 2
    · exact (hi 2).div_const 2
  have hzc : Continuous z := by
    have := Complex.continuous_ofReal.comp (hi 0)
    exact (Complex.continuous_ofReal.comp (continuous_const.sub ha.norm)).mul
      (continuous_const.mul (Complex.continuous_exp.comp (this.mul_const _)))
  let φ (x : tripleSquares) : space :=
    ⟨(z x, across x.1), by rw [hz]; exact sub_add_cancel _ _, (hx x).2⟩
  refine exists_closed_nhds_homeomorph isCompact_tripleSquares ⟨0, 0, 0, by simp⟩ φ
    ((hzc.prodMk ha).subtype_mk _) (fun x y e => ?_) (Subtype.ext (Prod.ext ?_ ?_)) ?_
  · have h1 : across x.1 = across y.1 := congrArg (fun q : space => q.1.2) e
    have h2 : z x = z y := congrArg (fun q : space => q.1.1) e
    simp only [z, h1] at h2
    have h3 := mul_left_cancel₀ hp0 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (by linarith [(hx y).1] : (1 - ‖across y.1‖ : ℝ) ≠ 0)) h2)
    have h4 (x : tripleSquares) : |x.1 0| ≤ 1 := by
      obtain ⟨t, k, s, ht, -, -, hx⟩ := x.2
      rwa [hx, axis_eq]
    have hpi := Real.two_le_pi
    have h5 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simp; linarith [(abs_le.1 (h4 x)).1])
      (by simp; linarith [(abs_le.1 (h4 x)).2]) (by simp; linarith [(abs_le.1 (h4 y)).1])
      (by simp; linarith [(abs_le.1 (h4 y)).2]) h3
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · simpa using congrArg Complex.im h5
    · simpa [across] using congrFun h1 1
    · simpa [across] using congrFun h1 2
  · have h0 : across 0 = 0 := by simpa using across_eq 0 0 0
    simp [φ, z, h0]
  · rw [h]
    simpa using across_eq 0 0 0
  · have hn : {w : ℂ | |w.arg| < 1} ∈ 𝓝 (p.1.1 / p.1.1) := by
      rw [div_self hp0]
      exact (Complex.continuousAt_arg Complex.one_mem_slitPlane).abs.preimage_mem_nhds
        (by simpa using Iio_mem_nhds one_pos)
    have hn' : {q : space | |(q.1.1 / p.1.1).arg| < 1 ∧ ‖q.1.2‖ < 1 / 2} ∈ 𝓝 p := by
      refine inter_mem (Continuous.continuousAt (f := fun q : space => q.1.1 / p.1.1)
        (by fun_prop) |>.preimage_mem_nhds hn) ?_
      exact (isOpen_lt (f := fun q : space => ‖q.1.2‖) (by fun_prop) continuous_const).mem_nhds
        (by simp [h])
    refine mem_of_superset hn' fun q ⟨h1, h2⟩ => ?_
    obtain ⟨k, hk⟩ := q.2.2
    have h3 : across ((q.1.1 / p.1.1).arg • ![1, 0, 0] + (2 * ‖q.1.2‖) • wing k) = q.1.2 := by
      rw [across_eq, mul_div_cancel_left₀ _ two_ne_zero, ← hk]
    refine ⟨⟨_, _, k, 2 * ‖q.1.2‖, h1.le, by positivity, by linarith, rfl⟩,
      Subtype.ext (Prod.ext ?_ h3)⟩
    have h5 := Complex.norm_mul_exp_arg_mul_I (q.1.1 / p.1.1)
    rw [norm_div, hp, div_one] at h5
    simp only [φ, z]
    rw [h3, axis_eq, ← eq_sub_of_add_eq q.2.1, mul_left_comm, h5, mul_div_cancel₀ _ hp0]

/-- The regions are open discs. -/
theorem region {p : space} (h : p.1.2 ≠ 0) :
    Nonempty (connectedComponentIn {q : space | q.1.2 ≠ 0} p ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨k, hk⟩ := exists_form_pos p.2 h
  have ho (j : Fin 3) : IsOpen {q : space | 0 < form j q.1.2} :=
    isOpen_lt continuous_const ((continuous_form j).comp (continuous_snd.comp
      continuous_subtype_val))
  let e : Metric.ball (0 : ℂ) 1 ≃ₜ {q : space | 0 < form k q.1.2} :=
    { toFun := fun z => ⟨lift k z (mem_ball_zero_iff.1 z.2).le,
        form_lift_pos k (mem_ball_zero_iff.1 z.2)⟩
      invFun := fun q => ⟨q.1.1.1, mem_ball_zero_iff.2 (norm_fst_lt (ne_zero_of_form_pos q.2))⟩
      left_inv := fun z => rfl
      right_inv := fun q => Subtype.ext (lift_fst q.2 (norm_fst_le q.1))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
      continuous_invFun := by fun_prop }
  have hpre : IsPreconnected {q : space | 0 < form k q.1.2} := by
    have := Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
    have h := isPreconnected_range (continuous_subtype_val.comp e.continuous)
    rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe] at h
  have heq : connectedComponentIn {q : space | q.1.2 ≠ 0} p = {q : space | 0 < form k q.1.2} := by
    refine Subset.antisymm ?_
      (hpre.subset_connectedComponentIn hk fun q hq => ne_zero_of_form_pos hq)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho k)
      (isOpen_iUnion fun j : {j // j ≠ k} => ho j) ?_ ?_ ⟨p, mem_connectedComponentIn h, hk⟩
    · refine disjoint_left.2 fun q hq hq' => ?_
      obtain ⟨⟨j, hj⟩, hq'⟩ := mem_iUnion.1 hq'
      rw [mem_ofPred_eq, snd_eq q.2 hq, form_smul] at hq'
      exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (norm_fst_le q))
        (form_wing_nonpos hj.symm)).not_gt hq'
    · intro q hq
      obtain ⟨j, hj⟩ := exists_form_pos q.2 (connectedComponentIn_subset _ _ hq)
      obtain rfl | hne := eq_or_ne j k
      · exact .inl hj
      · exact .inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)
  rw [heq]
  exact ⟨e.symm.trans (Homeomorph.unitBall.symm.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph)⟩

/-- The circle is connected and compact. -/
theorem circle : IsPreconnected {q : space | q.1.2 = 0} ∧ IsCompact {q : space | q.1.2 = 0} ∧
    {q : space | q.1.2 = 0}.Nonempty := by
  have h1 (t : ℝ) : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let c (t : ℝ) : space := lift 0 (Complex.exp (t * Complex.I)) (h1 t).le
  have hc : range c = {q : space | q.1.2 = 0} := by
    refine Subset.antisymm ?_ fun q hq => ⟨q.1.1.arg, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rintro _ ⟨t, rfl⟩
      simp [c, lift, h1]
    · have h2 : ‖q.1.1‖ = 1 := by simpa [show q.1.2 = 0 from hq] using q.2.1
      have h3 := Complex.norm_mul_exp_arg_mul_I q.1.1
      rwa [h2, Complex.ofReal_one, one_mul] at h3
    · simpa [c, lift, h1] using hq.symm
  refine ⟨hc ▸ isPreconnected_range (Continuous.subtype_mk (by fun_prop) _),
    (isClosed_eq (by fun_prop) continuous_const).isCompact, hc ▸ range_nonempty c⟩

/-- The corners of a tetrahedron. -/
def corner : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem smul_add_smul_mem {x y : Fin 3 → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : a • x + b • y ∈ convexHull ℝ {0, x, y} := by
  have := (convex_convexHull ℝ {0, x, y}).sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b])
    (z := ![0, x, y]) (fun l _ => by fin_cases l <;> simp [ha, hb]; linarith)
    (by simp [Fin.sum_univ_succ]) fun l _ => subset_convexHull ℝ _ (by fin_cases l <;> simp)
  simpa [Fin.sum_univ_succ] using this

/-- In a set that holds the cone over the edges of a tetrahedron the apex is not planar. -/
theorem not_isPlanarAt_apex {m : Set (Fin 3 → ℝ)}
    (hm : ∀ i j : Fin 4, i ≠ j → convexHull ℝ {0, corner i, corner j} ⊆ m) {y : m}
    (hy : (y : Fin 3 → ℝ) = 0) : ¬ IsPlanarAt y := by
  classical
  let μ (p : ℝ × ℝ) : ℝ := min (min p.1 p.2) 0
  let G (p : ℝ × ℝ) : Fin 3 → ℝ :=
    (p.1 - μ p) • corner 0 + (p.2 - μ p) • corner 1 + (-μ p) • corner 2
  let S : Set (ℝ × ℝ) := Metric.ball 0 (1 / 4)
  have h0 : (0 : ℝ × ℝ) ∈ S := Metric.mem_ball_self (by norm_num)
  have hG : ∀ p ∈ S, G p ∈ m := by
    intro p hp
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 hp)
    rw [Real.norm_eq_abs, abs_lt] at h1 h2
    simp only [G, μ]
    rcases le_total p.1 p.2 with h | h <;> rcases le_total (min p.1 p.2) 0 with h' | h' <;>
      simp only [h, min_eq_left, min_eq_right] at h' ⊢
    · rw [min_eq_left h', sub_self, zero_smul, zero_add]
      exact hm 1 2 (by decide) (smul_add_smul_mem (by linarith) (by linarith) (by linarith))
    · rw [min_eq_right h', sub_zero, sub_zero, neg_zero, zero_smul, add_zero]
      exact hm 0 1 (by decide) (smul_add_smul_mem (by linarith) (by linarith) (by linarith))
    · rw [min_eq_left h', sub_self, zero_smul, add_zero]
      exact hm 0 2 (by decide) (smul_add_smul_mem (by linarith) (by linarith) (by linarith))
    · rw [min_eq_right h', sub_zero, sub_zero, neg_zero, zero_smul, add_zero]
      exact hm 0 1 (by decide) (smul_add_smul_mem (by linarith) (by linarith) (by linarith))
  have hGi : InjOn G S := by
    intro p _ q _ e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp [G, corner] at e0 e1 e2
    exact Prod.ext (by linarith) (by linarith)
  let C (s : ℝ) : Fin 3 → ℝ := min (max s 0) 1 • corner 3
  have hC (s : ℝ) : C s ∈ m := by
    have := smul_add_smul_mem (x := corner 3) (y := corner 0)
      (le_min (le_max_right s 0) zero_le_one) le_rfl (by simp)
    rw [zero_smul, add_zero] at this
    exact hm 3 0 (by decide) this
  let g (p : ℝ × ℝ) : m := if hp : p ∈ S then ⟨G p, hG p hp⟩ else y
  have hg : ∀ p ∈ S, (g p : Fin 3 → ℝ) = G p := fun p hp => by simp [g, hp]
  refine not_isPlanarAt g (fun s => ⟨C s, hC s⟩) (S := S) (Metric.ball_mem_nhds 0 (by norm_num))
    ?_ (fun p hp q hq e => hGi hp hq (by rw [← hg p hp, ← hg q hq, e])) ?_
    (Continuous.continuousAt (by fun_prop)) ?_ one_pos ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ContinuousOn.congr (by fun_prop) hg
  · exact Subtype.ext ((hg 0 h0).trans (by simp [G, μ, hy]))
  · exact Subtype.ext (by simp [C, hy])
  · intro s hs hs1 p hp e
    have e' := (hg p hp).symm.trans (congrArg Subtype.val e)
    have e0 := congrFun e' 0
    have e1 := congrFun e' 1
    have e2 := congrFun e' 2
    simp [G, C, corner, hs.le, hs1.le] at e0 e1 e2
    linarith [min_le_right (min p.1 p.2) 0]

end SpineWitness.ThreeDiscs

end
