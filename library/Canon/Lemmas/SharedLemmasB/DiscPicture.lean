/-
Room around a disc of an oriented surface.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.DiskTangle.Radial
import Canon.Lemmas.MarkedSurface.Parallel.CollarArc
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle

/-!
# Room around a disc of an oriented surface

A closed disc `B` in an oriented surface, whose boundary circle `C` is locally flat, lies in the
middle of a larger disc, and the part of the larger disc outside `B` can be taken in any given
neighbourhood of `C`. If `C` is flat except at one point `p`, the larger disc touches `B` at `p`.
These are the two pictures in which a small loop and a monogon of a curve diagram are removed. The
larger disc is `B` with the outer half of a collar of `C`.

## Main statements

* `SharedLemmasB.exists_disc_of_circle`: room around a disc.
* `SharedLemmasB.exists_disc_of_monogon`: room around a disc that touches the rim at one point.
-/

open Set Metric Topology MarkedSurface
open scoped Real Manifold

noncomputable section

namespace SharedLemmasB

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- One of the two sides of a collar of the boundary circle of a disc lies off the disc. -/
theorem exists_side_notMem {B C : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    {c : Circle × ℝ → S} {T : Set Circle} (hT : IsPreconnected T)
    (hc : ContinuousOn c (univ ×ˢ Icc (-1) 1)) (ho : IsOpen (c '' (T ×ˢ Ioo (-1) 1)))
    (h0 : ∀ u ∈ T, c (u, 0) ∈ C)
    (hC : ∀ u ∈ T, ∀ y ∈ Icc (-1 : ℝ) 1, c (u, y) ∈ C → y = 0)
    {u₀ : Circle} (hu₀ : u₀ ∈ T) (e : OpenPartialHomeomorph S ℂ) (he : c (u₀, 0) ∈ e.source) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u ∈ T, ∀ y ∈ Ioc (0 : ℝ) 1, c (u, σ * y) ∉ B := by
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∃ u ∈ T, ∃ y ∈ Ioc (0 : ℝ) 1, c (u, σ * y) ∈ B) →
      ∀ u ∈ T, ∀ y ∈ Ioc (0 : ℝ) 1, c (u, σ * y) ∈ B := by
    rintro σ hσ ⟨u, hu, y, hy, hyB⟩ v hv w hw
    have hσI : ∀ y ∈ Ioc (0 : ℝ) 1, σ * y ∈ Icc (-1 : ℝ) 1 ∧ σ * y ≠ 0 := fun y hy => by
      rcases hσ with rfl | rfl
      · exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.1]⟩
      · exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, by linarith [hy.1]⟩
    have hpre : IsPreconnected ((fun p : Circle × ℝ => c (p.1, σ * p.2)) '' (T ×ˢ Ioc 0 1)) :=
      (hT.prod isPreconnected_Ioc).image _ (hc.comp (by fun_prop)
        fun p hp => ⟨mem_univ _, (hσI _ hp.2).1⟩)
    have hmem : c (u, σ * y) ∈ (fun p : Circle × ℝ => c (p.1, σ * p.2)) '' (T ×ˢ Ioc 0 1) ∩
        (B \ C) :=
      ⟨⟨(u, y), ⟨hu, hy⟩, rfl⟩, hyB, fun h => (hσI y hy).2 (hC u hu _ (hσI y hy).1 h)⟩
    refine (hpre.subset_left_of_subset_union hBo hB.isClosed_disc.isOpen_compl
      (disjoint_compl_right.mono_left sdiff_subset) ?_ ⟨_, hmem⟩ ⟨(v, w), ⟨hv, hw⟩, rfl⟩).1
    rintro _ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
    by_cases h : c (u, σ * y) ∈ B
    · exact Or.inl ⟨h, fun h' => (hσI y hy).2 (hC u hu _ (hσI y hy).1 h')⟩
    · exact Or.inr h
  by_contra! h
  have h1 := key 1 (Or.inl rfl) (h 1 (Or.inl rfl))
  have h2 := key (-1) (Or.inr rfl) (h (-1) (Or.inr rfl))
  refine hB.notMem_interior_of_mem_circle (h0 u₀ hu₀) e he (mem_interior.2
    ⟨_, ?_, ho, (u₀, 0), ⟨hu₀, by norm_num, by norm_num⟩, rfl⟩)
  rintro _ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩
  rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simpa using h2 u hu (-y) ⟨by linarith, by linarith [hy.1]⟩
  · exact hB.circle_subset_disc (h0 u hu)
  · simpa using h1 u hu y ⟨hy0, hy.2.le⟩

/-- The direction of a complex number, as a point of the circle. -/
theorem norm_mul_exp_arg (w : ℂ) : (‖w‖ : ℂ) * (Circle.exp w.arg : ℂ) = w := by
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The direction depends continuously on a nonzero complex number. -/
theorem continuousOn_circleExp_arg :
    ContinuousOn (fun w : ℂ => Circle.exp w.arg) {w | w ≠ 0} := by
  have hind : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
  refine hind.continuousOn_iff.2 ?_
  refine (ContinuousOn.div continuousOn_id (by fun_prop)
    (fun w (hw : w ≠ 0) => by simpa using hw) :
      ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) {w | w ≠ 0}).congr fun w (hw : w ≠ 0) => ?_
  have h : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  exact (eq_div_iff h).2 ((mul_comm _ _).trans (norm_mul_exp_arg w))

/-- The radial retraction of the plane onto the closed unit disc. -/
def toClosedBall (w : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨((max 1 ‖w‖)⁻¹ : ℝ) * w, by
    have h : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

/-- The retraction fixes the points of the disc. -/
theorem toClosedBall_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1) : (toClosedBall w : ℂ) = w := by
  simp [toClosedBall, max_eq_left h]

/-- The retraction is continuous. -/
theorem continuous_toClosedBall : Continuous toClosedBall := by
  refine Continuous.subtype_mk (Continuous.mul (Complex.continuous_ofReal.comp
    (Continuous.inv₀ (by fun_prop) fun w => ?_)) continuous_id) _
  exact (lt_max_of_lt_left one_pos).ne'

/-- A disc with a collar on the outer side lies in a larger disc: with centre `a / 2` and radius
`1 / 2` in the unit disc. -/
theorem exists_isEmbedding_of_collar {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f)
    {c : Circle × ℝ → S} {T : Set Circle} (hc : ContinuousOn c (univ ×ˢ Icc 0 1))
    (hci : InjOn c (T ×ˢ Icc 0 1)) (hcf : ∀ u : Circle, c (u, 0) = f (toClosedBall u))
    (hcB : ∀ u ∈ T, ∀ y ∈ Ioc (0 : ℝ) 1, c (u, y) ∉ range f) {a : ℂ} (ha : ‖a‖ ≤ 1)
    (haT : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 < ‖2 * z - a‖ → Circle.exp (2 * z - a).arg ∈ T) :
    ∃ e : closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧
      (∀ z w : closedBall (0 : ℂ) 1, 2 * (z : ℂ) - a = w → e z = f w) ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 < ‖2 * (z : ℂ) - a‖ →
        ∃ u ∈ T, ∃ y ∈ Ioc (0 : ℝ) 1, e z = c (u, y) := by
  classical
  have hy : ∀ z : closedBall (0 : ℂ) 1, 1 ≤ ‖2 * (z : ℂ) - a‖ →
      (‖2 * (z : ℂ) - a‖ - 1) / 2 ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have h1 : ‖2 * (z : ℂ) - a‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_two]
      linarith [mem_closedBall_zero_iff.1 z.2]
    constructor <;> linarith
  let e : closedBall (0 : ℂ) 1 → S := fun z =>
    if ‖2 * (z : ℂ) - a‖ ≤ 1 then f (toClosedBall (2 * z - a))
    else c (Circle.exp (2 * (z : ℂ) - a).arg, (‖2 * (z : ℂ) - a‖ - 1) / 2)
  have he1 : ∀ z : closedBall (0 : ℂ) 1, ‖2 * (z : ℂ) - a‖ ≤ 1 →
      e z = f (toClosedBall (2 * z - a)) := fun z hz => if_pos hz
  have he2 : ∀ z : closedBall (0 : ℂ) 1, 1 < ‖2 * (z : ℂ) - a‖ →
      e z = c (Circle.exp (2 * (z : ℂ) - a).arg, (‖2 * (z : ℂ) - a‖ - 1) / 2) :=
    fun z hz => if_neg hz.not_ge
  have hout : ∀ z : closedBall (0 : ℂ) 1, 1 < ‖2 * (z : ℂ) - a‖ →
      ∃ u ∈ T, ∃ y ∈ Ioc (0 : ℝ) 1, e z = c (u, y) := fun z hz =>
    ⟨_, haT z (mem_closedBall_zero_iff.1 z.2) hz, _, ⟨by linarith, (hy z hz.le).2⟩, he2 z hz⟩
  have hcont : Continuous e := by
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun z hz => ?_
    · exact (hf.continuous.comp (continuous_toClosedBall.comp (by fun_prop))).continuousOn
    · refine hc.comp (ContinuousOn.prodMk (continuousOn_circleExp_arg.comp (by fun_prop)
        fun z (hz : 1 ≤ ‖2 * (z : ℂ) - a‖) => ?_) (by fun_prop)) fun z hz => ⟨mem_univ _, hy z hz⟩
      exact norm_pos_iff.1 (one_pos.trans_le hz)
    · have h1 : ((Circle.exp (2 * (z : ℂ) - a).arg : Circle) : ℂ) = 2 * z - a := by
        have h2 := norm_mul_exp_arg (2 * (z : ℂ) - a)
        rwa [hz, Complex.ofReal_one, one_mul] at h2
      rw [hz, sub_self, zero_div, hcf, h1]
  have hinj : Function.Injective e := by
    intro z w h
    have key : 2 * (z : ℂ) - a = 2 * w - a → z = w := fun h => Subtype.ext (by
      linear_combination h / 2)
    rcases le_or_gt ‖2 * (z : ℂ) - a‖ 1 with hz | hz <;>
      rcases le_or_gt ‖2 * (w : ℂ) - a‖ 1 with hw | hw
    · rw [he1 z hz, he1 w hw] at h
      have h' := congrArg Subtype.val (hf.injective h)
      rw [toClosedBall_of_norm_le hz, toClosedBall_of_norm_le hw] at h'
      exact key h'
    · obtain ⟨u, hu, y, hy, hwu⟩ := hout w hw
      exact absurd ⟨_, (he1 z hz).symm.trans (h.trans hwu)⟩ (hcB u hu y hy)
    · obtain ⟨u, hu, y, hy, hzu⟩ := hout z hz
      exact absurd ⟨_, (he1 w hw).symm.trans (h.symm.trans hzu)⟩ (hcB u hu y hy)
    · rw [he2 z hz, he2 w hw] at h
      have h' := hci ⟨haT z (mem_closedBall_zero_iff.1 z.2) hz, hy z hz.le⟩
        ⟨haT w (mem_closedBall_zero_iff.1 w.2) hw, hy w hw.le⟩ h
      have h1 := congrArg Prod.fst h'
      have h2 := congrArg Prod.snd h'
      simp only at h1 h2
      refine key ?_
      rw [← norm_mul_exp_arg (2 * (z : ℂ) - a), ← norm_mul_exp_arg (2 * (w : ℂ) - a), h1,
        show ‖2 * (z : ℂ) - a‖ = ‖2 * (w : ℂ) - a‖ by linarith]
  refine ⟨e, (hcont.isClosedEmbedding hinj).isEmbedding, fun z w h => ?_, hout⟩
  rw [he1 z (h ▸ mem_closedBall_zero_iff.1 w.2), h]
  exact congrArg f (Subtype.ext (toClosedBall_of_norm_le (mem_closedBall_zero_iff.1 w.2)))

omit [TopologicalSpace S] [T2Space S] in
/-- The images of the inner disc and of its circle. -/
theorem image_inner_eq {e f : closedBall (0 : ℂ) 1 → S} {a : ℂ} (ha : ‖a‖ ≤ 1)
    (h : ∀ z w : closedBall (0 : ℂ) 1, 2 * (z : ℂ) - a = w → e z = f w) (r : ℝ → Prop)
    (hr : ∀ t, r t → t ≤ 1) :
    e '' {z | r ‖2 * (z : ℂ) - a‖} = f '' {z | r ‖(z : ℂ)‖} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨2 * z - a, mem_closedBall_zero_iff.2 (hr _ hz)⟩, hz, (h z _ rfl).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have h1 : ‖((w : ℂ) + a) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_two]
      linarith [norm_add_le (w : ℂ) a, mem_closedBall_zero_iff.1 w.2]
    have h2 : 2 * (((w : ℂ) + a) / 2) - a = w := by ring
    refine ⟨⟨((w : ℂ) + a) / 2, mem_closedBall_zero_iff.2 h1⟩, ?_, h _ w h2⟩
    change r ‖2 * (((w : ℂ) + a) / 2) - a‖
    rw [h2]
    exact hw

/-- The inner disc of an embedded disc. -/
theorem isDisk_inner {e : closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    IsDisk (e '' {z | ‖2 * (z : ℂ) - a‖ ≤ 1}) (e '' {z | ‖2 * (z : ℂ) - a‖ = 1}) := by
  have hmem : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) + a) / 2 ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_two]
    linarith [norm_add_le (z : ℂ) a, mem_closedBall_zero_iff.1 z.2]
  let f : closedBall (0 : ℂ) 1 → S := fun z => e ⟨_, hmem z⟩
  have hf : IsEmbedding f := by
    refine ((he.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).isClosedEmbedding
      fun z w h => Subtype.ext ?_).isEmbedding
    have h' : ((z : ℂ) + a) / 2 = (w + a) / 2 := congrArg Subtype.val (he.injective h)
    linear_combination 2 * h'
  have hef : ∀ z w : closedBall (0 : ℂ) 1, 2 * (z : ℂ) - a = w → e z = f w := fun z w h =>
    congrArg e (Subtype.ext (by change (z : ℂ) = (w + a) / 2; rw [← h]; ring))
  refine ⟨f, hf, ?_, (image_inner_eq ha hef (· = 1) fun _ => le_of_eq).symm⟩
  rw [image_inner_eq ha hef (· ≤ 1) fun _ => id, ← image_univ]
  exact congrArg _ (eq_univ_of_forall fun z => mem_closedBall_zero_iff.1 z.2).symm

/-- The disc of radius `1 / 2` about `1 / 2` touches the unit circle at `1`. -/
theorem eq_one_of_norm_le {z : ℂ} (hz : ‖2 * z - 1‖ ≤ 1) (h1 : 1 ≤ ‖z‖) : z = 1 := by
  have h2 := Complex.sq_norm (2 * z - 1)
  have h3 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h2 h3
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
    Complex.sub_im, Complex.mul_im, Complex.one_im, zero_mul, sub_zero, add_zero] at h2
  have h4 : ‖2 * z - 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have h5 : ‖z‖ ^ 2 ≤ z.re := by nlinarith
  have h6 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ h1
  have h7 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h8 : ‖z‖ = 1 := by nlinarith
  have h9 : z.re = 1 := by nlinarith
  exact Complex.ext h9 (by rw [Complex.one_im]; nlinarith)

/-- The boundary circle of an embedded disc is embedded. -/
theorem isEmbedding_circle {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f) :
    IsEmbedding fun u : Circle => f (toClosedBall u) := by
  have hc : Continuous fun u : Circle => f (toClosedBall u) :=
    hf.continuous.comp (continuous_toClosedBall.comp (by fun_prop))
  refine (hc.isClosedEmbedding fun u v h => ?_).isEmbedding
  have h' := congrArg Subtype.val (hf.injective h)
  rw [toClosedBall_of_norm_le u.norm_coe.le, toClosedBall_of_norm_le v.norm_coe.le] at h'
  exact Subtype.ext h'

omit [TopologicalSpace S] [T2Space S] in
/-- The boundary circle of a disc as a map of the circle. -/
theorem range_circle (f : closedBall (0 : ℂ) 1 → S) :
    (range fun u : Circle => f (toClosedBall u)) = f '' {z | ‖(z : ℂ)‖ = 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, by rw [mem_ofPred_eq, toClosedBall_of_norm_le u.norm_coe.le, u.norm_coe], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, congrArg f (Subtype.ext ?_)⟩
    exact toClosedBall_of_norm_le (le_of_eq hz)

omit [T2Space S] in
/-- A collar of an arc with coinciding ends is a collar of a circle, pinched at one point. -/
theorem exists_circle_collar {p : S} {c : ℝ × ℝ → S}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ Icc (-1) 1))
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, c (0, y) = p ∧ c (1, y) = p) :
    ∃ d : Circle × ℝ → S, ContinuousOn d (univ ×ˢ Icc (-1) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, d (Circle.exp (2 * π * t), y) = c (t, y) := by
  choose τ hτ hτe using fun u : Circle => exists_mem_Ico_circleExp_eq u 0
  have hfr : ∀ t, τ (Circle.exp (2 * π * t)) = Int.fract t := fun t => by
    obtain ⟨n, hn⟩ := circleExp_eq_iff.1 (hτe (Circle.exp (2 * π * t)))
    have h0 : Int.fract (τ (Circle.exp (2 * π * t))) = τ (Circle.exp (2 * π * t)) :=
      Int.fract_eq_self.2 ⟨(hτ _).1, by simpa using (hτ (Circle.exp (2 * π * t))).2⟩
    rw [← h0, hn, Int.fract_add_intCast]
  refine ⟨fun q => c (τ q.1, q.2), continuousOn_of_comp_isOpenMap isOpenMap_circleExp_prodMap
    (Function.Surjective.prodMap (fun u => ⟨_, hτe u⟩) Function.surjective_id) ?_,
    fun t ht y hy => ?_⟩
  · have h1 : Continuous fun q : Icc (-1 : ℝ) 1 × ℝ => c (Int.fract q.2, q.1) :=
      ContinuousOn.comp_fract' (f := fun (y : Icc (-1 : ℝ) 1) t => c (t, y))
        (hc.comp (by fun_prop) fun q hq => ⟨hq.2, q.1.2⟩) fun y => by
          rw [(h y y.2).1, (h y y.2).2]
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h1.comp ((Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
      fun q => q.2.2).prodMk (continuous_fst.comp continuous_subtype_val))).congr fun q => ?_
    change c (Int.fract q.1.1, q.1.2) = c (τ (Circle.exp (2 * π * q.1.1)), q.1.2)
    rw [hfr]
  · simp only [hfr]
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [Int.fract_one, (h y hy).1, (h y hy).2]
    · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Room around a disc.**  A disc in an oriented surface, bounded by a flat circle, is the inner
disc of a disc whose outer part lies in a given neighbourhood of the circle. -/
theorem exists_disc_of_circle [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {B C W : Set S} {q : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hflat : ∀ x ∈ C, PlanarAt C x {w | w.im = 0}) (hW : IsOpen W) (hCW : C ⊆ W)
    (hq : q ∈ B \ C) :
    ∃ e : closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ e ⟨0, by simp⟩ = q ∧
      e '' {z | ‖2 * (z : ℂ)‖ ≤ 1} = B ∧ e '' {z | ‖2 * (z : ℂ)‖ = 1} = C ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 < ‖2 * (z : ℂ)‖ → e z ∈ W \ B := by
  obtain ⟨f, -, hf, hfB, hfC, hfq, -⟩ := hB.exists_radial (K₀ := ∅) hq 0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)
  have hγ := isEmbedding_circle hf
  have hγC : (range fun u : Circle => f (toClosedBall u)) = C := (range_circle f).trans hfC
  have hmem : ∀ u : Circle, f (toClosedBall u) ∈ C := fun u => hγC ▸ mem_range_self u
  obtain ⟨c, hc, hci, hco, hcW, hc0⟩ := exists_collar_circle o finrank_euclideanSpace_fin hγ
    (fun z => hγC.symm ▸ hflat _ (hmem z)) hW (hγC.symm ▸ hCW)
  obtain ⟨e₀, he₀, -⟩ := hflat _ (hmem 1)
  obtain ⟨σ, hσ, hσB⟩ := exists_side_notMem hB hBo isPreconnected_univ hc hco
    (fun u _ => (hc0 u).symm ▸ hmem u) (fun u hu y hy h => by
      rw [← hγC] at h
      obtain ⟨v, hv⟩ := h
      have := hci ⟨hu, hy⟩ ⟨mem_univ v, by norm_num, by norm_num⟩ (hv.symm.trans (hc0 v).symm)
      exact congrArg Prod.snd this) (mem_univ 1) e₀ ((hc0 1).symm ▸ he₀)
  have hσI : ∀ y ∈ Icc (0 : ℝ) 1, σ * y ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨e, he, hef, hout⟩ := exists_isEmbedding_of_collar hf (a := 0)
    (c := fun p => c (p.1, σ * p.2)) (T := univ)
    (hc.comp (by fun_prop) fun p hp => ⟨mem_univ _, hσI _ hp.2⟩)
    (fun p hp p' hp' h => by
      have h' := hci ⟨mem_univ _, hσI _ hp.2⟩ ⟨mem_univ _, hσI _ hp'.2⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      exact Prod.ext h1 (mul_left_cancel₀ hσ0 h2))
    (fun u => by simp only [mul_zero]; exact hc0 u) (fun u hu y hy => hfB.symm ▸ hσB u hu y hy)
    (by simp) fun _ _ _ => mem_univ _
  have h1 := image_inner_eq (by simp) hef (· ≤ 1) fun _ => id
  have h2 := image_inner_eq (by simp) hef (· = 1) fun _ => le_of_eq
  simp only [sub_zero] at h1 h2 hout
  refine ⟨e, he, (hef _ _ (by simp)).trans hfq, h1.trans ?_, h2.trans hfC, fun z hz => ?_⟩
  · rw [← hfB, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun z => mem_closedBall_zero_iff.1 z.2)
  · obtain ⟨u, hu, y, hy, hzu⟩ := hout z hz
    rw [hzu]
    exact ⟨hcW ⟨_, ⟨mem_univ _, hσI y ⟨hy.1.le, hy.2⟩⟩, rfl⟩, hσB u hu y hy⟩

/-- **Room around a monogon.**  A disc in an oriented surface whose boundary circle is flat except
at one point is the inner disc of a disc that touches it at this point and whose outer part lies in
a given neighbourhood of the rest of the circle. -/
theorem exists_disc_of_monogon [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {B C W : Set S} {p : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hflat : ∀ x ∈ C, x ≠ p → PlanarAt C x {w | w.im = 0}) (hW : IsOpen W)
    (hCW : C \ {p} ⊆ W) (hp : p ∈ C) :
    ∃ e : closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ e ⟨1, by simp⟩ = p ∧
      e '' {z | ‖2 * (z : ℂ) - 1‖ ≤ 1} = B ∧ e '' {z | ‖2 * (z : ℂ) - 1‖ = 1} = C ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 < ‖2 * (z : ℂ) - 1‖ → e z ∈ W \ B := by
  obtain ⟨f₀, hf₀, hfB₀, hfC₀⟩ := id hB
  obtain ⟨u₀, hu₀, hu₀p⟩ : p ∈ f₀ '' {z | ‖(z : ℂ)‖ = 1} := hfC₀.symm ▸ hp
  have hu₀n : ‖(u₀ : ℂ)‖ = 1 := hu₀
  have hu₀0 : (u₀ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hu₀n]; exact one_ne_zero)
  -- the disc turned so that the marked point is at `1`
  let ρ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => ⟨u₀ * z, by
    rw [mem_closedBall_zero_iff, norm_mul, hu₀n, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩
  have hρn : ∀ z, ‖(ρ z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => by
    change ‖(u₀ : ℂ) * z‖ = _
    rw [norm_mul, hu₀n, one_mul]
  have hρs : ∀ w, ∃ z, ρ z = w := fun w => by
    refine ⟨⟨(u₀ : ℂ)⁻¹ * w, ?_⟩, Subtype.ext (mul_inv_cancel_left₀ hu₀0 _)⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hu₀n, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 w.2
  have hρc : Continuous ρ := Continuous.subtype_mk (by fun_prop) _
  have hf : IsEmbedding (f₀ ∘ ρ) := ((hf₀.continuous.comp hρc).isClosedEmbedding
    (hf₀.injective.comp fun z w h =>
      Subtype.ext (mul_left_cancel₀ hu₀0 (congrArg Subtype.val h)))).isEmbedding
  have hfB : range (f₀ ∘ ρ) = B := by
    rw [range_comp, range_eq_univ.2 hρs, image_univ, hfB₀]
  have hfC : (f₀ ∘ ρ) '' {z | ‖(z : ℂ)‖ = 1} = C := by
    rw [← hfC₀, image_comp]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hρn z).trans hz
    · intro hw
      obtain ⟨z, rfl⟩ := hρs w
      exact ⟨z, (hρn z).symm.trans hw, rfl⟩
  have hf1 : (f₀ ∘ ρ) ⟨1, by simp⟩ = p := by
    rw [← hu₀p]
    exact congrArg f₀ (Subtype.ext (mul_one _))
  generalize f₀ ∘ ρ = f at hf hfB hfC hf1
  clear hρc hρs hρn hfB₀ hfC₀ hu₀p
  -- the circle as an arc from the marked point to itself
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → S, γ = fun t => f (toClosedBall (Circle.exp (2 * π * t))) := ⟨_, rfl⟩
  have hγt : ∀ t, γ t = f (toClosedBall (Circle.exp (2 * π * t))) := fun t => by rw [hγ]
  have hfi := (isEmbedding_circle hf).injective
  have hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, s = t + n := fun s t h => by
    rw [hγt, hγt] at h
    exact circleExp_eq_iff.1 (hfi h)
  have hγ0 : γ 0 = p := by
    rw [hγt, ← hf1]
    exact congrArg f (Subtype.ext (by simp [toClosedBall]))
  have hγ1 : γ 1 = p := by
    have h : Circle.exp (2 * π * 1) = Circle.exp (2 * π * 0) :=
      circleExp_eq_iff.2 ⟨1, by norm_num⟩
    rw [← hγ0, hγt, hγt, h]
  have hγC : γ '' Icc 0 1 = C := by
    rw [← hfC, ← range_circle f]
    ext x
    constructor
    · rintro ⟨t, -, rfl⟩
      exact ⟨_, (hγt t).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq u 0
      exact ⟨t, ⟨ht.1, by simpa using ht.2.le⟩, hγt t⟩
  have hγp : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ p := fun t ht h => by
    obtain ⟨n, hn⟩ := hγi t 0 (h.trans hγ0.symm)
    have h1 : (0 : ℝ) < n := by linarith [ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2]
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun s hs t ht h => by
    obtain ⟨n, hn⟩ := hγi s t h
    have h1 : (-2 : ℝ) < n := by linarith [hs.1, ht.2]
    have h2 : (n : ℝ) < 2 := by linarith [hs.2, ht.1]
    have h1' : -2 < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at hn
      exact Or.inr (Or.inl ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)
    · exact Or.inl (by simpa using hn)
    · push_cast at hn
      exact Or.inr (Or.inr ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht => hγC ▸ mem_image_of_mem γ ht
  have hγc : Continuous γ := by
    rw [hγ]
    exact hf.continuous.comp (continuous_toClosedBall.comp (by fun_prop))
  -- the circle is a curve diagram with the one marked point `p`
  have hCp : IsCurveDiagram {p} (γ '' Icc 0 1) := by
    rw [image_eq_range]
    refine isCurveDiagram_range (γ := fun t : unitInterval => γ t)
      (hγc.comp continuous_subtype_val) hγ0 hγ1 (fun s t h => ?_) fun t h0 h1 => ?_
    · rcases hinj s s.2 t t.2 h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl ⟨Subtype.ext h, Subtype.ext h'⟩)
      · exact Or.inr (Or.inr ⟨Subtype.ext h, Subtype.ext h'⟩)
    · have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
      refine ⟨hγp t ht, fun hb => ?_⟩
      obtain ⟨e, he, h0⟩ := exists_halfPlanarChart_of_mem_boundary hb
      obtain ⟨e', he', -⟩ := hflat _ (hmem t t.2) (hγp t ht)
      exact (im_pos_of_planarChart e e' he he').ne' (by rw [h0, Complex.zero_im])
  obtain ⟨c₁, hc₁, hends, hc₁i, hc₁o, hc₁W, hc₁0⟩ := exists_collar_arc o
    finrank_euclideanSpace_fin hCp hγc.continuousOn hinj
    (fun t ht => hγC.symm ▸ hflat _ (hmem t (Ioo_subset_Icc_self ht)) (hγp t ht))
    hγ0 hγ1 (hW.sdiff isClosed_singleton) (W := W \ {p}) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hCW ⟨hmem t (Ioo_subset_Icc_self ht), hγp t ht⟩, hγp t ht⟩)
  obtain ⟨c, hc, hcc₁⟩ := exists_circle_collar hc₁ (p := p) fun y hy => by
    rw [(hends y hy).1, (hends y hy).2, hγ0, hγ1]
    exact ⟨rfl, rfl⟩
  -- the points of the circle other than the marked one
  let T : Set Circle := (fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo 0 1
  have hT : IsPreconnected T := isPreconnected_Ioo.image _ (by fun_prop)
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hc0 : ∀ u : Circle, c (u, 0) = f (toClosedBall u) := fun u => by
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ico_circleExp_eq u 0
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by simpa using ht.2.le⟩
    rw [hcc₁ t ht' 0 h0I, hc₁0 t ht', hγt]
  have hci : InjOn c (T ×ˢ Icc (-1) 1) := by
    rintro ⟨_, y⟩ ⟨⟨t, ht, rfl⟩, hy⟩ ⟨_, y'⟩ ⟨⟨t', ht', rfl⟩, hy'⟩ h
    rw [hcc₁ t (Ioo_subset_Icc_self ht) y hy, hcc₁ t' (Ioo_subset_Icc_self ht') y' hy'] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc₁i ⟨ht, hy⟩ ⟨ht', hy'⟩ h)
    simp only at h1 h2
    rw [h1, h2]
  have hco : IsOpen (c '' (T ×ˢ Ioo (-1) 1)) := by
    convert hc₁o using 1
    ext x
    constructor
    · rintro ⟨⟨_, y⟩, ⟨⟨t, ht, rfl⟩, hy⟩, rfl⟩
      exact ⟨(t, y), ⟨ht, hy⟩, (hcc₁ t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)).symm⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact ⟨(_, y), ⟨⟨t, ht, rfl⟩, hy⟩,
        hcc₁ t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)⟩
  have hcW : ∀ u ∈ T, ∀ y ∈ Icc (-1 : ℝ) 1, c (u, y) ∈ W \ {p} := by
    rintro _ ⟨t, ht, rfl⟩ y hy
    exact hc₁W ⟨(t, y), ⟨ht, hy⟩, (hcc₁ t (Ioo_subset_Icc_self ht) y hy).symm⟩
  have h1T : Circle.exp (2 * π * (1 / 2)) ∈ T := ⟨1 / 2, by norm_num, rfl⟩
  have hCT : ∀ x ∈ C, x ≠ p → ∃ v ∈ T, c (v, 0) = x := fun x hx hxp => by
    rw [← hγC] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun h => hxp (h ▸ hγ0), lt_of_le_of_ne ht.2 fun h => hxp (h ▸ hγ1)⟩
    exact ⟨_, ⟨t, ht', rfl⟩, by rw [hc0, hγt]⟩
  have hcC : ∀ u ∈ T, c (u, 0) ∈ C := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hc0, ← hγt]
    exact hmem t (Ioo_subset_Icc_self ht)
  obtain ⟨e₀, he₀, -⟩ := hflat _ (hcC _ h1T) (hcW _ h1T 0 h0I).2
  obtain ⟨σ, hσ, hσB⟩ := exists_side_notMem hB hBo hT hc hco hcC (fun u hu y hy h => by
      obtain ⟨v, hv, hvu⟩ := hCT _ h (hcW u hu y hy).2
      exact (Prod.ext_iff.1 (hci ⟨hu, hy⟩ ⟨hv, h0I⟩ hvu.symm)).2) h1T e₀ he₀
  have hσI : ∀ y ∈ Icc (0 : ℝ) 1, σ * y ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨e, he, hef, hout⟩ := exists_isEmbedding_of_collar hf (a := 1)
    (c := fun p => c (p.1, σ * p.2)) (T := T)
    (hc.comp (by fun_prop) fun p hp => ⟨mem_univ _, hσI _ hp.2⟩)
    (fun p hp p' hp' h => by
      have h' := @hci (p.1, σ * p.2) ⟨hp.1, hσI _ hp.2⟩ (p'.1, σ * p'.2)
        ⟨hp'.1, hσI _ hp'.2⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      exact Prod.ext h1 (mul_left_cancel₀ hσ0 h2))
    (fun u => by simp only [mul_zero]; exact hc0 u) (fun u hu y hy => hfB.symm ▸ hσB u hu y hy)
    (by simp) fun z hz hz1 => by
      obtain ⟨t, ht, hte⟩ := exists_mem_Ico_circleExp_eq (Circle.exp (2 * z - 1).arg) 0
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, by simpa using ht.2⟩, hte⟩
      -- the positive real axis leaves the disc at `1`
      have h1 := norm_mul_exp_arg (2 * z - 1)
      rw [← hte, ← h, mul_zero, Circle.exp_zero, Circle.coe_one, mul_one] at h1
      have h2 : 2 * z = ((‖2 * z - 1‖ + 1 : ℝ) : ℂ) := by
        push_cast
        linear_combination -h1
      have h3 := congrArg norm h2
      rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
      linarith
  have h1 := image_inner_eq (by simp) hef (· ≤ 1) fun _ => id
  have h2 := image_inner_eq (by simp) hef (· = 1) fun _ => le_of_eq
  refine ⟨e, he, (hef _ _ (by norm_num)).trans hf1, h1.trans ?_, h2.trans hfC, fun z hz => ?_⟩
  · rw [← hfB, ← image_univ]
    exact congrArg _ (eq_univ_of_forall fun z => mem_closedBall_zero_iff.1 z.2)
  · obtain ⟨u, hu, y, hy, hzu⟩ := hout z hz
    rw [hzu]
    exact ⟨(hcW u hu _ (hσI y ⟨hy.1.le, hy.2⟩)).1, hσB u hu y hy⟩

end SharedLemmasB
