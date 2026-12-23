import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.RegionDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The disc of a region with one corner

A region of a fat-vertex graph in the sphere with a single corner is the inside of a closed disc
whose open upper half circle runs along the open arc from that corner and whose lower half circle
along the rim of the vertex.

## Main results

* `Canon.PropertyR.SphereGraph.exists_monogonDisc`
* `Canon.PropertyR.SphereGraph.exists_cutOffDisc`: the same disc against the meridian discs of
  radius one half of a tube, of which the vertices are the pullbacks.
-/

noncomputable section

open Set Metric Function
open scoped Real ComplexConjugate

namespace Canon.PropertyR.SphereGraph

/-- A map of the closed disc onto itself which takes the open upper half circle onto a given open
arc of the circle, shorter than the circle. -/
private theorem exists_discMap {α β : ℝ} (h : α < β) (h' : β < α + 2 * π) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
      MapsTo h (closedBall 0 1) (closedBall 0 1) ∧ (∀ z, ‖z‖ < 1 → ‖h z‖ < 1) ∧
      (∀ z, ‖z‖ = 1 → ‖h z‖ = 1) ∧
      (∀ z, ‖z‖ = 1 → 0 < z.im → ∃ t ∈ Ioo α β, h z = Circle.exp t) ∧
      ∀ z, ‖z‖ = 1 → z.im ≤ 0 → ∀ t ∈ Ioo α β, h z ≠ Circle.exp t := by
  set w : ℝ := (β - α) / 2 with hw
  set μ : ℝ := (α + β) / 2 with hμ
  have hw0 : 0 < w := by linarith
  have hwπ : w < π := by linarith
  set θ : ℝ := π / 2 - w with hθ
  set s : ℝ := Real.tan (θ / 2) with hs
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsabs : |s| < 1 := by
    rw [abs_lt, hs, ← Real.tan_pi_div_four, ← Real.tan_neg]
    exact ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith),
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)⟩
  have hsin : 2 * s / (1 + s ^ 2) = Real.cos w := by
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show Real.cos w = Real.sin θ by rw [hθ, Real.sin_pi_div_two_sub], h2, hs,
      Real.tan_eq_sin_div_cos, div_eq_iff (by positivity)]
    field_simp
    linear_combination (-Real.sin (θ / 2)) * h1
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.1 hsabs]
  set D : ℂ → ℂ := fun z => 1 - Complex.I * s * z with hD
  have hDne : ∀ z : ℂ, ‖z‖ ≤ 1 → D z ≠ 0 := fun z hz h => by
    have : ‖Complex.I * (s : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    nlinarith [abs_nonneg s, mul_le_mul_of_nonneg_left hz (abs_nonneg s)]
  set φ : ℂ → ℂ := fun z => (z + Complex.I * s) / D z with hφ
  set e : ℂ := (Circle.exp μ : ℂ) * (-Complex.I) with he
  have hne : ‖e‖ = 1 := by simp [he]
  have hDsq : ∀ z : ℂ, Complex.normSq (D z) - Complex.normSq (z + Complex.I * s) =
      (1 - s ^ 2) * (1 - Complex.normSq z) := fun z => by
    simp [hD, Complex.normSq_apply]
    ring
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 1 → (‖φ z‖ ≤ 1 ∧ (‖z‖ < 1 → ‖φ z‖ < 1) ∧ (‖z‖ = 1 → ‖φ z‖ = 1)) := by
    intro z hz
    have hd : 0 < ‖D z‖ := norm_pos_iff.2 (hDne z hz)
    have key := hDsq z
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at key
    simp only [hφ, norm_div]
    refine ⟨(div_le_one hd).2 ?_, fun hlt => (div_lt_one hd).2 ?_, fun heq => ?_⟩
    · nlinarith [norm_nonneg z, norm_nonneg (z + Complex.I * s),
        mul_nonneg hs1.le (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
    · nlinarith [norm_nonneg z, norm_nonneg (z + Complex.I * s),
        mul_pos hs1 (show 0 < 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
    · rw [heq] at key
      rw [div_eq_one_iff_eq hd.ne']
      nlinarith [norm_nonneg (z + Complex.I * s)]
  have him : ∀ z : ℂ, ‖z‖ = 1 → (φ z).im - Real.cos w =
      z.im * (1 - s ^ 2) ^ 2 / ((1 + s ^ 2) * Complex.normSq (D z)) := fun z hz => by
    have hN : Complex.normSq (D z) ≠ 0 := fun h => hDne z hz.le (Complex.normSq_eq_zero.1 h)
    have hp : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [← hsin, hφ, Complex.div_im]
    field_simp
    simp [hD, Complex.normSq_apply]
    linear_combination (s * (1 + s ^ 2) - 2 * s * s ^ 2) * h1
  -- the value of the map on the circle, by the angle from the middle of the arc
  have hval : ∀ z : ℂ, ‖z‖ = 1 → ∃ τ ∈ Ioc (-π) π, e * φ z = Circle.exp (μ + τ) ∧
      (φ z).im = Real.cos τ := fun z hz => by
    set u : ℂ := φ z * -Complex.I
    have hu : ‖u‖ = 1 := by simp [u, (hnorm z hz.le).2.2 hz]
    have hu' : u = Complex.exp (u.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hu, Complex.ofReal_one, one_mul]
    refine ⟨u.arg, ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩, ?_, ?_⟩
    · rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp u.arg, ← hu', he]
      ring
    · rw [← Complex.exp_ofReal_mul_I_re, ← hu']
      simp [u]
  refine ⟨fun z => e * φ z, ?_, fun a ha b hb hab => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz hpos => ?_, fun z hz hneg t ht he' => ?_⟩
  · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => hDne z (mem_closedBall_zero_iff.1 hz))
  · have hda := hDne a (mem_closedBall_zero_iff.1 ha)
    have hdb := hDne b (mem_closedBall_zero_iff.1 hb)
    have h := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hne]; exact one_ne_zero)) hab
    simp only [hφ, div_eq_div_iff hda hdb] at h
    have : (a - b) * ((1 - s ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [hD] at h
      push_cast
      linear_combination h - (a - b) * (s : ℂ) ^ 2 * Complex.I_sq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by exact_mod_cast hs1.ne'))
  · simp only [mem_closedBall_zero_iff, norm_mul, hne, one_mul]
    exact (hnorm z (mem_closedBall_zero_iff.1 hz)).1
  · simpa [hne] using (hnorm z hz.le).2.1 hz
  · simpa [hne] using (hnorm z hz.le).2.2 hz
  all_goals
    obtain ⟨τ, hτ, hexp, hre⟩ := hval z hz
    have him' := him z hz
    have hden : 0 < (1 + s ^ 2) * Complex.normSq (D z) :=
      mul_pos (by positivity) (Complex.normSq_pos.2 (hDne z hz.le))
    have habs : |τ| ∈ Icc 0 π := ⟨abs_nonneg τ, abs_le.2 ⟨hτ.1.le, hτ.2⟩⟩
  · have hlt : Real.cos w < Real.cos |τ| := by
      rw [Real.cos_abs, ← hre, ← sub_pos, him']
      exact div_pos (by positivity) hden
    have := abs_lt.1 ((Real.strictAntiOn_cos.lt_iff_gt ⟨hw0.le, hwπ.le⟩ habs).1 hlt)
    exact ⟨μ + τ, ⟨by linarith, by linarith⟩, hexp⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext (hexp.symm.trans he'))
    have hτ' : Real.cos τ = Real.cos (t - μ) := by
      rw [show τ = t - μ + k * (2 * π) by linarith, Real.cos_add_int_mul_two_pi]
    have hlt : Real.cos w < Real.cos (t - μ) := by
      rw [← Real.cos_abs (t - μ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩
        ⟨hw0.le, hwπ.le⟩ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [← hτ', ← hre, ← sub_pos, him'] at hlt
    exact absurd ((div_pos_iff_of_pos_right hden).1 hlt)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)))

variable {V D : Type*} (G : SphereGraph V D)

/-- The middle of a corner is on no arc. -/
theorem cornerPoint_notMem_arc (c e : D) :
    G.cornerPoint c (G.gap c / 2) ∉ G.arc e '' Icc 0 1 := by
  rintro ⟨t, ht, h⟩
  have hg := (G.gap_mem c).1
  have hend : ∀ e, G.cornerPoint c (G.gap c / 2) ≠ G.arc e 0 := fun e h => by
    linarith [(G.rotation_eq_of_cornerPoint_eq ⟨by linarith, by linarith⟩ h).2]
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact hend e h.symm
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact hend (G.flip e) (by rw [G.arc_flip, sub_zero, h])
  exact (G.eq_of_arc_mem ⟨h0, h1⟩).1 _ (h ▸ G.cornerPoint_mem_disc c _)

variable [Finite V] [Finite D]

/-- **The disc of a region with one corner.** -/
theorem exists_monogonDisc (hbase : Surjective G.base) {c : D}
    (huniq : ∀ e, G.sector e = G.sector c → e = c) :
    ∃ g : ℂ → Sphere2, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ∉ G.carrier) ∧
      (∀ z, ‖z‖ = 1 → 0 < z.im → g z ∈ G.arc c '' Ioo 0 1) ∧
      ∀ z, ‖z‖ = 1 → z.im ≤ 0 → g z ∈ G.chart (G.base c) '' sphere 0 1 := by
  have hstep : G.sideStep c = c := huniq _ (G.sector_sideStep c)
  obtain ⟨g, hgc, hgi, hball, hsphere, hang⟩ := G.exists_regionDisc (p := 1) (d := fun _ => c)
    hbase (fun a b _ => Subsingleton.elim a b) (fun _ _ => G.flip_ne c) (fun _ => hstep)
    fun e he => ⟨0, (huniq e he).symm⟩
  obtain ⟨α, β, hα, hβ, hI⟩ := hang 0
  have hrim : g '' sphere 0 1 = G.arc c '' Icc 0 1 ∪ G.corner c :=
    hsphere.trans (iUnion_const _)
  have hrot : G.rotation c = G.flip c := by
    conv_lhs => rw [← hstep, sideStep_apply, G.rotation.apply_symm_apply]
  have hflip : G.arc (G.flip c) 0 = G.arc c 1 := by rw [G.arc_flip, sub_zero]
  have hgap := (G.gap_mem c).1
  -- the interval is shorter than the circle
  have hlen : max α β < min α β + 2 * π := by
    by_contra! hle
    obtain ⟨x, hx, hgx⟩ := hrim.symm.subset
      (Or.inr ⟨G.gap c / 2, ⟨by linarith, by linarith⟩, rfl⟩)
    obtain ⟨τ, rfl⟩ : ∃ τ, (Circle.exp τ : ℂ) = x :=
      (Circle.exp_surjective ⟨x, hx⟩).imp fun τ hτ => congrArg Subtype.val hτ
    obtain ⟨t, ht, he⟩ : ∃ t ∈ uIcc α β, Circle.exp t = Circle.exp τ :=
      ⟨_, Icc_subset_Icc_right hle (Ico_subset_Icc_self
        (toIcoMod_mem_Ico Real.two_pi_pos _ τ)), by
        rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos (min α β) τ, zsmul_eq_mul, Circle.exp_sub,
          Circle.exp_int_mul_two_pi, div_one]⟩
    exact G.cornerPoint_notMem_arc c c (hgx ▸ he ▸ hI t ht)
  have hαβ : min α β < max α β := min_lt_max.2 fun h => by
    subst h
    exact zero_ne_one (G.injOn_arc c (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (hα.symm.trans hβ))
  obtain ⟨h, hc, hi, hmaps, hlt, hcirc, hup, hlow⟩ := exists_discMap hαβ hlen
  set P : ℝ → Sphere2 := fun t => g (Circle.exp t : ℂ)
  have hsphereP : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by simp
  have hPinj : InjOn P (uIcc α β) := fun a ha b hb hab => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext (hgi (hsphereP a) (hsphereP b) hab))
    have h1 : |a - b| < 2 * π := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h1
    simpa [abs_eq_zero.1 (le_antisymm (Int.lt_add_one_iff.1 h1) (abs_nonneg k))] using hk
  refine ⟨g ∘ h, hgc.comp hc hmaps, hgi.comp hi hmaps, fun z hz hcar => ?_,
    fun z hz hpos => ?_, fun z hz hneg => ?_⟩
  · have hz' : h z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hlt z (mem_ball_zero_iff.1 hz))
    exact connectedComponentIn_subset _ _ (hball.subset (mem_image_of_mem g hz')) hcar
  · obtain ⟨t, ht, he⟩ := hup z hz hpos
    obtain ⟨u, hu, hug⟩ := hI t (Ioo_subset_Icc_self ht)
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h0 => ?_, lt_of_le_of_ne hu.2 fun h1 => ?_⟩,
      hug.trans (congrArg g he.symm)⟩
    · have := hPinj (Ioo_subset_Icc_self ht) left_mem_uIcc
        (by rw [← h0] at hug; exact hug.symm.trans hα.symm)
      rcases le_total α β with h | h <;> simp [h] at ht <;> linarith [ht.1, ht.2]
    · have := hPinj (Ioo_subset_Icc_self ht) right_mem_uIcc
        (by rw [h1] at hug; exact hug.symm.trans hβ.symm)
      rcases le_total α β with h | h <;> simp [h] at ht <;> linarith [ht.1, ht.2]
  · have hmem : g (h z) ∈ G.arc c '' Icc 0 1 ∪ G.corner c :=
      hrim.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 (hcirc z hz)))
    have hdisc : ∀ φ, G.cornerPoint c φ ∈ G.chart (G.base c) '' sphere 0 1 := fun φ =>
      ⟨_, mem_sphere_zero_iff_norm.2 (G.norm_cornerPoint c φ), rfl⟩
    rcases hmem with ⟨u, hu, hug⟩ | ⟨φ, -, hφ⟩
    swap
    · exact (show g (h z) ∈ _ from hφ ▸ hdisc φ)
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · show g (h z) ∈ _
      rw [← hug, ← G.cornerPoint_zero]
      exact hdisc 0
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · show g (h z) ∈ _
      rw [← hug, ← hflip, ← hrot, ← G.cornerPoint_gap]
      exact hdisc _
    -- the interval passes through every point of the arc
    exfalso
    set J := P '' uIcc α β
    have hcont : ∀ S ⊆ Icc (0 : ℝ) 1, IsCompact S → IsClosed (G.arc c '' S) := fun S hS hS' =>
      (hS'.image_of_continuousOn ((G.continuousOn_arc c).mono hS)).isClosed
    have hJc : IsPreconnected J := isPreconnected_uIcc.image _
      (hgc.comp (by fun_prop) fun t _ => hsphereP t)
    obtain ⟨x, ⟨t, ht, htx⟩, ⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := isPreconnected_closed_iff.1 hJc _ _
      (hcont _ (Icc_subset_Icc_right hu.2) isCompact_Icc)
      (hcont _ (Icc_subset_Icc_left hu.1) isCompact_Icc)
      (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨v, hv, hvP⟩ := hI t ht
        exact (le_total v u).imp (fun h => ⟨v, ⟨hv.1, h⟩, hvP⟩) fun h => ⟨v, ⟨h, hv.2⟩, hvP⟩)
      ⟨_, ⟨α, left_mem_uIcc, hα⟩, 0, ⟨le_rfl, hu.1⟩, rfl⟩
      ⟨_, ⟨β, right_mem_uIcc, hβ⟩, 1, ⟨hu.2, le_rfl⟩, rfl⟩
    obtain rfl := G.injOn_arc c (Icc_subset_Icc_right hu.2 ha) (Icc_subset_Icc_left hu.1 hb)
      (hax.trans hbx.symm)
    obtain rfl : a = u := le_antisymm ha.2 hb.1
    have hgz : h z = Circle.exp t :=
      hgi (hmaps (mem_closedBall_zero_iff.2 hz.le)) (hsphereP t)
        (hug.symm.trans (hax.trans htx.symm))
    have hne : t ≠ α ∧ t ≠ β := by
      constructor <;> rintro rfl
      · exact h0.ne (G.injOn_arc c (left_mem_Icc.2 zero_le_one) hu
          (hα.symm.trans (htx.trans hax.symm)))
      · exact h1.ne (G.injOn_arc c hu (right_mem_Icc.2 zero_le_one)
          (hax.trans (htx.symm.trans hβ)))
    refine hlow z hz hneg t ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩ hgz
    · exact (min_choice α β).elim (fun h => hne.1 (e.symm.trans h)) fun h => hne.2 (e.symm.trans h)
    · exact (max_choice α β).elim (fun h => hne.1 (e.trans h)) fun h => hne.2 (e.trans h)

/-- A region with one corner of a drawing whose vertices are the meridian discs of radius one half
of a tube: a disc that meets these meridian discs exactly in its lower half circle, with the open
upper half circle on the arc from the corner. -/
theorem exists_cutOffDisc {M : Type*} (hbase : Surjective G.base) {c : D}
    (huniq : ∀ e, G.sector e = G.sector c → e = c) {J : Sphere2 → M} (hJ : Injective J)
    {σ : Circle × ℂ → M} (centre : V → Circle) (side : V → Bool)
    (hcentre : ∀ x w, ‖w‖ ≤ 1 / 2 → σ (x, w) ∈ range J → ∃ v, centre v = x)
    (hchart : ∀ v, ∀ w ∈ ball (0 : ℂ) 2,
      J (G.chart v (mirror (side v) w)) = σ (centre v, w / 2)) :
    ∃ g : ℂ → Sphere2, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        J (g z) ∈ σ '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖z‖ = 1 ∧ z.im ≤ 0) ∧
      ∀ z, ‖z‖ = 1 → 0 < z.im → g z ∈ G.arc c '' Icc 0 1 := by
  obtain ⟨g, hgc, hgi, hball, hup, hlow⟩ := G.exists_monogonDisc hbase huniq
  refine ⟨g, hgc, hgi, fun z hz => ⟨?_, ?_⟩,
    fun z hz hpos => image_mono Ioo_subset_Icc_self (hup z hz hpos)⟩
  · rintro ⟨⟨x, w⟩, ⟨-, hw⟩, he⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨v, rfl⟩ := hcentre x w hw ⟨g z, he.symm⟩
    have h2 : 2 * w ∈ ball (0 : ℂ) 2 := by simp; linarith
    have hgz : g z = G.chart v (mirror (side v) (2 * w)) :=
      hJ (he.symm.trans (by rw [hchart v _ h2, mul_div_cancel_left₀ w two_ne_zero]))
    have hcl : mirror (side v) (2 * w) ∈ closedBall (0 : ℂ) 1 := by simp; linarith
    have hcar : g z ∈ G.carrier := hgz ▸ Or.inl (mem_iUnion.2 ⟨v, _, hcl, rfl⟩)
    have h1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).lt_or_eq.resolve_left fun h =>
      hball z (mem_ball_zero_iff.2 h) hcar
    refine ⟨h1, not_lt.1 fun hpos => ?_⟩
    obtain ⟨t, ht, hgt⟩ := hup z h1 hpos
    exact (G.eq_of_arc_mem ht).1 v ⟨_, hcl, (hgt.trans hgz).symm⟩
  · rintro ⟨h1, hneg⟩
    obtain ⟨u, hu, hgu⟩ := hlow z h1 hneg
    rw [mem_sphere_zero_iff_norm] at hu
    refine ⟨(centre (G.base c), mirror (side (G.base c)) u / 2), ⟨mem_univ _, ?_⟩, ?_⟩
    · simp [hu]
    · rw [← hchart _ _ (by simp [hu]), mirror_mirror, hgu]

end Canon.PropertyR.SphereGraph

end
