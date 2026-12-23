/-
The arcs in which a periodic curve of regular zeros crosses a strip.
-/
import Canon.Lemmas.Port.Analysis.RegularArc
import Canon.Lemmas.Port.Manifold.PlaneCurves.LevelArc
import Canon.Lemmas.Sutured.VerticalArcs.ArcSystem
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Arcs of a periodic curve of zeros

A closed periodic set of regular zeros of a smooth function, transversal to the edges of the
strip, whose part in the strip is covered by topological paths from edge to edge that are
components of it, is there a system of smooth arcs, continued along the curve beyond the edges.
So a strip motion makes it vertical up to height three.

## Main definitions

* `Sutured.turns e`, `Sutured.IsCrossingCurve U f Γ`, `Sutured.IsCrossingPath Γ e`

## Main results

* `Sutured.IsCrossingCurve.exists_stripMotion`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

/-- The translates of a path by turns. -/
def turns (e : ℝ → ℂ) : Set ℂ :=
  {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, z = e s + k * (2 * π : ℝ)}

/-- A closed periodic set made of regular zeros of a smooth function that varies along the edges
of the strip where they meet it. -/
structure IsCrossingCurve (U : Set ℂ) (f : ℂ → ℝ) (Γ : Set ℂ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ f U
  isClosed : IsClosed Γ
  periodic : ∀ z ∈ Γ, ∀ k : ℤ, z + k * (2 * π : ℝ) ∈ Γ
  mem_iff : ∀ z, z ∈ Γ ↔ z ∈ U ∧ f z = 0
  regular : ∀ z ∈ Γ, fderiv ℝ f z ≠ 0
  transverse : ∀ z ∈ Γ, |z.im| = 1 → fderiv ℝ f z 1 ≠ 0

/-- A path from the bottom edge to the top edge in `Γ` and the closed strip, meeting no translate
of itself, whose translates make up whole components of the part of `Γ` in the strip. -/
structure IsCrossingPath (Γ : Set ℂ) (e : ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn e (Icc 0 1)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ Γ
  abs_im_le : ∀ s ∈ Icc (0 : ℝ) 1, |(e s).im| ≤ 1
  im_zero : (e 0).im = -1
  im_one : (e 1).im = 1
  inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
    e s = e t + k * (2 * π : ℝ) → s = t ∧ k = 0
  component : ∀ P : Set ℂ, IsPreconnected P → P ⊆ Γ → (∀ z ∈ P, |z.im| ≤ 1) →
    (P ∩ turns e).Nonempty → P ⊆ turns e

/-- The strip onto the upper half plane. -/
private def toHalfPlane (z : ℂ) : ℂ :=
  I * Complex.exp ((π / 2 : ℝ) * z)

/-- The inverse of `toHalfPlane`, on the plane cut along the lower imaginary half axis. -/
private def ofHalfPlane (w : ℂ) : ℂ :=
  ((2 / π : ℝ) : ℂ) * Complex.log (-I * w)

private theorem toHalfPlane_im (z : ℂ) :
    (toHalfPlane z).im = Real.exp (π / 2 * z.re) * Real.cos (π / 2 * z.im) := by
  simp [toHalfPlane, Complex.exp_re]

private theorem ofHalfPlane_toHalfPlane {z : ℂ} (hz : |z.im| < 2) :
    ofHalfPlane (toHalfPlane z) = z := by
  have hz' := abs_lt.1 hz
  rw [ofHalfPlane, toHalfPlane, show -I * (I * Complex.exp ((π / 2 : ℝ) * z)) =
    Complex.exp ((π / 2 : ℝ) * z) by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul],
    Complex.log_exp (by rw [im_ofReal_mul]; nlinarith [Real.pi_pos])
      (by rw [im_ofReal_mul]; nlinarith [Real.pi_pos]), ← mul_assoc, ← ofReal_mul,
    show 2 / π * (π / 2) = 1 by field_simp, ofReal_one, one_mul]

private theorem toHalfPlane_ofHalfPlane {w : ℂ} (hw : w ≠ 0) :
    toHalfPlane (ofHalfPlane w) = w := by
  rw [ofHalfPlane, toHalfPlane, ← mul_assoc ((π / 2 : ℝ) : ℂ), ← ofReal_mul,
    show π / 2 * (2 / π) = 1 by field_simp, ofReal_one, one_mul,
    Complex.exp_log (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw), ← mul_assoc,
    mul_neg, I_mul_I, neg_neg, one_mul]

private theorem abs_im_le_one_iff_toHalfPlane {z : ℂ} (hz : |z.im| < 2) :
    |z.im| ≤ 1 ↔ 0 ≤ (toHalfPlane z).im := by
  have hz' := abs_lt.1 hz
  rw [toHalfPlane_im, mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
  constructor
  · intro h
    have h' := abs_le.1 h
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  · intro h
    rw [← Real.cos_abs] at h
    by_contra hn
    rw [not_le] at hn
    refine absurd h (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_))
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      nlinarith [Real.pi_pos]
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
      nlinarith [Real.pi_pos]

private theorem div_ofReal_im_aux {w : ℂ} (hw : w.im = 0) :
    (((2 / π : ℝ) : ℂ) / w).im = 0 := by
  simp [Complex.div_im, hw]

private theorem div_ofReal_re_aux {w : ℂ} (hw : w.im = 0) (hw' : w ≠ 0) :
    (((2 / π : ℝ) : ℂ) / w).re ≠ 0 := fun h => by
  refine absurd (Complex.ext h (div_ofReal_im_aux hw) : ((2 / π : ℝ) : ℂ) / w = 0) ?_
  exact div_ne_zero (by exact_mod_cast (by positivity : (2 / π : ℝ) ≠ 0)) hw'

private theorem toHalfPlane_edge {z : ℂ} (hz : |z.im| = 1) :
    (toHalfPlane z).im = 0 ∧ toHalfPlane z ≠ 0 := by
  refine ⟨?_, mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)⟩
  rw [toHalfPlane_im]
  rcases (abs_eq (zero_le_one' ℝ)).1 hz with h | h <;> simp [h]

namespace IsCrossingPath

variable {Γ : Set ℂ} {e : ℝ → ℂ}

/-- A crossing path is injective. -/
theorem injOn (he : IsCrossingPath Γ e) : InjOn e (Icc 0 1) :=
  fun s hs t ht h => (he.inj s hs t ht 0 (by simpa using h)).1

/-- A translate of a crossing path is one. -/
theorem translate (hper : ∀ z ∈ Γ, ∀ k : ℤ, z + k * (2 * π : ℝ) ∈ Γ) (he : IsCrossingPath Γ e)
    (m : ℤ) : IsCrossingPath Γ fun s => e s + m * (2 * π : ℝ) := by
  have hT : turns (fun s => e s + m * (2 * π : ℝ)) = turns e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, k, rfl⟩
      exact ⟨s, hs, m + k, by push_cast; ring⟩
    · rintro _ ⟨s, hs, k, rfl⟩
      exact ⟨s, hs, k - m, by push_cast; ring⟩
  exact ⟨he.continuousOn.add continuousOn_const, fun s hs => hper _ (he.mem s hs) m,
    fun s hs => by simpa using he.abs_im_le s hs, by simpa using he.im_zero,
    by simpa using he.im_one, fun s hs t ht k h => he.inj s hs t ht k (by linear_combination h),
    hT ▸ he.component⟩

end IsCrossingPath

namespace IsCrossingCurve

variable {U : Set ℂ} {f : ℂ → ℝ} {Γ : Set ℂ}

/-- At an edge the curve is a graph over the height. -/
theorem exists_edgeGraph (h : IsCrossingCurve U f Γ) {z₀ : ℂ} (hz : z₀ ∈ Γ)
    (hne : fderiv ℝ f z₀ 1 ≠ 0) :
    ∃ (r : ℝ) (g : ℝ → ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g (Ioo (z₀.im - r) (z₀.im + r)) ∧
      g z₀.im = z₀.re ∧ (∀ y ∈ Ioo (z₀.im - r) (z₀.im + r), (g y : ℂ) + y * I ∈ Γ) ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ Γ → z.re = g z.im := by
  obtain ⟨hzU, hz0⟩ := (h.mem_iff z₀).1 hz
  have hd : HasFDerivAt f (fderiv ℝ f z₀) z₀ :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun z => (f z, z.im)) ((fderiv ℝ f z₀).prod imCLM) z₀ :=
    hd.prodMk imCLM.hasFDerivAt
  have hinj : Injective ((fderiv ℝ f z₀).prod imCLM) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, imCLM_apply] at hv
    have hvre : v = v.re • (1 : ℂ) := by
      apply Complex.ext <;> simp [hv.2]
    have h1 := hv.1
    rw [hvre, map_smul, smul_eq_mul] at h1
    rw [hvre, (mul_eq_zero.1 h1).resolve_right hne, zero_smul]
  obtain ⟨ψ, hxψ, hψU, hψ, -, hψs⟩ := Port.exists_smoothChart h.isOpen
    (h.contDiffOn.prodMk imCLM.contDiff.contDiffOn) hzU (by
      rw [show fderiv ℝ (fun z => (f z, imCLM z)) z₀ = _ from hA.fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((fderiv ℝ f z₀).prod imCLM : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp)).1 hinj⟩)
  have h0 : ((0 : ℝ), z₀.im) ∈ ψ.target := by
    have := ψ.map_source hxψ
    simpa [hψ hxψ, hz0] using this
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds
    (ψ.open_target.mem_nhds h0))
  have hJ : ∀ y ∈ Ioo (z₀.im - r) (z₀.im + r), ((0 : ℝ), y) ∈ ψ.target := fun y hy =>
    hball (by rwa [Real.ball_eq_Ioo])
  refine ⟨r, fun y => (ψ.symm (0, y)).re, hr, reCLM.contDiff.comp_contDiffOn
    (hψs.comp (contDiff_const.prodMk contDiff_id).contDiffOn hJ), ?_, fun y hy => ?_, ?_⟩
  · have := ψ.left_inv hxψ
    simp only [hψ hxψ, imCLM_apply, hz0] at this
    simp only [this]
  · have hs := ψ.map_target (hJ y hy)
    have he := ψ.right_inv (hJ y hy)
    rw [hψ hs] at he
    have him : (ψ.symm (0, y)).im = y := congrArg Prod.snd he
    rw [show ((ψ.symm (0, y)).re : ℂ) + y * I = ψ.symm (0, y) from
      Complex.ext (by simp) (by simp [him])]
    exact (h.mem_iff _).2 ⟨hψU hs, congrArg Prod.fst he⟩
  · filter_upwards [ψ.open_source.mem_nhds hxψ] with z hz hzΓ
    have := ψ.left_inv hz
    simp only [hψ hz, imCLM_apply, ((h.mem_iff z).1 hzΓ).2] at this
    show z.re = (ψ.symm (0, z.im)).re
    rw [this]

/-- The part of the curve in the strip is locally connected. -/
theorem eventually_exists_preconnected (h : IsCrossingCurve U f Γ) {z₀ : ℂ} (hz : z₀ ∈ Γ)
    (hz1 : |z₀.im| ≤ 1) : ∀ᶠ z in 𝓝 z₀, z ∈ Γ → |z.im| ≤ 1 →
      ∃ P : Set ℂ, IsPreconnected P ∧ P ⊆ Γ ∧ (∀ w ∈ P, |w.im| ≤ 1) ∧ z₀ ∈ P ∧ z ∈ P := by
  rcases eq_or_lt_of_le hz1 with h1 | h1
  · obtain ⟨r, g, hr, hg, hg0, hgΓ, hev⟩ := h.exists_edgeGraph hz (h.transverse z₀ hz h1)
    have hw : ∀ᶠ z in 𝓝 z₀, z.im ∈ Ioo (z₀.im - r) (z₀.im + r) :=
      continuous_im.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simp [hr]))
    filter_upwards [hev, hw] with z hzg hzw hzΓ hz'
    set J := Ioo (z₀.im - r) (z₀.im + r) ∩ Icc (-1) 1 with hJ
    refine ⟨(fun y : ℝ => (g y : ℂ) + y * I) '' J, ?_, image_subset_iff.2 fun y hy => hgΓ y hy.1,
      ?_, ⟨z₀.im, ⟨by simp [hr], abs_le.1 hz1⟩, Complex.ext (by simp [hg0]) (by simp)⟩,
      ⟨z.im, ⟨hzw, abs_le.1 hz'⟩, Complex.ext (by simp [hzg hzΓ]) (by simp)⟩⟩
    · exact ((convex_Ioo _ _).inter (convex_Icc _ _)).isPreconnected.image _
        ((continuous_ofReal.comp_continuousOn (hg.continuousOn.mono inter_subset_left)).add
          (by fun_prop))
    · rintro _ ⟨y, hy, rfl⟩
      simpa using abs_le.2 hy.2
  · obtain ⟨hzU, hz0⟩ := (h.mem_iff z₀).1 hz
    obtain ⟨ψ, hxψ, hψ, hψs⟩ :=
      Port.exists_smoothChart_re h.isOpen h.contDiffOn hzU (h.regular z₀ hz)
    set S : Set ℂ := ψ.source ∩ U ∩ {w | |w.im| < 1} with hS
    have hSo : IsOpen S := (ψ.open_source.inter h.isOpen).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have hT : IsOpen (ψ.target ∩ ψ.symm ⁻¹' S) := ψ.isOpen_inter_preimage_symm hSo
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hT.mem_nhds
      (show ψ z₀ ∈ ψ.target ∩ ψ.symm ⁻¹' S from
        ⟨ψ.map_source hxψ, by rw [mem_preimage, ψ.left_inv hxψ]; exact ⟨⟨hxψ, hzU⟩, h1⟩⟩))
    filter_upwards [ψ.open_source.mem_nhds hxψ,
      (ψ.continuousAt hxψ).eventually (Metric.ball_mem_nhds _ hr)] with z hz hzball hzΓ _
    set L := Metric.ball (ψ z₀) r ∩ {p : ℝ × ℝ | p.1 = 0} with hL
    have hLsub : ∀ p ∈ L, p ∈ ψ.target ∧ ψ.symm p ∈ S := fun p hp => hball hp.1
    refine ⟨ψ.symm '' L, ?_, ?_, ?_, ⟨ψ z₀, ⟨Metric.mem_ball_self hr, (hψ _ hxψ).trans hz0⟩,
      ψ.left_inv hxψ⟩, ⟨ψ z, ⟨hzball, (hψ _ hz).trans ((h.mem_iff z).1 hzΓ).2⟩, ψ.left_inv hz⟩⟩
    · exact ((convex_ball _ _).inter (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
        ).isPreconnected.image _ (ψ.continuousOn_symm.mono fun p hp => (hLsub p hp).1)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨ht, hs⟩ := hLsub p hp
      refine (h.mem_iff _).2 ⟨hs.1.2, ?_⟩
      rw [← hψ _ hs.1.1, ψ.right_inv ht]
      exact hp.2
    · rintro _ ⟨p, hp, rfl⟩
      exact (hLsub p hp).2.2.le

/-- An injective path in the curve and the closed strip is in the open strip at inner times. -/
theorem abs_im_lt_of_path (h : IsCrossingCurve U f Γ) {e : ℝ → ℂ} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hc : ContinuousOn e (Icc a b)) (hi : InjOn e (Icc a b))
    (hmem : ∀ t ∈ Icc a b, e t ∈ Γ) (hle : ∀ t ∈ Icc a b, |(e t).im| ≤ 1) : |(e s).im| < 1 := by
  have hsI := Ioo_subset_Icc_self hs
  refine lt_of_le_of_ne (hle s hsI) fun h1 => ?_
  obtain ⟨r, g, hr, -, -, -, hev⟩ :=
    h.exists_edgeGraph (hmem s hsI) (h.transverse _ (hmem s hsI) h1)
  have hev' : ∀ᶠ t in 𝓝[Icc a b] s, (e t).re = g (e t).im := by
    filter_upwards [(hc s hsI).eventually hev, self_mem_nhdsWithin] with t ht ht'
      using ht (hmem t ht')
  rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hs.1 hs.2)] at hev'
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hev'.and (Ioo_mem_nhds hs.1 hs.2))
  set J := Icc (s - d / 2) (s + d / 2)
  have hJ : ∀ t ∈ J, ((e t).re = g (e t).im) ∧ t ∈ Icc a b := fun t ht => by
    obtain ⟨h2, h3⟩ := hball (show dist t s < d by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨h2, Ioo_subset_Icc_self h3⟩
  have hJc : ContinuousOn (fun t => (e t).im) J :=
    continuous_im.comp_continuousOn (hc.mono fun t ht => (hJ t ht).2)
  have hJi : InjOn (fun t => (e t).im) J := fun x hx y hy hxy =>
    hi (hJ x hx).2 (hJ y hy).2 (Complex.ext
      (by rw [(hJ x hx).1, (hJ y hy).1]; simp [show (e x).im = (e y).im from hxy]) hxy)
  have hmemJ : ∀ t, |t - s| ≤ d / 2 → t ∈ J := fun t ht =>
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  have hl := hmemJ (s - d / 2) (by rw [abs_le]; constructor <;> linarith)
  have hr' := hmemJ (s + d / 2) (by rw [abs_le]; constructor <;> linarith)
  have hm := hmemJ s (by simp; linarith)
  have b1 := abs_le.1 (hle _ (hJ _ hl).2)
  have b2 := abs_le.1 (hle _ (hJ _ hr').2)
  rcases hJc.strictMonoOn_of_injOn_Icc' (by linarith) hJi with hmono | hmono <;>
  · have m1 := hmono hl hm (by linarith)
    have m2 := hmono hm hr' (by linarith)
    simp only at m1 m2
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h' | h' <;> linarith

/-- Only the ends of a crossing path are on the edges. -/
theorem abs_im_lt (h : IsCrossingCurve U f Γ) {e : ℝ → ℂ} (he : IsCrossingPath Γ e) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : |(e s).im| < 1 :=
  h.abs_im_lt_of_path hs he.continuousOn he.injOn he.mem he.abs_im_le

/-- Near a point of a crossing path the curve in the strip is the path. -/
theorem eventually_mem_image (h : IsCrossingCurve U f Γ) {e : ℝ → ℂ} (he : IsCrossingPath Γ e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 (e t), z ∈ Γ → |z.im| ≤ 1 → z ∈ e '' Icc 0 1 := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  set A : Set ℂ := e '' Icc 0 1
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn he.continuousOn
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R + 1) / (2 * π))
  have hfar : ∀ᶠ z in 𝓝 (e t), ‖z‖ < R + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_of_le_of_pos (hR _ (mem_image_of_mem e ht)) one_pos)
  have hk : ∀ᶠ z in 𝓝 (e t), ∀ k ∈ Finset.Icc (-(N : ℤ)) N, k ≠ 0 →
      z - (k : ℂ) * ((2 * π : ℝ) : ℂ) ∉ A := by
    refine (eventually_all_finset _).2 fun k _ => ?_
    by_cases hk : k = 0
    · exact Eventually.of_forall fun z h => absurd hk h
    have hne : e t - k * (2 * π : ℝ) ∉ A := by
      rintro ⟨s, hs, hse⟩
      exact hk (he.inj t ht s hs k (by rw [hse]; ring)).2
    filter_upwards [((continuous_id.sub continuous_const).continuousAt (x := e t)).eventually_mem
      (hA.isClosed.isOpen_compl.mem_nhds hne)] with z hz using fun _ => hz
  filter_upwards [h.eventually_exists_preconnected (he.mem t ht) (he.abs_im_le t ht), hfar, hk]
    with z hzP hzR hzk hzΓ hz1
  obtain ⟨P, hPc, hPΓ, hP1, h0, hzP⟩ := hzP hzΓ hz1
  obtain ⟨s, hs, k, hse⟩ := he.component P hPc hPΓ hP1
    ⟨e t, h0, t, ht, 0, by simp⟩ hzP
  have hsA : z - k * (2 * π : ℝ) ∈ A := ⟨s, hs, by rw [hse]; ring⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hsA
  refine absurd hsA (hzk k (Finset.mem_Icc.2 ?_) hk0)
  have hb : |(k : ℝ)| * (2 * π) ≤ ‖z‖ + ‖e s‖ := by
    have : ‖(k : ℂ) * (2 * π : ℝ)‖ ≤ ‖z‖ + ‖e s‖ := by
      rw [show (k : ℂ) * (2 * π : ℝ) = z - e s by rw [hse]; ring]
      exact norm_sub_le _ _
    rwa [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg hp.le] at this
  have hkN : |(k : ℝ)| < N := by
    refine lt_of_le_of_lt ?_ hN
    rw [le_div_iff₀ hp]
    linarith [hR _ (mem_image_of_mem e hs), show ‖id (e s)‖ = ‖e s‖ from rfl]
  rw [abs_lt] at hkN
  have h1 : ((-(N : ℤ) : ℤ) : ℝ) ≤ k := by push_cast; linarith [hkN.1]
  have h2 : (k : ℝ) ≤ ((N : ℤ) : ℝ) := by push_cast; linarith [hkN.2]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A crossing path is run through by a smooth arc that goes on along the curve. -/
theorem exists_arc (h : IsCrossingCurve U f Γ) {e : ℝ → ℂ} (he : IsCrossingPath Γ e) :
    ∃ u, IsStripArc u ∧ u 0 = e 0 ∧ u '' Icc 0 1 = e '' Icc 0 1 ∧
      ∀ p ∈ ({0, 1} : Set ℝ), (∀ᶠ s in 𝓝 p, u s ∈ Γ) ∧
        ∀ V ∈ 𝓝 p, ∀ᶠ z in 𝓝 (u p), z ∈ Γ → z ∈ u '' V := by
  set D : Set ℂ := {w | -I * w ∈ Complex.slitPlane} with hD
  have hDo : IsOpen D := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hD0 : ∀ w ∈ D, w ≠ 0 := fun w hw h0 => Complex.slitPlane_ne_zero hw (by simp [h0])
  have hL : ContDiffOn ℝ ∞ ofHalfPlane D := fun w hw => by
    have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => ((2 / π : ℝ) : ℂ) * Complex.log (-I * w)) w :=
      contDiffAt_const.mul ((Complex.contDiffAt_log hw).comp w (contDiffAt_const.mul contDiffAt_id))
    exact (h1.restrict_scalars ℝ).contDiffWithinAt
  have hLd : ∀ w ∈ D, HasDerivAt ofHalfPlane (((2 / π : ℝ) : ℂ) / w) w := fun w hw => by
    have h1 : HasDerivAt (fun w : ℂ => -I * w) (-I) w := by
      simpa using (hasDerivAt_id w).const_mul (-I)
    refine (((Complex.hasDerivAt_log hw).comp w h1).const_mul ((2 / π : ℝ) : ℂ)).congr_deriv ?_
    field_simp [hD0 w hw]
  have hstripD : ∀ z : ℂ, |z.im| < 2 → toHalfPlane z ∈ D := fun z hz => by
    show -I * (I * Complex.exp ((π / 2 : ℝ) * z)) ∈ Complex.slitPlane
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, Complex.mem_slitPlane_iff,
      Complex.exp_re, Complex.exp_im, im_ofReal_mul]
    have hz' := abs_lt.1 hz
    rcases eq_or_ne z.im 0 with h0 | h0
    · exact .inl (by rw [h0, mul_zero, Real.cos_zero, mul_one]; exact Real.exp_pos _)
    · refine .inr (mul_ne_zero (Real.exp_pos _).ne' fun hs => h0 ?_)
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (x := π / 2 * z.im)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).1 hs
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, |(e s).im| < 2 := fun s hs => by linarith [he.abs_im_le s hs]
  -- the path in the half plane and the function there
  set e' : ℝ → ℂ := fun s => toHalfPlane (e s) with he'
  have hback : ∀ s ∈ Icc (0 : ℝ) 1, ofHalfPlane (e' s) = e s := fun s hs =>
    ofHalfPlane_toHalfPlane (h2 s hs)
  set O : Set ℂ := D ∩ ofHalfPlane ⁻¹' U with hO
  have hOo : IsOpen O := hL.continuousOn.isOpen_inter_preimage hDo h.isOpen
  have he'c : ContinuousOn e' (Icc 0 1) :=
    (Continuous.comp_continuousOn (g := toHalfPlane)
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id)))
      he.continuousOn)
  have he'O : e' '' Icc 0 1 ⊆ O := image_subset_iff.2 fun s hs =>
    ⟨hstripD _ (h2 s hs), by
      rw [mem_preimage, hback s hs]
      exact ((h.mem_iff _).1 (he.mem s hs)).1⟩
  obtain ⟨χ, hχ, hχ1, hχs, hχO⟩ := Port.exists_contDiff_bump
    (isCompact_Icc.image_of_continuousOn he'c) hOo he'O
  set F : ℂ → ℝ := fun w => χ w * f (ofHalfPlane w) with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ O
    · exact hχ.contDiffAt.mul ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hw.2)).comp w
        (hL.contDiffAt (hDo.mem_nhds hw.1)))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => hw (hχO h')] with v hv
      simp [hFdef, image_eq_zero_of_notMem_tsupport hv]
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ w in 𝓝 (e' s), F w = f (ofHalfPlane w) := fun s hs => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 _ (mem_image_of_mem e' hs)] with w hw
    simp [hFdef, hw]
  have hFd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v,
      fderiv ℝ F (e' s) v = fderiv ℝ f (e s) (v * (((2 / π : ℝ) : ℂ) / e' s)) := fun s hs v => by
    have hsD := (he'O (mem_image_of_mem e' hs)).1
    have h1 : HasFDerivAt f (fderiv ℝ f (e s)) (ofHalfPlane (e' s)) := by
      rw [hback s hs]
      exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ((h.mem_iff _).1 (he.mem s hs)).1)
        ).differentiableAt (by simp)).hasFDerivAt
    rw [Filter.EventuallyEq.fderiv_eq (hnear s hs),
      show (fun x => f (ofHalfPlane x)) = f ∘ ofHalfPlane from rfl, (h1.comp (e' s)
      ((hLd _ hsD).hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [smul_eq_mul]
  have hreal : ∀ p, (p = 0 ∨ p = 1) → fderiv ℝ F (e' p) 1 ≠ 0 := fun p hp => by
    have hpI : p ∈ Icc (0 : ℝ) 1 := by rcases hp with rfl | rfl <;> simp
    have h1 : |(e p).im| = 1 := by rcases hp with rfl | rfl <;> simp [he.im_zero, he.im_one]
    obtain ⟨h0, hne⟩ := toHalfPlane_edge h1
    have hre : ((2 / π : ℝ) : ℂ) / e' p = ((2 / π / (e' p).re : ℝ) : ℂ) := by
      conv_lhs => rw [show e' p = ((e' p).re : ℂ) from Complex.ext rfl (by simpa using h0)]
      push_cast
      rfl
    have hre0 : (e' p).re ≠ 0 := fun h' => hne (Complex.ext h' h0)
    rw [hFd p hpI, one_mul, hre, show ((2 / π / (e' p).re : ℝ) : ℂ) =
      (2 / π / (e' p).re) • (1 : ℂ) by simp, map_smul]
    exact mul_ne_zero (by positivity) (h.transverse _ (he.mem p hpI) h1)
  obtain ⟨v, hv, hvimg, hv0, hv1⟩ := Port.PlaneCurves.exists_levelArc hF he'c
    (fun a ha b hb hab => he.injOn ha hb (by rw [← hback a ha, ← hback b hb, hab]))
    (fun s hs => by
      have hlt := h.abs_im_lt he hs
      show 0 < (toHalfPlane (e s)).im
      rw [toHalfPlane_im]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [(abs_lt.1 hlt).1, Real.pi_pos],
          by nlinarith [(abs_lt.1 hlt).2, Real.pi_pos]⟩))
    (toHalfPlane_edge (by simp [he.im_zero])).1 (toHalfPlane_edge (by simp [he.im_one])).1
    (fun s hs => by
      rw [(hnear s hs).self_of_nhds, hback s hs]
      exact ((h.mem_iff _).1 (he.mem s hs)).2)
    (fun s hs h0 => h.regular _ (he.mem s hs) (ContinuousLinearMap.ext fun v => by
      have := DFunLike.congr_fun h0 (v / (((2 / π : ℝ) : ℂ) / e' s))
      rw [hFd s hs, div_mul_cancel₀ _ (div_ne_zero
        (by exact_mod_cast (by positivity : (2 / π : ℝ) ≠ 0))
        (hD0 _ (he'O (mem_image_of_mem e' hs)).1))] at this
      simpa using this))
    (hreal 0 (.inl rfl)) (hreal 1 (.inr rfl))
    (fun s hs => by
      have hsO := he'O (mem_image_of_mem e' hs)
      have hc : ContinuousAt ofHalfPlane (e' s) :=
        (hL.contDiffAt (hDo.mem_nhds hsO.1)).continuousAt
      have h3 : ∀ᶠ w in 𝓝 (e' s), |(ofHalfPlane w).im| < 2 :=
        (continuous_abs.continuousAt.comp (continuous_im.continuousAt.comp hc)).eventually_lt
          continuousAt_const (by
            show |(ofHalfPlane (e' s)).im| < 2
            rw [hback s hs]; exact h2 s hs)
      filter_upwards [hnear s hs, hOo.mem_nhds hsO, h3,
        hc.eventually (by rw [hback s hs]; exact h.eventually_mem_image he hs)]
        with w hw hwO hw2 hwi
      intro hFw hwim
      have hwne := hD0 w hwO.1
      obtain ⟨a, ha, hae⟩ := hwi ((h.mem_iff _).2 ⟨hwO.2, by rw [← hw, hFw]⟩)
        ((abs_im_le_one_iff_toHalfPlane hw2).2 (by rwa [toHalfPlane_ofHalfPlane hwne]))
      exact ⟨a, ha, by show toHalfPlane (e a) = w; rw [hae, toHalfPlane_ofHalfPlane hwne]⟩)
  -- back in the strip
  obtain ⟨W, hW, hWsub, hvW⟩ := hv.smooth
  set u : ℝ → ℂ := fun s => ofHalfPlane (v s) with hu
  have hvD : ∀ s ∈ Icc (0 : ℝ) 1, v s ∈ D := fun s hs => by
    obtain ⟨a, ha, hae⟩ := hvimg.subset (mem_image_of_mem v hs)
    rw [← hae]
    exact (he'O (mem_image_of_mem e' ha)).1
  set U₀ := W ∩ v ⁻¹' D
  have hU₀ : IsOpen U₀ := hvW.continuousOn.isOpen_inter_preimage hW hDo
  have hU₀sub : Icc (0 : ℝ) 1 ⊆ U₀ := fun s hs => ⟨hWsub hs, hvD s hs⟩
  have hus : ContDiffOn ℝ ∞ u U₀ := hL.comp (hvW.mono inter_subset_left) fun s hs => hs.2
  have hud : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (deriv v s * (((2 / π : ℝ) : ℂ) / v s)) s :=
    fun s hs => by
      refine (((hLd _ (hvD s hs)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        s (hv.hasDerivAt hs)).congr_deriv ?_
      simp [smul_eq_mul]
  have huimg : u '' Icc 0 1 = e '' Icc 0 1 := by
    rw [show u = ofHalfPlane ∘ v from rfl, image_comp, hvimg, ← image_comp]
    exact image_congr hback
  have hu0 : u 0 = e 0 := by simp [hu, hv0, hback]
  have hu1 : u 1 = e 1 := by simp [hu, hv1, hback]
  have huarc : IsStripArc u := by
    refine ⟨⟨U₀, hU₀, hU₀sub, hus⟩, fun s hs => ?_, fun a ha b hb k hk => ?_, fun s hs => ?_,
      by rw [hu0, he.im_zero], by rw [hu1, he.im_one], ?_, ?_⟩
    · rw [(hud s hs).deriv]
      exact mul_ne_zero (hv.deriv_ne s hs) (div_ne_zero
        (by exact_mod_cast (by positivity : (2 / π : ℝ) ≠ 0)) (hD0 _ (hvD s hs)))
    · obtain ⟨a', ha', hae⟩ := huimg.subset (mem_image_of_mem u ha)
      obtain ⟨b', hb', hbe⟩ := huimg.subset (mem_image_of_mem u hb)
      rw [← hae, ← hbe] at hk
      obtain ⟨-, rfl⟩ := he.inj a' ha' b' hb' k hk
      refine ⟨hv.injOn ha hb ?_, rfl⟩
      rw [← toHalfPlane_ofHalfPlane (hD0 _ (hvD a ha)),
        ← toHalfPlane_ofHalfPlane (hD0 _ (hvD b hb))]
      exact congrArg toHalfPlane (hae.symm.trans (by simpa using hk) |>.trans hbe)
    · obtain ⟨a, ha, hae⟩ := huimg.subset (mem_image_of_mem u (Ioo_subset_Icc_self hs))
      refine lt_of_le_of_ne (hae ▸ he.abs_im_le a ha) fun h1 => ?_
      have h4 := (toHalfPlane_edge h1).1
      rw [toHalfPlane_ofHalfPlane (hD0 _ (hvD s (Ioo_subset_Icc_self hs)))] at h4
      exact (hv.im_pos s hs).ne' h4
    all_goals
      rw [(hud _ (by simp)).deriv]
      intro h0
    · obtain ⟨h4, h5⟩ := toHalfPlane_edge (z := e 0) (by simp [he.im_zero])
      rw [hv0, show e' 0 = toHalfPlane (e 0) from rfl, mul_im, div_ofReal_im_aux h4, mul_zero,
        zero_add] at h0
      exact hv.transverse_zero ((mul_eq_zero.1 h0).resolve_right (div_ofReal_re_aux h4 h5))
    · obtain ⟨h4, h5⟩ := toHalfPlane_edge (z := e 1) (by simp [he.im_one])
      rw [hv1, show e' 1 = toHalfPlane (e 1) from rfl, mul_im, div_ofReal_im_aux h4, mul_zero,
        zero_add] at h0
      exact hv.transverse_one ((mul_eq_zero.1 h0).resolve_right (div_ofReal_re_aux h4 h5))
  -- carried on along the curve beyond the edges
  have hmemΓ : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ Γ := fun s hs => by
    obtain ⟨a, ha, hae⟩ := huimg.subset (mem_image_of_mem u hs)
    exact hae ▸ he.mem a ha
  have hext : ∀ p ∈ ({0, 1} : Set ℝ), ∃ w : ℝ → ℂ,
      (∀ᶠ s in 𝓝 p, ContDiffAt ℝ ∞ w s ∧ w s ∈ Γ ∧ (s ∈ Icc (0 : ℝ) 1 → w s = u s)) ∧
      (∀ s, (w s).im = (u s).im) ∧
      ∀ V ∈ 𝓝 p, ∀ᶠ z in 𝓝 (u p), z ∈ Γ → z ∈ w '' V := by
    intro p hp
    have hpI : p ∈ Icc (0 : ℝ) 1 := by rcases hp with rfl | rfl <;> simp
    have h1 : |(u p).im| = 1 := by rcases hp with rfl | rfl <;> simp [huarc.im_zero, huarc.im_one]
    have htr : (deriv u p).im ≠ 0 := by
      rcases hp with rfl | rfl
      exacts [huarc.transverse_zero, huarc.transverse_one]
    obtain ⟨r, g, hr, hg, -, hgΓ, hev⟩ :=
      h.exists_edgeGraph (hmemΓ p hpI) (h.transverse _ (hmemΓ p hpI) h1)
    have hc : ContinuousAt u p := (huarc.contDiffAt hpI).continuousAt
    have him : ∀ᶠ s in 𝓝 p, (u s).im ∈ Ioo ((u p).im - r) ((u p).im + r) :=
      (continuous_im.continuousAt.comp hc).eventually_mem (isOpen_Ioo.mem_nhds (by simp [hr]))
    refine ⟨fun s => (g (u s).im : ℂ) + (u s).im * I, ?_, fun s => by simp, fun V hV => ?_⟩
    · filter_upwards [him, hc.eventually hev, hU₀.mem_nhds (hU₀sub hpI)] with s hs1 hs2 hs3
      have h4 : ContDiffAt ℝ ∞ (fun s => (u s).im) s :=
        imCLM.contDiff.contDiffAt.comp s (hus.contDiffAt (hU₀.mem_nhds hs3))
      refine ⟨(ofRealCLM.contDiff.contDiffAt.comp s
        ((hg.contDiffAt (isOpen_Ioo.mem_nhds hs1)).comp s h4)).add
          ((ofRealCLM.contDiff.contDiffAt.comp s h4).mul contDiffAt_const),
        hgΓ _ hs1, fun hsI => ?_⟩
      exact Complex.ext (by simpa using (hs2 (hmemΓ s hsI)).symm) (by simp)
    · have hh : HasStrictDerivAt (fun s => (u s).im) (deriv u p).im p :=
        (imCLM.contDiff.contDiffAt.comp p (huarc.contDiffAt hpI)).hasStrictDerivAt'
          (imCLM.hasFDerivAt.comp_hasDerivAt p (huarc.hasDerivAt hpI)) (by simp)
      have himg : (fun s => (u s).im) '' V ∈ 𝓝 (u p).im := by
        rw [← hh.map_nhds_eq htr]
        exact image_mem_map hV
      filter_upwards [hev, continuous_im.continuousAt.preimage_mem_nhds himg] with z hz hzV hzΓ
      obtain ⟨s, hsV, hse⟩ := hzV
      simp only at hse
      exact ⟨s, hsV, Complex.ext (by simp [hse, hz hzΓ]) (by simp [hse])⟩
  obtain ⟨w₀, hw₀, hw₀im, hw₀V⟩ := hext 0 (by simp)
  obtain ⟨w₁, hw₁, hw₁im, hw₁V⟩ := hext 1 (by simp)
  set u' : ℝ → ℂ := fun s => if s ≤ 0 then w₀ s else if s < 1 then u s else w₁ s with hu'
  have hev0 : u' =ᶠ[𝓝 0] w₀ := by
    filter_upwards [hw₀, gt_mem_nhds zero_lt_one] with s hs hs1
    rcases le_or_gt s 0 with h' | h'
    · simp [hu', h']
    · simp [hu', not_le.2 h', hs1, hs.2.2 ⟨h'.le, hs1.le⟩]
  have hev1 : u' =ᶠ[𝓝 1] w₁ := by
    filter_upwards [hw₁, lt_mem_nhds zero_lt_one] with s hs hs1
    rcases lt_or_ge s 1 with h' | h'
    · simp [hu', not_le.2 hs1, h', hs.2.2 ⟨hs1.le, h'.le⟩]
    · simp [hu', not_le.2 hs1, not_lt.2 h']
  have hevm : ∀ s ∈ Ioo (0 : ℝ) 1, u' =ᶠ[𝓝 s] u := fun s hs => by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    simp [hu', not_le.2 ht.1, ht.2]
  have heq : EqOn u' u (Icc 0 1) := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · rw [hev0.eq_of_nhds, hw₀.self_of_nhds.2.2 hs]
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · rw [hev1.eq_of_nhds, hw₁.self_of_nhds.2.2 hs]
    exact (hevm s ⟨h0, h1⟩).eq_of_nhds
  have hsm : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ u' s := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact hw₀.self_of_nhds.1.congr_of_eventuallyEq hev0
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact hw₁.self_of_nhds.1.congr_of_eventuallyEq hev1
    exact (huarc.contDiffAt hs).congr_of_eventuallyEq (hevm s ⟨h0, h1⟩)
  have htr' : ∀ (p : ℝ) (w : ℝ → ℂ), p ∈ Icc (0 : ℝ) 1 → u' =ᶠ[𝓝 p] w →
      (∀ s, (w s).im = (u s).im) → ContDiffAt ℝ ∞ w p → (deriv u' p).im = (deriv u p).im := by
    intro p w hp hev him hw
    rw [hev.deriv_eq]
    refine (imCLM.hasFDerivAt.comp_hasDerivAt p
      (hw.differentiableAt (by simp)).hasDerivAt).unique ?_
    rw [show (imCLM ∘ w) = (imCLM ∘ u) from funext him]
    exact imCLM.hasFDerivAt.comp_hasDerivAt p (huarc.hasDerivAt hp)
  have ht0 := htr' 0 w₀ (by simp) hev0 hw₀im hw₀.self_of_nhds.1
  have ht1 := htr' 1 w₁ (by simp) hev1 hw₁im hw₁.self_of_nhds.1
  have hfin : ∀ p ∈ ({0, 1} : Set ℝ), ∀ w : ℝ → ℂ, u' =ᶠ[𝓝 p] w →
      (∀ᶠ s in 𝓝 p, w s ∈ Γ) → (∀ V ∈ 𝓝 p, ∀ᶠ z in 𝓝 (u p), z ∈ Γ → z ∈ w '' V) →
      (∀ᶠ s in 𝓝 p, u' s ∈ Γ) ∧ ∀ V ∈ 𝓝 p, ∀ᶠ z in 𝓝 (u' p), z ∈ Γ → z ∈ u' '' V := by
    intro p hp w hev hmem hV'
    refine ⟨by filter_upwards [hev, hmem] with s h1 h2; rwa [h1], fun V hV => ?_⟩
    rw [heq (by rcases hp with rfl | rfl <;> simp)]
    filter_upwards [hV' _ (inter_mem hV hev)] with z hz hzΓ
    obtain ⟨s, ⟨hsV, hse⟩, hsz⟩ := hz hzΓ
    exact ⟨s, hsV, by rw [← hsz]; exact hse⟩
  obtain ⟨N, hN, hNsub, hNs⟩ : ∃ N, IsOpen N ∧ Icc (0 : ℝ) 1 ⊆ N ∧ ContDiffOn ℝ ∞ u' N := by
    have h0 : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ u' s := by
      filter_upwards [hev0.eventuallyEq_nhds, hw₀] with s hs1 hs2
        using hs2.1.congr_of_eventuallyEq hs1
    have h1 : ∀ᶠ s in 𝓝 1, ContDiffAt ℝ ∞ u' s := by
      filter_upwards [hev1.eventuallyEq_nhds, hw₁] with s hs1 hs2
        using hs2.1.congr_of_eventuallyEq hs1
    refine ⟨interior {s | ContDiffAt ℝ ∞ u' s}, isOpen_interior, fun s hs => ?_,
      fun s hs => (show ContDiffAt ℝ ∞ u' s from interior_subset hs).contDiffWithinAt⟩
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact h0
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact h1
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩) fun t ht =>
      hsm t (Ioo_subset_Icc_self ht)
  refine ⟨u', ⟨⟨N, hN, hNsub, hNs⟩, fun s hs => ?_, fun a ha b hb k hk => ?_,
    fun s hs => by rw [heq (Ioo_subset_Icc_self hs)]; exact huarc.abs_im_lt s hs,
    by rw [heq (by simp)]; exact huarc.im_zero, by rw [heq (by simp)]; exact huarc.im_one,
    by rw [ht0]; exact huarc.transverse_zero, by rw [ht1]; exact huarc.transverse_one⟩,
    by rw [heq (by simp), hu0], by rw [image_congr heq, huimg], fun p hp => ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact fun h' => huarc.transverse_zero (by rw [← ht0, h', Complex.zero_im])
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact fun h' => huarc.transverse_one (by rw [← ht1, h', Complex.zero_im])
    rw [(hevm s ⟨h0, h1⟩).deriv_eq]
    exact huarc.deriv_ne s hs
  · rw [heq ha, heq hb] at hk
    exact huarc.inj a ha b hb k hk
  rcases hp with rfl | rfl
  · exact hfin 0 (by simp) w₀ hev0 (hw₀.mono fun s hs => hs.2.1) hw₀V
  · exact hfin 1 (by simp) w₁ hev1 (hw₁.mono fun s hs => hs.2.1) hw₁V

/-- A curve covered by crossing paths is made vertical up to height three by a strip motion. -/
theorem exists_stripMotion (h : IsCrossingCurve U f Γ)
    (hcover : ∀ z ∈ Γ, |z.im| ≤ 1 → ∃ e, IsCrossingPath Γ e ∧ z ∈ turns e) :
    ∃ G, IsStripMotion G ∧ ∀ z z' : ℂ, |z.im| ≤ 3 → |z'.im| ≤ 3 → z.re = z'.re →
      z ∈ G 1 '' Γ → z' ∈ G 1 '' Γ := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  -- the crossings of the bottom edge
  set B : Set ℂ := {z | z ∈ Γ ∧ z.im = -1 ∧ z.re ∈ Ico 0 (2 * π)} with hB
  have hBfin : B.Finite := by
    set C : Set ℂ := Γ ∩ (Icc 0 (2 * π) ×ℂ {-1})
    have hC : IsCompact C := (isCompact_Icc.reProdIm isCompact_singleton).inter_left h.isClosed
    refine (hC.finite ?_).subset fun z hz =>
      ⟨hz.1, mem_reProdIm.2 ⟨Ico_subset_Icc_self hz.2.2, hz.2.1⟩⟩
    suffices hd : Cᶜ ∈ codiscreteWithin C by
      simpa only [inter_self] using isDiscrete_of_codiscreteWithin hd
    refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun z hz => ?_
    obtain ⟨hzΓ, hzK⟩ : z ∈ Γ ∧ z ∈ Icc 0 (2 * π) ×ℂ {-1} := hz
    have him : z.im = -1 := by simpa using (mem_reProdIm.1 hzK).2
    obtain ⟨r, g, -, -, hg0, -, hev⟩ :=
      h.exists_edgeGraph hzΓ (h.transverse z hzΓ (by simp [him]))
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwne
    refine .inl fun hwC => hwne ?_
    have hwim : w.im = -1 := by simpa using (mem_reProdIm.1 hwC.2).2
    exact Complex.ext (by rw [hw hwC.1, hwim, ← him, hg0]) (hwim.trans him.symm)
  have : Finite B := hBfin.to_subtype
  have hfloor : ∀ z : ℂ, (z + ((-⌊z.re / (2 * π)⌋ : ℤ) : ℂ) * (2 * π : ℝ)).re ∈ Ico 0 (2 * π) :=
    fun z => by
      have h1 := Int.floor_le (z.re / (2 * π))
      have h2 := Int.lt_floor_add_one (z.re / (2 * π))
      rw [le_div_iff₀ hp] at h1
      rw [div_lt_iff₀ hp] at h2
      simp only [Int.cast_neg, neg_mul, add_re, neg_re, mul_re, intCast_re, intCast_im, ofReal_re,
        ofReal_im, mul_zero, sub_zero]
      constructor <;> linarith
  have hstart : ∀ b : B, ∃ e, IsCrossingPath Γ e ∧ e 0 = b := by
    rintro ⟨b, hb, hbim, hbre⟩
    obtain ⟨e, he, s, hs, k, hse⟩ := hcover b hb (by simp [hbim])
    have hes : (e s).im = -1 := by simpa [hse] using hbim
    have hs0 : s = 0 := by
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · exact h0.symm
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · rw [h1, he.im_one] at hes; norm_num at hes
      have := h.abs_im_lt he ⟨h0, h1⟩
      rw [hes] at this
      norm_num at this
    exact ⟨_, he.translate h.periodic k, by subst hs0; exact hse.symm⟩
  choose e he he0 using hstart
  choose u hu hu0 huimg hend using fun b => h.exists_arc (he b)
  have hsame : ∀ b b' : B, ∀ z ∈ turns (e b), z ∈ turns (e b') → turns (e b) ⊆ turns (e b') := by
    rintro b b' z ⟨s, hs, k, rfl⟩ hz
    set P := (fun t => e b t + k * (2 * π : ℝ)) '' Icc 0 1
    have hP : P ⊆ turns (e b') := (he b').component P
      (isPreconnected_Icc.image _ ((he b).continuousOn.add continuousOn_const))
      (image_subset_iff.2 fun t ht => h.periodic _ ((he b).mem t ht) k)
      (by rintro _ ⟨t, ht, rfl⟩; simpa using (he b).abs_im_le t ht)
      ⟨_, mem_image_of_mem _ hs, hz⟩
    rintro _ ⟨t, ht, m, rfl⟩
    obtain ⟨t', ht', m', he'⟩ := hP (mem_image_of_mem _ ht)
    exact ⟨t', ht', m' + (m - k), by push_cast at he' ⊢; linear_combination he'⟩
  have hsys : IsStripSystem u := by
    refine ⟨hu, fun b b' s hs t ht k hk => ?_⟩
    obtain ⟨a, ha, hae⟩ := (huimg b).subset (mem_image_of_mem _ hs)
    obtain ⟨a', ha', hae'⟩ := (huimg b').subset (mem_image_of_mem _ ht)
    rw [← hae, ← hae'] at hk
    obtain ⟨r, hr, m, hre⟩ := hsame b b' (e b a) ⟨a, ha, 0, by simp⟩ ⟨a', ha', k, hk⟩
      (show e b 0 ∈ turns (e b) from ⟨0, by simp, 0, by simp⟩)
    -- the bottom end of one is that of the other
    have him : (e b' r).im = -1 := by
      have := congrArg Complex.im hre
      simpa [(he b).im_zero] using this.symm
    have hr0 : r = 0 := by
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · exact h0.symm
      rcases eq_or_lt_of_le hr.2 with h1 | h1
      · rw [h1, (he b').im_one] at him; norm_num at him
      have := h.abs_im_lt (he b') ⟨h0, h1⟩
      rw [him] at this
      norm_num at this
    rw [hr0, he0, he0] at hre
    have hm : m = 0 := by
      have h1 := congrArg Complex.re hre
      simp at h1
      have h2 := b.2.2.2
      have h3 := b'.2.2.2
      have h4 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [h2.2, h3.1]
      have h5 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by linarith [h2.1, h3.2]
      have h6 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h4 hp.le
      have h7 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h5 hp.le
      omega
    exact Subtype.ext (by simpa [hm] using hre)
  refine exists_stripMotion_vertical hsys h.isClosed h.periodic (fun b => ?_) (fun z hz hz1 => ?_)
    (fun b p hp' => (hend b p hp').1) fun b p hp' => (hend b p hp').2
  · rw [huimg]
    exact image_subset_iff.2 (he b).mem
  obtain ⟨e', he', hze'⟩ := hcover z hz hz1
  set k : ℤ := -⌊(e' 0).re / (2 * π)⌋
  set b : B := ⟨e' 0 + k * (2 * π : ℝ), h.periodic _ (he'.mem 0 (by simp)) k,
    by simp [he'.im_zero], hfloor (e' 0)⟩
  have hsub : turns e' ⊆ turns (e b) := by
    have hP : e' '' Icc 0 1 ⊆ turns (e b) := (he b).component _
      (isPreconnected_Icc.image _ he'.continuousOn) (image_subset_iff.2 he'.mem)
      (by rintro _ ⟨t, ht, rfl⟩; exact he'.abs_im_le t ht)
      ⟨e' 0, mem_image_of_mem _ (by simp), 0, by simp, -k, by rw [he0]; simp [b]⟩
    rintro _ ⟨t, ht, m, rfl⟩
    obtain ⟨t', ht', m', hte⟩ := hP (mem_image_of_mem _ ht)
    exact ⟨t', ht', m' + m, by rw [hte]; push_cast; ring⟩
  obtain ⟨t, ht, m, hte⟩ := hsub hze'
  obtain ⟨a, ha, hae⟩ := (huimg b).superset (mem_image_of_mem _ ht)
  exact ⟨b, a, ha, m, by rw [hae, hte]⟩

end IsCrossingCurve

end Sutured
