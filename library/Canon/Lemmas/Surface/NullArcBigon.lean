/-
A null arc of a torus with one boundary circle crushed cuts off a bigon in a chart.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.Surface.SideCollar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The bigon of a null arc

On a compact surface let an open set `U` have a simple closed curve as frontier, with the outside
on the other side, and let `G` crush that curve to a point of the torus and be bijective from `U`
to the rest. An arc of the closure of `U` between two points of the curve whose lift returns to
its start cuts off, with an arc of the curve, a cell of a chart of the surface in which the curve
is the unit circle. In this cell no arc from the curve to the curve runs on a meridian `G.1 = 1`.

Route: in the unit disc less its centre the radial coordinate joins a collar of the curve to the
plane of the lift, made round by the Schoenflies theorem; there the arc is a crosscut, and the
cell cut off from the centre maps into the inside of the lifted loop, which holds no other
translate of the base point.

## Main results

* `Surface.exists_bigonChart_of_null_arc`
-/

open Set Function Filter Metric Topology
open scoped Real

noncomputable section

namespace Surface

/-- The covering of the torus by the plane. -/
private def torusExp (z : ℂ) : Circle × Circle :=
  (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))

private theorem continuous_torusExp : Continuous torusExp := by
  unfold torusExp
  fun_prop

private theorem torusExp_zero : torusExp 0 = 1 := by
  simp [torusExp, Prod.ext_iff]

private theorem torusExp_eq_iff {z w : ℂ} :
    torusExp z = torusExp w ↔ ∃ m n : ℤ, z = w + ((m : ℂ) + n * Complex.I) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [torusExp, Prod.ext_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simpa using mul_left_cancel₀ hπ (show 2 * π * z.re = 2 * π * (w.re + m) by linarith)
    · simpa using mul_left_cancel₀ hπ (show 2 * π * z.im = 2 * π * (w.im + n) by linarith)
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp; ring⟩, n, by simp; ring⟩

/-- The principal inverse of the covering. -/
private def torusLog (p : Circle × Circle) : ℂ :=
  ⟨Complex.arg p.1 / (2 * π), Complex.arg p.2 / (2 * π)⟩

private theorem torusExp_torusLog (p : Circle × Circle) : torusExp (torusLog p) = p := by
  have h : ∀ c : Circle, Circle.exp (2 * π * (Complex.arg c / (2 * π))) = c := fun c => by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact Circle.exp_arg c
  exact Prod.ext (h p.1) (h p.2)

private theorem torusLog_one : torusLog 1 = 0 := by
  apply Complex.ext <;> simp [torusLog]

private theorem continuousAt_torusLog {p : Circle × Circle} (h1 : 0 < (p.1 : ℂ).re)
    (h2 : 0 < (p.2 : ℂ).re) : ContinuousAt torusLog p := by
  have harg : ∀ c : Circle, 0 < (c : ℂ).re → ContinuousAt (fun c : Circle => Complex.arg c) c :=
    fun c hc => (Complex.continuousAt_arg (Or.inl hc)).comp continuous_subtype_val.continuousAt
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((((harg _ h1).comp continuousAt_fst).div_const _).prodMk
      (((harg _ h2).comp continuousAt_snd).div_const _))

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]

/-- Inside the punctured unit disc a coordinate `Θ` with values in the plane less the origin,
and around its circle a collar, for the crushed curve. -/
private structure Model (U : Set B) (G : B → Circle × Circle) where
  /-- The surface from a domain of the punctured plane. -/
  q : ℂ → B
  /-- The lift of `G` in the punctured closed disc. -/
  Θ : ℂ → ℂ
  /-- The domain, free of the other translates of the origin. -/
  dom : Set ℂ
  isOpen_dom : IsOpen dom
  mem_dom : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → (‖w‖ = 1 ∨ torusExp (Θ w) ≠ 1) → w ∈ dom
  zero_notMem : (0 : ℂ) ∉ dom
  continuousAt_q : ∀ w ∈ dom, ContinuousAt q w
  locally_injOn : ∀ w ∈ dom, ∃ W ∈ 𝓝 w, InjOn q W
  mem_frontier : ∀ w ∈ dom, (q w ∈ frontier U ↔ ‖w‖ = 1)
  mem_open : ∀ w ∈ dom, ‖w‖ < 1 → q w ∈ U
  continuousOn_Θ : ContinuousOn Θ {0}ᶜ
  lift : ∀ w ∈ dom, ‖w‖ ≤ 1 → G (q w) = torusExp (Θ w)
  Θ_eq_zero : ∀ w ∈ closedBall (0 : ℂ) 1 \ {0}, (Θ w = 0 ↔ ‖w‖ = 1)
  Θ_injOn : InjOn Θ (ball 0 1 \ {0})
  q_injOn : InjOn q (sphere 0 1)
  exists_radius : ∀ s : ℝ, ∃ δ > 0, ∀ w ∈ closedBall (0 : ℂ) 1 \ {0}, ‖Θ w‖ ≤ s → δ ≤ ‖w‖
  exists_point : ∀ z : ℂ, z ≠ 0 → ∃ w ∈ ball (0 : ℂ) 1 \ {0}, Θ w = z
  exists_curvePoint : ∀ x ∈ frontier U, ∃ w ∈ sphere (0 : ℂ) 1, q w = x

private theorem exists_model (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source)
    {U : Set B} (hU : IsOpen U) (hK : IsSimpleClosedCurve (frontier U))
    (hout : frontier U ⊆ closure (closure U)ᶜ) {G : B → Circle × Circle}
    (hGc : ContinuousOn G (closure U)) (hG1 : ∀ x ∈ closure U, G x = 1 ↔ x ∈ frontier U)
    (hGi : InjOn G U) (hGs : G '' closure U = univ) : Nonempty (Model U G) := by
  classical
  obtain ⟨c, hc, hc0, hcU⟩ := exists_sideCollar hB hU hK hout
  have hmem0 : ∀ z, c (z, 0) ∈ frontier U := fun z => hc0 ▸ mem_range_self z
  have hcl : ∀ z t, t ≤ 0 → c (z, t) ∈ closure U := fun z t ht => by
    rcases ht.lt_or_eq with h | rfl
    exacts [subset_closure ((hcU z t).2 h), frontier_subset_closure (hmem0 z)]
  have hfrU : ∀ x ∈ frontier U, x ∉ U := fun x hx => (hU.frontier_eq ▸ hx).2
  have hne1 : ∀ x ∈ U, G x ≠ 1 := fun x hx h => hfrU x ((hG1 x (subset_closure hx)).1 h) hx
  have hfre : ∀ z t, c (z, t) ∈ frontier U ↔ t = 0 := fun z t => by
    refine ⟨fun h => ?_, fun h => h ▸ hmem0 z⟩
    obtain ⟨z', hz'⟩ := hc0.ge h
    exact (congrArg Prod.snd (hc.injective hz')).symm
  have hGcc : ContinuousOn (fun p : Circle × ℝ => G (c p)) {p | p.2 ≤ 0} :=
    hGc.comp hc.continuous.continuousOn fun p hp => hcl p.1 p.2 hp
  -- a thin collar whose image has a principal lift
  obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ z, ∀ t ∈ Icc (-ε) 0,
      0 < ((G (c (z, t))).1 : ℂ).re ∧ 0 < ((G (c (z, t))).2 : ℂ).re := by
    let W : Set (Circle × Circle) := {p | 0 < (p.1 : ℂ).re} ∩ {p | 0 < (p.2 : ℂ).re}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_fst))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp continuous_snd)))
    set O : Set (Circle × ℝ) := ({p | p.2 ≤ 0} ∩ (fun p => G (c p)) ⁻¹' Wᶜ)ᶜ
    have hO : IsOpen O := (hGcc.preimage_isClosed_of_isClosed
      (isClosed_le continuous_snd continuous_const) hW.isClosed_compl).isOpen_compl
    have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ O := by
      rintro ⟨z, t⟩ ⟨-, ht⟩ ⟨-, hp⟩
      obtain rfl : t = 0 := ht
      refine hp ?_
      show G (c (z, 0)) ∈ W
      rw [(hG1 _ (hcl z 0 le_rfl)).2 (hmem0 z)]
      simp [W]
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hO hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    refine ⟨δ / 2, half_pos hδ, fun z t ht => ?_⟩
    by_contra h
    exact huv ⟨hu (mem_univ z), hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos ht.2]; linarith [ht.1])⟩
      ⟨ht.2, h⟩
  -- directions
  set dir : ℂ → Circle := fun z => Circle.exp (Complex.arg z)
  have hdir : ∀ z : ℂ, z ≠ 0 → (dir z : ℂ) = z / ‖z‖ := fun z hz => by
    rw [eq_div_iff (by simpa using hz), mul_comm]
    simpa [dir, Circle.coe_exp] using Complex.norm_mul_exp_arg_mul_I z
  have hdirm : ∀ (u : Circle) (r : ℝ), 0 < r → dir ((r : ℂ) * u) = u := fun u r hr => by
    apply Circle.coe_injective
    rw [hdir _ (mul_ne_zero (by simpa using hr.ne') u.coe_ne_zero), norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (by simpa using hr.ne')]
  have hdirc : ∀ z : ℂ, z ≠ 0 → ContinuousAt dir z := fun z hz => by
    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by simpa using hz)).congr ?_
    filter_upwards [eventually_ne_nhds hz] with y hy using (hdir y hy).symm
  have hnd : ∀ z : ℂ, z ≠ 0 → (‖z‖ : ℂ) * dir z = z := fun z hz => by
    rw [hdir z hz, mul_div_cancel₀ _ (by simpa using hz)]
  -- the lift of the collar on the closed disc
  set h : ℂ → ℂ := fun z => torusLog (G (c (dir z, -(ε * ‖z‖))))
  have hrange : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → -(ε * r) ∈ Icc (-ε) 0 := fun hr =>
    ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
  have hexp : ∀ z, torusExp (h z) = G (c (dir z, -(ε * ‖z‖))) := fun z => torusExp_torusLog _
  have hh0 : h 0 = 0 := by
    show torusLog (G (c (dir 0, -(ε * ‖(0 : ℂ)‖)))) = 0
    rw [norm_zero, mul_zero, neg_zero, (hG1 _ (hcl _ 0 le_rfl)).2 (hmem0 _), torusLog_one]
  have hhc : ContinuousOn h (closedBall 0 1) := by
    set m : Circle × ℝ → ℂ := fun p => (p.2 : ℂ) * p.1
    have hF : ContinuousOn (fun p : Circle × ℝ => torusLog (G (c (p.1, -(ε * p.2)))))
        (univ ×ˢ Icc 0 1) := by
      intro p hp
      have h1 := hεG p.1 _ (hrange hp.2)
      have hg : ContinuousOn (fun q : Circle × ℝ => G (c (q.1, -(ε * q.2))))
          (univ ×ˢ Icc 0 1) :=
        hGcc.comp (by fun_prop : Continuous fun q : Circle × ℝ => (q.1, -(ε * q.2))).continuousOn
          fun q hq => (hrange hq.2).2
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun q : Circle × ℝ => G (c (q.1, -(ε * q.2))))
        (continuousAt_torusLog h1.1 h1.2) (hg p hp)
    rw [continuousOn_iff_isClosed]
    intro T hT
    refine ⟨m '' ((univ ×ˢ Icc 0 1) ∩ (fun p => torusLog (G (c (p.1, -(ε * p.2))))) ⁻¹' T),
      (((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
        (hF.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) hT)
        inter_subset_left).image (by fun_prop)).isClosed, ?_⟩
    have hval : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1,
        h (m p) = torusLog (G (c (p.1, -(ε * p.2)))) := by
      rintro ⟨u, r⟩ ⟨-, hr⟩
      rcases hr.1.eq_or_lt with rfl | hr0
      · simp [m, hh0, (hG1 _ (hcl u 0 le_rfl)).2 (hmem0 u), torusLog_one]
      · have hnorm : ‖m (u, r)‖ = r := by simp [m, Circle.norm_coe, abs_of_pos hr0]
        show torusLog (G (c (dir (m (u, r)), -(ε * ‖m (u, r)‖)))) = _
        rw [hnorm, hdirm u r hr0]
    ext z
    constructor
    · rintro ⟨hzT, hz⟩
      refine ⟨?_, hz⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · refine ⟨(1, 0), ⟨⟨mem_univ _, by simp⟩, ?_⟩, by simp [m]⟩
        show torusLog _ ∈ T
        rw [← hval (1, 0) ⟨mem_univ _, by simp⟩]
        simpa [m] using hzT
      · have hp : ((dir z, ‖z‖) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
          ⟨mem_univ _, norm_nonneg z, mem_closedBall_zero_iff.1 hz⟩
        refine ⟨(dir z, ‖z‖), ⟨hp, ?_⟩, hnd z hz0⟩
        show torusLog _ ∈ T
        rw [← hval _ hp]
        simpa [m, hnd z hz0] using hzT
    · rintro ⟨⟨p, ⟨hp, hpT⟩, rfl⟩, hz⟩
      exact ⟨by show h (m p) ∈ T; rw [hval p hp]; exact hpT, hz⟩
  have hh_eq0 : ∀ z ∈ closedBall (0 : ℂ) 1, h z = 0 → z = 0 := by
    intro z hz h0
    by_contra hz0
    have := hexp z
    rw [h0, torusExp_zero] at this
    refine hne1 _ ((hcU _ _).2 ?_) this.symm
    nlinarith [norm_pos_iff.2 hz0]
  have hhi : InjOn h (closedBall 0 1) := by
    intro y hy z hz hyz
    rcases eq_or_ne y 0 with rfl | hy0
    · exact (hh_eq0 z hz (hyz ▸ hh0)).symm
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hh_eq0 y hy (hyz.trans hh0)
    have heq : c (dir y, -(ε * ‖y‖)) = c (dir z, -(ε * ‖z‖)) :=
      hGi ((hcU _ _).2 (by nlinarith [norm_pos_iff.2 hy0]))
        ((hcU _ _).2 (by nlinarith [norm_pos_iff.2 hz0])) (by rw [← hexp, ← hexp, hyz])
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective heq)
    rw [← hnd y hy0, ← hnd z hz0, show dir y = dir z from h1,
      show ‖y‖ = ‖z‖ from mul_left_cancel₀ hε.ne' (neg_inj.1 h2)]
  -- the plane of the lift made round
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun u => u, continuous_subtype_val, Circle.coe_injective, Jordan.range_coe_circle⟩
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hJ' : Jordan.IsJordanCurve (h '' sphere 0 1) :=
    ⟨fun u => h u, hhc.comp_continuous continuous_subtype_val fun u => hsph u.2,
      fun u v huv => Circle.coe_injective (hhi (hsph u.2) (hsph v.2) huv), by
      rw [← Jordan.range_coe_circle, ← range_comp]; rfl⟩
  obtain ⟨Ψ, hΨ⟩ := Jordan.exists_homeomorph_plane hJ hJ' (hhc.mono hsph) (hhi.mono hsph) rfl
  have hΨball : Ψ '' ball 0 1 = h '' ball 0 1 := by
    rw [← Jordan.inside_sphere one_pos, ← Jordan.inside_image, hΨ.image_eq,
      Jordan.inside_image_sphere hhc hhi, Jordan.inside_sphere one_pos]
  set H : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then h z else Ψ z
  have hHc : Continuous H := by
    have hfr : ∀ z ∈ frontier {z : ℂ | ‖z‖ ≤ 1}, h z = Ψ z := fun z hz => (hΨ
      (mem_sphere_zero_iff_norm.2
        (frontier_le_subset_eq continuous_norm continuous_const hz))).symm
    refine continuous_if hfr ?_ Ψ.continuous.continuousOn
    rw [(isClosed_le continuous_norm continuous_const).closure_eq]
    exact hhc.mono fun z hz => mem_closedBall_zero_iff.2 hz
  have hHin : ∀ z ∈ closedBall (0 : ℂ) 1, H z = h z := fun z hz =>
    if_pos (mem_closedBall_zero_iff.1 hz)
  have hsplit : ∀ z, ¬‖z‖ ≤ 1 → ∀ y ∈ closedBall (0 : ℂ) 1, h y ≠ Ψ z := by
    intro z hz y hy hyz
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy1 | hy1
    · obtain ⟨x, hx, hxy⟩ := hΨball.ge (mem_image_of_mem h (mem_ball_zero_iff.2 hy1))
      exact hz (Ψ.injective (hxy.trans hyz) ▸ (mem_ball_zero_iff.1 hx).le)
    · exact hz (Ψ.injective ((hΨ (mem_sphere_zero_iff_norm.2 hy1)).trans hyz) ▸ hy1.le)
  have hHi : Injective H := by
    intro y z hyz
    by_cases hy : ‖y‖ ≤ 1 <;> by_cases hz : ‖z‖ ≤ 1 <;> simp only [H, hy, hz, if_true,
      if_false] at hyz
    · exact hhi (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hz) hyz
    · exact absurd hyz (hsplit z hz y (mem_closedBall_zero_iff.2 hy))
    · exact absurd hyz.symm (hsplit y hy z (mem_closedBall_zero_iff.2 hz))
    · exact Ψ.injective hyz
  have hHs : Surjective H := by
    intro y
    obtain ⟨z, rfl⟩ := Ψ.surjective y
    rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
    · obtain ⟨x, hx, hxz⟩ := hΨball.le (mem_image_of_mem Ψ (mem_ball_zero_iff.2 hz))
      exact ⟨x, by rw [hHin x (ball_subset_closedBall hx), hxz]⟩
    · exact ⟨z, by
        rw [hHin z (mem_closedBall_zero_iff.2 hz.le), hΨ (mem_sphere_zero_iff_norm.2 hz)]⟩
    · exact ⟨z, if_neg (not_le.2 hz)⟩
  have hH0 : ∀ z, H z = 0 ↔ z = 0 := fun z => by
    have : H 0 = 0 := by rw [hHin 0 (by simp), hh0]
    exact ⟨fun h => hHi (h.trans this.symm), fun h => h ▸ this⟩
  -- the points off the crushed curve
  have : Nonempty B := ⟨c (1, 0)⟩
  set π' : ℂ → B := fun y => invFunOn G U (torusExp y)
  have hπ : ∀ y, torusExp y ≠ 1 → π' y ∈ U ∧ G (π' y) = torusExp y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hGs.ge (mem_univ (torusExp y))
    have hxU : x ∈ U := by
      by_contra hxU
      exact hy (hxy ▸ (hG1 x hx).2 (hU.frontier_eq ▸ ⟨hx, hxU⟩))
    exact ⟨invFunOn_mem ⟨x, hxU, hxy⟩, invFunOn_eq ⟨x, hxU, hxy⟩⟩
  have hπc : ∀ y, torusExp y ≠ 1 → ContinuousAt π' y := by
    intro y hy
    rw [continuousAt_def]
    intro N hN
    obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
    have hC : IsClosed (G '' (closure U ∩ Oᶜ)) :=
      ((isClosed_closure.inter hO.isClosed_compl).isCompact.image_of_continuousOn
        (hGc.mono inter_subset_left)).isClosed
    have hyC : torusExp y ∉ G '' (closure U ∩ Oᶜ) := by
      rintro ⟨x, ⟨hx, hxO⟩, hxy⟩
      have hxU : x ∈ U := by
        by_contra hxU
        exact hy (hxy ▸ (hG1 x hx).2 (hU.frontier_eq ▸ ⟨hx, hxU⟩))
      exact hxO (hGi hxU (hπ y hy).1 (hxy.trans (hπ y hy).2.symm) ▸ hyO)
    filter_upwards [continuous_torusExp.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
      hyC), continuous_torusExp.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hy)] with z hz hz1
    by_contra hzO
    exact hz ⟨π' z, ⟨subset_closure (hπ z hz1).1, fun h => hzO (hON h)⟩, (hπ z hz1).2⟩
  -- the coordinate
  set ζ : ℂ → ℂ := fun w => (((1 - ‖w‖) / ‖w‖ ^ 2 : ℝ) : ℂ) * w
  set Θ : ℂ → ℂ := H ∘ ζ
  have hζn : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ‖ζ w‖ = (1 - ‖w‖) / ‖w‖ := fun w hw hw1 => by
    simp only [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))]
    field_simp
  have hζd : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → dir (ζ w) = dir w := fun w hw hw1 => by
    have hpos : 0 < (1 - ‖w‖) / ‖w‖ ^ 2 * ‖w‖ :=
      mul_pos (div_pos (by linarith) (by positivity)) (norm_pos_iff.2 hw)
    rw [show ζ w = (((1 - ‖w‖) / ‖w‖ ^ 2 * ‖w‖ : ℝ) : ℂ) * dir w by
      rw [Complex.ofReal_mul, mul_assoc, hnd w hw]]
    exact hdirm _ _ hpos
  have hζc : ContinuousOn ζ {0}ᶜ := fun w hw => by
    have hw0 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
    exact ((Complex.continuous_ofReal.continuousAt.comp
      ((continuous_const.sub continuous_norm).continuousAt.div
        (continuous_norm.pow 2).continuousAt hw0)).mul continuousAt_id).continuousWithinAt
  have hΘc : ContinuousOn Θ {0}ᶜ := hHc.comp_continuousOn hζc
  have hne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ζ w ≠ 0 := fun w hw hw1 h0 => by
    have h2 := hζn w hw hw1.le
    rw [h0, norm_zero, eq_comm, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2 <;> [linarith; exact hw (norm_eq_zero.1 h2)]
  set q : ℂ → B := fun w =>
    if 1 / 2 ≤ ‖w‖ then c (dir w, ε * ((‖w‖ - 1) / ‖w‖)) else π' (Θ w)
  have hcollar : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → q w = c (dir w, ε * ((‖w‖ - 1) / ‖w‖)) := fun w hw =>
    if_pos hw
  have hhalf : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → w ≠ 0 := fun w hw h => by norm_num [h] at hw
  have hround : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ < 1 →
      Θ w = h (ζ w) ∧ c (dir w, ε * ((‖w‖ - 1) / ‖w‖)) = c (dir (ζ w), -(ε * ‖ζ w‖)) := by
    intro w h1 h2
    have hw : w ≠ 0 := hhalf w h1
    refine ⟨hHin _ (mem_closedBall_zero_iff.2 ?_), ?_⟩
    · rw [hζn w hw h2.le, div_le_one (norm_pos_iff.2 hw)]
      linarith
    · rw [hζd w hw h2, hζn w hw h2.le]
      congr 2
      ring
  have hlift_half : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 1 → G (q w) = torusExp (Θ w) := by
    intro w h1 h2
    rw [hcollar w h1]
    rcases h2.lt_or_eq with h2 | h2
    · obtain ⟨h3, h4⟩ := hround w h1 h2
      rw [h3, hexp, h4]
    · have h0 : ζ w = 0 := by simp [ζ, h2]
      show G _ = torusExp (H (ζ w))
      rw [h0, (hH0 0).2 rfl, torusExp_zero, h2, sub_self, zero_div, mul_zero]
      exact (hG1 _ (hcl _ 0 le_rfl)).2 (hmem0 _)
  -- off the lattice inside
  have hΘne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → Θ w ≠ 0 := fun w hw hw1 h0 =>
    hne w hw hw1 ((hH0 _).1 h0)
  have hinner : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → torusExp (Θ w) ≠ 1 → q w = π' (Θ w) := by
    intro w hw hw1 hlat
    by_cases h1 : 1 / 2 ≤ ‖w‖
    · rw [hcollar w h1]
      refine hGi ((hcU _ _).2 ?_) (hπ _ hlat).1 ?_
      · exact mul_neg_of_pos_of_neg hε (div_neg_of_neg_of_pos (by linarith) (norm_pos_iff.2 hw))
      · rw [← hcollar w h1, hlift_half w h1 hw1.le, (hπ _ hlat).2]
    · exact if_neg h1
  set dom : Set ℂ := {0}ᶜ ∩ ({w | 1 / 2 < ‖w‖} ∪ ({w | ‖w‖ < 1} ∩ (torusExp ∘ Θ) ⁻¹' {1}ᶜ))
  have hdom_open : IsOpen dom := by
    have h1 : IsOpen ({0}ᶜ ∩ (torusExp ∘ Θ) ⁻¹' {1}ᶜ) :=
      (continuous_torusExp.comp_continuousOn hΘc).isOpen_inter_preimage isOpen_compl_singleton
        isOpen_compl_singleton
    have h2 : IsOpen ({w : ℂ | ‖w‖ < 1} ∩ ({0}ᶜ ∩ (torusExp ∘ Θ) ⁻¹' {1}ᶜ)) :=
      (isOpen_lt continuous_norm continuous_const).inter h1
    have : dom = ({0}ᶜ ∩ {w | 1 / 2 < ‖w‖}) ∪
        ({w : ℂ | ‖w‖ < 1} ∩ ({0}ᶜ ∩ (torusExp ∘ Θ) ⁻¹' {1}ᶜ)) := by
      ext w
      simp only [dom, mem_inter_iff, mem_union, mem_ofPred_eq]
      tauto
    rw [this]
    exact (isOpen_compl_singleton.inter (isOpen_lt continuous_const continuous_norm)).union h2
  have hlat : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → (1 / 2 ≤ ‖w‖ ∨ torusExp (Θ w) ≠ 1) →
      torusExp (Θ w) ≠ 1 := by
    intro w hw hw1 h1
    refine h1.elim (fun h1 => ?_) id
    rw [← hlift_half w h1 hw1.le, hcollar w h1]
    exact hne1 _ ((hcU _ _).2
      (mul_neg_of_pos_of_neg hε (div_neg_of_neg_of_pos (by linarith) (norm_pos_iff.2 hw))))
  have hball : ∀ w ∈ dom, ‖w‖ < 1 → w ≠ 0 ∧ torusExp (Θ w) ≠ 1 ∧ q w = π' (Θ w) := by
    rintro w ⟨hw, hw'⟩ hw1
    have := hlat w hw hw1 (hw'.imp (fun h : 1 / 2 < ‖w‖ => h.le) fun h => h.2)
    exact ⟨hw, this, hinner w hw hw1 this⟩
  have hout_collar : ∀ w ∈ dom, ¬‖w‖ < 1 → 1 / 2 < ‖w‖ := fun w _ hw => by
    linarith [not_lt.1 hw]
  have hdirdiv : ∀ w : ℂ, w ≠ 0 →
      ContinuousAt (fun w : ℂ => (dir w, ε * ((‖w‖ - 1) / ‖w‖))) w := fun w hw =>
    (hdirc w hw).prodMk (continuousAt_const.mul
      (((continuous_norm.sub continuous_const).continuousAt).div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hw)))
  refine ⟨⟨q, Θ, dom, hdom_open, ?_, fun h => h.1 rfl, ?_, ?_, ?_, ?_, hΘc, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · rintro w hw hw0 (h1 | h1)
    · exact ⟨hw0, Or.inl (show 1 / 2 < ‖w‖ by rw [h1]; norm_num)⟩
    · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h2 | h2
      · exact ⟨hw0, Or.inr ⟨h2, h1⟩⟩
      · exact ⟨hw0, Or.inl (show 1 / 2 < ‖w‖ by rw [h2]; norm_num)⟩
  · intro w hw
    by_cases h1 : ‖w‖ < 1
    · obtain ⟨hw0, hlat', -⟩ := hball w hw h1
      refine ((hπc _ hlat').comp (hΘc.continuousAt (isOpen_compl_singleton.mem_nhds hw0))).congr ?_
      filter_upwards [hdom_open.mem_nhds hw,
        (isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy hy1
      exact (hball y hy hy1).2.2.symm
    · refine (hc.continuous.continuousAt.comp (hdirdiv w hw.1)).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hout_collar w hw h1)]
        with y hy
      exact (hcollar y (le_of_lt hy)).symm
  · intro w hw
    by_cases h1 : ‖w‖ < 1
    · obtain ⟨hw0, -, -⟩ := hball w hw h1
      set N : Set ℂ := (dom ∩ ({w | ‖w‖ < 1} ∩ Θ ⁻¹' ball (Θ w) (1 / 4)))
      have hN : N ∈ 𝓝 w := inter_mem (hdom_open.mem_nhds hw) (inter_mem
        ((isOpen_lt continuous_norm continuous_const).mem_nhds h1)
        ((hΘc.continuousAt (isOpen_compl_singleton.mem_nhds hw0)).preimage_mem_nhds
          (ball_mem_nhds _ (by norm_num))))
      refine ⟨N, hN, fun y hy z hz hyz => ?_⟩
      obtain ⟨hy0, hy', hyq⟩ := hball y hy.1 hy.2.1
      obtain ⟨hz0, hz', hzq⟩ := hball z hz.1 hz.2.1
      have hG : torusExp (Θ y) = torusExp (Θ z) := by
        rw [← (hπ _ hy').2, ← (hπ _ hz').2, ← hyq, ← hzq, hyz]
      obtain ⟨m, n, hmn⟩ := torusExp_eq_iff.1 hG
      have hd : ‖Θ y - Θ z‖ < 1 / 2 := by
        have h2 := dist_triangle_right (Θ y) (Θ z) (Θ w)
        rw [Complex.dist_eq] at h2
        linarith [mem_ball.1 hy.2.2, mem_ball.1 hz.2.2]
      rw [hmn, add_sub_cancel_left] at hd
      have hm := (Complex.abs_re_le_norm _).trans_lt hd
      have hn := (Complex.abs_im_le_norm _).trans_lt hd
      simp at hm hn
      have hm' : |m| < 1 := by exact_mod_cast (show |(m : ℝ)| < 1 by linarith)
      have hn' : |n| < 1 := by exact_mod_cast (show |(n : ℝ)| < 1 by linarith)
      obtain rfl := Int.abs_lt_one_iff.1 hm'
      obtain rfl := Int.abs_lt_one_iff.1 hn'
      have hζ : ζ y = ζ z := hHi (show Θ y = Θ z by simpa using hmn)
      have hn2 := congrArg (‖·‖) hζ
      rw [hζn y hy0 hy.2.1.le, hζn z hz0 hz.2.1.le,
        div_eq_div_iff (norm_ne_zero_iff.2 hy0) (norm_ne_zero_iff.2 hz0)] at hn2
      have hd2 : dir y = dir z := by
        rw [← hζd y hy0 hy.2.1, ← hζd z hz0 hz.2.1, hζ]
      rw [← hnd y hy0, ← hnd z hz0, hd2, show ‖y‖ = ‖z‖ by linarith]
    · refine ⟨{y | 1 / 2 < ‖y‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds
        (hout_collar w hw h1), fun y hy z hz hyz => ?_⟩
      rw [hcollar y (le_of_lt hy), hcollar z (le_of_lt hz)] at hyz
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hc.injective hyz)
      have hy0 := hhalf y (le_of_lt hy)
      have hz0 := hhalf z (le_of_lt hz)
      have h4 := mul_left_cancel₀ hε.ne' h3
      rw [div_eq_div_iff (norm_ne_zero_iff.2 hy0) (norm_ne_zero_iff.2 hz0)] at h4
      rw [← hnd y hy0, ← hnd z hz0, show dir y = dir z from h2, show ‖y‖ = ‖z‖ by linarith]
  · intro w hw
    by_cases h1 : ‖w‖ < 1
    · obtain ⟨-, hlat', hq⟩ := hball w hw h1
      exact iff_of_false (fun h => hfrU _ h (hq ▸ (hπ _ hlat').1)) h1.ne
    · rw [hcollar w (hout_collar w hw h1).le, hfre, mul_eq_zero, div_eq_zero_iff]
      constructor
      · rintro (h | h | h) <;> [exact absurd h hε.ne'; linarith; linarith [hout_collar w hw h1]]
      · exact fun h => Or.inr (Or.inl (by rw [h, sub_self]))
  · intro w hw h1
    obtain ⟨-, hlat', hq⟩ := hball w hw h1
    exact hq ▸ (hπ _ hlat').1
  · intro w hw h1
    rcases h1.lt_or_eq with h2 | h2
    · obtain ⟨-, hlat', hq⟩ := hball w hw h2
      rw [hq, (hπ _ hlat').2]
    · exact hlift_half w (by rw [h2]; norm_num) h1
  · rintro w ⟨hw, hw0⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h1
      exact hΘne w hw0 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) h1) h
    · show H (ζ w) = 0
      rw [hH0]
      simp [ζ, h]
  · intro y hy z hz hyz
    have hy1 := mem_ball_zero_iff.1 hy.1
    have hz1 := mem_ball_zero_iff.1 hz.1
    have hζ : ζ y = ζ z := hHi hyz
    have hn2 := congrArg (‖·‖) hζ
    rw [hζn y hy.2 hy1.le, hζn z hz.2 hz1.le,
      div_eq_div_iff (norm_ne_zero_iff.2 hy.2) (norm_ne_zero_iff.2 hz.2)] at hn2
    rw [← hnd y hy.2, ← hnd z hz.2, show dir y = dir z by
      rw [← hζd y hy.2 hy1, ← hζd z hz.2 hz1, hζ], show ‖y‖ = ‖z‖ by linarith]
  · intro y hy z hz hyz
    have hy1 := mem_sphere_zero_iff_norm.1 hy
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rw [hcollar y (by rw [hy1]; norm_num), hcollar z (by rw [hz1]; norm_num)] at hyz
    rw [← hnd y (hhalf y (by rw [hy1]; norm_num)), ← hnd z (hhalf z (by rw [hz1]; norm_num)),
      show dir y = dir z from congrArg Prod.fst (hc.injective hyz), hy1, hz1]
  · intro s
    have hC : IsCompact (H ⁻¹' closedBall 0 s) := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage hHc) ?_
      have hb : IsCompact (Ψ ⁻¹' closedBall 0 s) :=
        Ψ.isCompact_preimage.2 (isCompact_closedBall 0 s)
      refine (hb.isBounded.union (isBounded_closedBall (x := (0 : ℂ)) (r := 1))).subset
        fun z hz => ?_
      by_cases h1 : ‖z‖ ≤ 1
      · exact Or.inr (mem_closedBall_zero_iff.2 h1)
      · refine Or.inl ?_
        rwa [mem_preimage, show H z = Ψ z from if_neg h1] at hz
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨1 / (|R| + 1), by positivity, fun w hw hs => ?_⟩
    have h2 : ‖ζ w‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR (mem_closedBall_zero_iff.2
      hs : H (ζ w) ∈ closedBall (0 : ℂ) s))).trans (le_abs_self R)
    rw [hζn w hw.2 (mem_closedBall_zero_iff.1 hw.1), div_le_iff₀ (norm_pos_iff.2 hw.2)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  · intro z hz
    obtain ⟨y, rfl⟩ := hHs z
    have hy : y ≠ 0 := fun h => hz ((hH0 y).2 h)
    have hpos := norm_pos_iff.2 hy
    set w : ℂ := ((1 / (‖y‖ * (1 + ‖y‖)) : ℝ) : ℂ) * y
    have hwn : ‖w‖ = 1 / (1 + ‖y‖) := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      field_simp
    have hw1 : ‖w‖ < 1 := by rw [hwn, div_lt_one (by positivity)]; linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; positivity)
    refine ⟨w, ⟨mem_ball_zero_iff.2 hw1, hw0⟩, congrArg H ?_⟩
    show (((1 - ‖w‖) / ‖w‖ ^ 2 : ℝ) : ℂ) * w = y
    rw [hwn]
    simp only [w]
    rw [← mul_assoc, ← Complex.ofReal_mul, show (1 - 1 / (1 + ‖y‖)) / (1 / (1 + ‖y‖)) ^ 2 *
      (1 / (‖y‖ * (1 + ‖y‖))) = 1 by field_simp; ring, Complex.ofReal_one, one_mul]
  · intro x hx
    obtain ⟨u, rfl⟩ := hc0.ge hx
    refine ⟨u, u.2, ?_⟩
    rw [hcollar _ (by rw [Circle.norm_coe]; norm_num)]
    have := hdirm u 1 one_pos
    rw [Complex.ofReal_one, one_mul] at this
    rw [this, Circle.norm_coe, sub_self, zero_div, mul_zero]

/-- **The bigon of a null arc.** -/
theorem exists_bigonChart_of_null_arc (hB : ∀ x : B, ∃ e : OpenPartialHomeomorph B ℂ, x ∈ e.source)
    {U : Set B} (hU : IsOpen U) (hK : IsSimpleClosedCurve (frontier U))
    (hout : frontier U ⊆ closure (closure U)ᶜ) {G : B → Circle × Circle}
    (hGc : ContinuousOn G (closure U)) (hG1 : ∀ x ∈ closure U, G x = 1 ↔ x ∈ frontier U)
    (hGi : InjOn G U) (hGs : G '' closure U = univ)
    {γ : ℝ → B} {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hγi : InjOn γ (Ioo a b)) (hγU : MapsTo γ (Ioo a b) U) (ha : γ a ∈ frontier U)
    (hb : γ b ∈ frontier U) (hne : γ a ≠ γ b) {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a b))
    (hlift : ∀ t ∈ Icc a b,
      G (γ t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)))
    (hnull : θ a = θ b) :
    ∃ (e : OpenPartialHomeomorph B ℂ) (Γ₁ Γ₂ L : Set ℂ) (u v : ℂ),
      Jordan.IsCut (sphere 0 1) Γ₁ Γ₂ L u v ∧ Jordan.cell (Γ₁ ∪ L) ⊆ e.target ∧
      (∀ x ∈ e.source, x ∈ frontier U ↔ e x ∈ sphere (0 : ℂ) 1) ∧
      MapsTo e.symm (Jordan.inside (Γ₁ ∪ L)) U ∧ e.symm '' L = γ '' Icc a b ∧
      e.symm u = γ a ∧ e.symm v = γ b ∧
      ∀ (δ : ℝ → ℂ) (s t : ℝ), s < t → ContinuousOn δ (Icc s t) → InjOn δ (Ioo s t) →
        MapsTo δ (Icc s t) (Jordan.cell (Γ₁ ∪ L)) → δ s ∈ sphere (0 : ℂ) 1 →
        δ t ∈ sphere (0 : ℂ) 1 → (∀ x ∈ Ioo s t, δ x ∉ sphere (0 : ℂ) 1) →
        ∃ x ∈ Ioo s t, (G (e.symm (δ x))).1 ≠ 1 := by
  obtain ⟨m⟩ := exists_model hB hU hK hout hGc hG1 hGi hGs
  -- a lift that starts at the origin
  set φ : ℝ → ℂ := fun t => θ t - θ a
  have hφa : φ a = 0 := sub_self _
  have hφb : φ b = 0 := by simp [φ, hnull]
  have hφc : ContinuousOn φ (Icc a b) := hθ.sub continuousOn_const
  have hga : G (γ a) = 1 := (hG1 _ (frontier_subset_closure ha)).2 ha
  have hφG : ∀ t ∈ Icc a b, G (γ t) = torusExp (φ t) := by
    intro t ht
    have h0 : torusExp (θ a) = torusExp 0 := by
      rw [torusExp_zero, ← hga, hlift a (left_mem_Icc.2 hab.le)]; rfl
    obtain ⟨i, j, hij⟩ := torusExp_eq_iff.1 h0
    rw [hlift t ht, show (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)) =
      torusExp (θ t) from rfl]
    exact torusExp_eq_iff.2 ⟨i, j, by simp [φ, hij]⟩
  have hUne : ∀ x ∈ U, G x ≠ 1 := fun x hx h => (hU.frontier_eq ▸
    (hG1 x (subset_closure hx)).1 h : x ∈ closure U \ U).2 hx
  have hφI : ∀ t ∈ Ioo a b, torusExp (φ t) ≠ 1 := fun t ht =>
    hφG t (Ioo_subset_Icc_self ht) ▸ hUne _ (hγU ht)
  have hφ0 : ∀ t ∈ Ioo a b, φ t ≠ 0 := fun t ht h => hφI t ht (by rw [h, torusExp_zero])
  have hφi : InjOn φ (Ioo a b) := fun x hx y hy h => hγi hx hy (hGi (hγU hx) (hγU hy)
    (by rw [hφG x (Ioo_subset_Icc_self hx), hφG y (Ioo_subset_Icc_self hy), h]))
  -- the arc in the disc
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hφc).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨δ₀, hδ₀, hrad⟩ := m.exists_radius R
  set P : ℂ → B × ℂ := fun w => (m.q w, m.Θ w)
  set K : Set ℂ := {w | δ₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1} ∩ {w | ‖w‖ = 1 ∨ torusExp (m.Θ w) ≠ 1}
  have hKdom : K ⊆ m.dom := fun w hw => m.mem_dom w (mem_closedBall_zero_iff.2 hw.1.2)
    (norm_pos_iff.1 (hδ₀.trans_le hw.1.1)) hw.2
  have hexists : ∀ t ∈ Icc a b, ∃ w ∈ K, P w = (γ t, φ t) := by
    intro t ht
    have hnorm : ‖φ t‖ ≤ R := mem_closedBall_zero_iff.1 (hR (mem_image_of_mem φ ht))
    have hend : γ t ∈ frontier U → φ t = 0 → ∃ w ∈ K, P w = (γ t, φ t) := by
      intro hf h0
      obtain ⟨w, hw, hwt⟩ := m.exists_curvePoint _ hf
      have hw1 := mem_sphere_zero_iff_norm.1 hw
      have hw' : w ∈ closedBall (0 : ℂ) 1 \ {0} :=
        ⟨sphere_subset_closedBall hw, norm_ne_zero_iff.1 (by rw [hw1]; norm_num)⟩
      refine ⟨w, ⟨⟨hrad w hw' ?_, hw1.le⟩, Or.inl hw1⟩, Prod.ext hwt ?_⟩
      · rw [(m.Θ_eq_zero w hw').2 hw1, norm_zero]
        exact (norm_nonneg _).trans hnorm
      · rw [h0]
        exact (m.Θ_eq_zero w hw').2 hw1
    rcases ht.1.eq_or_lt with h | h
    · exact hend (h ▸ ha) (h ▸ hφa)
    rcases ht.2.eq_or_lt with h' | h'
    · exact hend (h'.symm ▸ hb) (h'.symm ▸ hφb)
    obtain ⟨w, ⟨hwb, hw0⟩, hwΘ⟩ := m.exists_point (φ t) (hφ0 t ⟨h, h'⟩)
    have hw1 := mem_ball_zero_iff.1 hwb
    have hlat : torusExp (m.Θ w) ≠ 1 := hwΘ ▸ hφI t ⟨h, h'⟩
    have hwd := m.mem_dom w (ball_subset_closedBall hwb) hw0 (Or.inr hlat)
    refine ⟨w, ⟨⟨hrad w ⟨ball_subset_closedBall hwb, hw0⟩ (hwΘ ▸ hnorm), hw1.le⟩, Or.inr hlat⟩,
      Prod.ext (hGi (m.mem_open w hwd hw1) (hγU ⟨h, h'⟩) ?_) hwΘ⟩
    rw [m.lift w hwd hw1.le, hwΘ, ← hφG t ht]
  have hdisc : ∀ w ∈ K, w ∈ closedBall (0 : ℂ) 1 \ {0} := fun w hw =>
    ⟨mem_closedBall_zero_iff.2 hw.1.2, norm_pos_iff.1 (hδ₀.trans_le hw.1.1)⟩
  have hPinj : InjOn P K := by
    intro y hy z hz hyz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyz
    by_cases hy1 : ‖y‖ = 1
    · have hz1 : ‖z‖ = 1 := (m.Θ_eq_zero z (hdisc z hz)).1
        (h2.symm.trans ((m.Θ_eq_zero y (hdisc y hy)).2 hy1) : m.Θ z = 0)
      exact m.q_injOn (mem_sphere_zero_iff_norm.2 hy1) (mem_sphere_zero_iff_norm.2 hz1) h1
    · have hz1 : ‖z‖ ≠ 1 := fun hz1 => hy1 ((m.Θ_eq_zero y (hdisc y hy)).1
        (h2.trans ((m.Θ_eq_zero z (hdisc z hz)).2 hz1) : m.Θ y = 0))
      exact m.Θ_injOn ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hy.1.2 hy1), (hdisc y hy).2⟩
        ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hz.1.2 hz1), (hdisc z hz).2⟩ h2
  have hΘK : ContinuousOn m.Θ K := m.continuousOn_Θ.mono fun w hw => (hdisc w hw).2
  have hPc : ContinuousOn P K := fun w hw =>
    (m.continuousAt_q w (hKdom hw)).continuousWithinAt.prodMk (hΘK w hw)
  set A : Set ℂ := {w | δ₀ ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  set K' : Set ℂ := A ∩ m.Θ ⁻¹' (φ '' Icc a b)
  have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun w hw => mem_closedBall_zero_iff.2 hw.2
  have hA0 : A ⊆ {0}ᶜ := fun w hw => norm_pos_iff.1 (hδ₀.trans_le hw.1)
  have hK'c : IsCompact K' := hA.of_isClosed_subset
    ((m.continuousOn_Θ.mono hA0).preimage_isClosed_of_isClosed hA.isClosed
      (isCompact_Icc.image_of_continuousOn hφc).isClosed) inter_subset_left
  have hK' : K' ⊆ K := by
    rintro w ⟨hwA, t, ht, hwt⟩
    refine ⟨hwA, ?_⟩
    by_contra h
    rw [mem_ofPred_eq] at h
    push Not at h
    rcases ht.1.eq_or_lt with h1 | h1
    · exact h.1 ((m.Θ_eq_zero w ⟨mem_closedBall_zero_iff.2 hwA.2, hA0 hwA⟩).1
        (hwt ▸ h1 ▸ hφa))
    rcases ht.2.eq_or_lt with h2 | h2
    · exact h.1 ((m.Θ_eq_zero w ⟨mem_closedBall_zero_iff.2 hwA.2, hA0 hwA⟩).1
        (hwt ▸ h2.symm ▸ hφb))
    exact hφI t ⟨h1, h2⟩ (hwt ▸ h.2)
  set w : ℝ → ℂ := fun t => invFunOn P K' (γ t, φ t)
  have hwmem : ∀ t ∈ Icc a b, w t ∈ K' ∧ P (w t) = (γ t, φ t) := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := hexists t ht
    have hex : ∃ y ∈ K', P y = (γ t, φ t) :=
      ⟨y, ⟨hy.1, t, ht, (congrArg Prod.snd hyt).symm⟩, hyt⟩
    exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩
  have hwc : ContinuousOn w (Icc a b) :=
    (Jordan.continuousOn_invFunOn hK'c (hPc.mono hK') (hPinj.mono hK')).comp (hγ.prodMk hφc)
      fun t ht => ⟨w t, hwmem t ht⟩
  have hwq : ∀ t ∈ Icc a b, m.q (w t) = γ t := fun t ht => congrArg Prod.fst (hwmem t ht).2
  have hwΘ : ∀ t ∈ Icc a b, m.Θ (w t) = φ t := fun t ht => congrArg Prod.snd (hwmem t ht).2
  have hwd : ∀ t ∈ Icc a b, w t ∈ m.dom := fun t ht => hKdom (hK' (hwmem t ht).1)
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hwa : ‖w a‖ = 1 := (m.mem_frontier _ (hwd a haI)).1 ((hwq a haI).symm ▸ ha)
  have hwb : ‖w b‖ = 1 := (m.mem_frontier _ (hwd b hbI)).1 ((hwq b hbI).symm ▸ hb)
  have hwI : ∀ t ∈ Ioo a b, ‖w t‖ < 1 := fun t ht =>
    lt_of_le_of_ne (hK' (hwmem t (Ioo_subset_Icc_self ht)).1).1.2 fun h => (hU.frontier_eq ▸
      ((hwq t (Ioo_subset_Icc_self ht)) ▸ (m.mem_frontier _ (hwd t (Ioo_subset_Icc_self ht))).2 h) :
      γ t ∈ closure U \ U).2 (hγU ht)
  have hcases : ∀ t ∈ Icc a b, t = a ∨ t = b ∨ t ∈ Ioo a b := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    exacts [Or.inr (Or.inl h'), Or.inr (Or.inr ⟨h, h'⟩)]
  have hend : ∀ t ∈ Icc a b, ‖w t‖ = 1 → t = a ∨ t = b := fun t ht h => by
    rcases hcases t ht with h1 | h1 | h1
    exacts [Or.inl h1, Or.inr h1, absurd h (hwI t h1).ne]
  have hwi : InjOn w (Icc a b) := by
    intro x hx y hy hxy
    by_cases h1 : ‖w x‖ = 1
    · have h2 : ‖w y‖ = 1 := hxy ▸ h1
      rcases hend x hx h1 with rfl | rfl <;> rcases hend y hy h2 with rfl | rfl
      · rfl
      · exact absurd ((hwq _ hx).symm.trans (hxy ▸ hwq _ hy)) hne
      · exact absurd ((hwq _ hy).symm.trans (hxy.symm ▸ hwq _ hx)) hne
      · rfl
    · have hx' : x ∈ Ioo a b := by
        rcases hcases x hx with h | h | h
        exacts [absurd (h ▸ hwa) h1, absurd (h ▸ hwb) h1, h]
      have hy' : y ∈ Ioo a b := by
        rcases hcases y hy with h | h | h
        exacts [absurd (hxy ▸ h ▸ hwa) h1, absurd (hxy ▸ h ▸ hwb) h1, h]
      exact hφi hx' hy' (by rw [← hwΘ x hx, ← hwΘ y hy, hxy])
  -- the crosscut
  set L : Set ℂ := w '' Icc a b
  have hL : Jordan.IsArc L (w a) (w b) := Jordan.IsArc.of_Icc hab hwc hwi
  have hLS : L ∩ sphere 0 1 = {w a, w b} := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      rcases hend t ht (mem_sphere_zero_iff_norm.1 hz) with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [⟨mem_image_of_mem w haI, mem_sphere_zero_iff_norm.2 hwa⟩,
        ⟨mem_image_of_mem w hbI, mem_sphere_zero_iff_norm.2 hwb⟩]
  have hLB : L ⊆ closedBall 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.2 (hK' (hwmem t ht).1).1.2
  have hL0 : (0 : ℂ) ∉ L := fun ⟨t, ht, h0⟩ => m.zero_notMem (h0 ▸ hwd t ht)
  obtain ⟨Γ₁, Γ₂, hcut, h0cell⟩ : ∃ Γ₁ Γ₂, Jordan.IsCut (sphere 0 1) Γ₁ Γ₂ L (w a) (w b) ∧
      (0 : ℂ) ∉ Jordan.cell (Γ₁ ∪ L) := by
    obtain ⟨J₁, J₂, hcut⟩ := MarkedSurface.exists_isCut_sphere hL hLB hLS
    by_cases h : (0 : ℂ) ∈ Jordan.cell (J₁ ∪ L)
    · refine ⟨J₂, J₁, hcut.symm, fun h' => ?_⟩
      exact hL0 (hcut.cell_inter_cell ▸
        (⟨h, h'⟩ : (0 : ℂ) ∈ Jordan.cell (J₁ ∪ L) ∩ Jordan.cell (J₂ ∪ L)))
    · exact ⟨J₁, J₂, hcut, h⟩
  set C : Set ℂ := Jordan.cell (Γ₁ ∪ L)
  set R₁ : Set ℂ := Jordan.inside (Γ₁ ∪ L)
  have hJC := hcut.isJordanCurve_left
  have hR₁ball : R₁ ⊆ ball 0 1 := by
    rw [← Jordan.inside_sphere one_pos]
    exact hcut.inside_left_subset
  have hCball : C ⊆ closedBall 0 1 \ {0} := fun z hz => ⟨by
    rcases hz with h | h | h
    exacts [ball_subset_closedBall (hR₁ball h), sphere_subset_closedBall (hcut.left_subset h),
      hLB h], fun h0 => h0cell (mem_singleton_iff.1 h0 ▸ hz)⟩
  have hΘC : ContinuousOn m.Θ C := m.continuousOn_Θ.mono fun z hz => (hCball hz).2
  -- the lifted loop
  set J : Set ℂ := φ '' Icc a b
  have hJbd : ∀ z ∈ Γ₁ ∪ L, m.Θ z ∈ J := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · refine ⟨a, haI, ?_⟩
      rw [hφa, (m.Θ_eq_zero z (hCball (Or.inr (Or.inl hz)))).2
        (mem_sphere_zero_iff_norm.1 (hcut.left_subset hz))]
    · exact ⟨t, ht, (hwΘ t ht).symm⟩
  have hJ : Jordan.IsJordanCurve J := by
    set c : ℝ := (a + b) / 2
    have hac : a < c := by simp only [c]; linarith
    have hcb : c < b := by simp only [c]; linarith
    have hinj : ∀ x y, a ≤ x → y ≤ b → (a < x ∨ y < b) → InjOn φ (Icc x y) := by
      intro x y hx hy hxy s hs t ht hst
      have hs' : s ∈ Icc a b := ⟨hx.trans hs.1, hs.2.trans hy⟩
      have ht' : t ∈ Icc a b := ⟨hx.trans ht.1, ht.2.trans hy⟩
      rcases hcases s hs' with rfl | rfl | hs'' <;> rcases hcases t ht' with rfl | rfl | ht''
      · rfl
      · rcases hxy with h | h <;> linarith [hs.1, ht.2]
      · exact absurd (hst.symm.trans hφa) (hφ0 t ht'')
      · rcases hxy with h | h <;> linarith [ht.1, hs.2]
      · rfl
      · exact absurd (hst.symm.trans hφb) (hφ0 t ht'')
      · exact absurd (hst.trans hφa) (hφ0 s hs'')
      · exact absurd (hst.trans hφb) (hφ0 s hs'')
      · exact hφi hs'' ht'' hst
    have h1 : Jordan.IsArc (φ '' Icc a c) 0 (φ c) := by
      simpa [hφa] using Jordan.IsArc.of_Icc hac (hφc.mono (Icc_subset_Icc le_rfl hcb.le))
        (hinj a c le_rfl hcb.le (Or.inr hcb))
    have h2 : Jordan.IsArc (φ '' Icc c b) (φ c) 0 := by
      simpa [hφb] using Jordan.IsArc.of_Icc hcb (hφc.mono (Icc_subset_Icc hac.le le_rfl))
        (hinj c b hac.le le_rfl (Or.inl hac))
    have h := h1.isJordanCurve_union h2 (Subset.antisymm ?_ ?_)
    · rwa [← image_union, Icc_union_Icc_eq_Icc hac.le hcb.le] at h
    · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans hcb.le⟩
      rcases hcases s hs' with rfl | rfl | hs''
      · exact Or.inl hφa
      · linarith [hs.2]
      rcases hcases t ⟨hac.le.trans ht.1, ht.2⟩ with rfl | rfl | ht''
      · linarith [ht.1]
      · exact Or.inl (hts.symm.trans hφb)
      · obtain rfl := hφi ht'' hs'' hts
        exact Or.inr (mem_singleton_iff.2 (by rw [le_antisymm hs.2 ht.1]))
    · rintro _ (rfl | rfl)
      · exact ⟨⟨a, left_mem_Icc.2 hac.le, hφa⟩, b, right_mem_Icc.2 hcb.le, hφb⟩
      · exact ⟨mem_image_of_mem φ (right_mem_Icc.2 hac.le),
          mem_image_of_mem φ (left_mem_Icc.2 hcb.le)⟩
  have htr : ∀ v : ℂ, v ≠ 0 → torusExp v = 1 → Disjoint J ((fun z => z + v) '' J) := by
    intro v hv hv1
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, hts⟩
    obtain ⟨i, j, hij⟩ := torusExp_eq_iff.1 (hv1.trans torusExp_zero.symm)
    have hG : torusExp (φ s) = torusExp (φ t) :=
      torusExp_eq_iff.2 ⟨i, j, by rw [← hts]; simp [hij]⟩
    have h0 : ∀ r ∈ Icc a b, torusExp (φ r) = 1 → φ r = 0 := fun r hr h => by
      rcases hcases r hr with rfl | rfl | hr'
      exacts [hφa, hφb, absurd h (hφI r hr')]
    by_cases h1 : torusExp (φ s) = 1
    · have h2 : φ t + v = φ s := hts
      rw [h0 s hs h1, h0 t ht (hG ▸ h1), zero_add] at h2
      exact hv h2
    · have hI : ∀ r ∈ Icc a b, torusExp (φ r) ≠ 1 → r ∈ Ioo a b := fun r hr h => by
        rcases hcases r hr with rfl | rfl | hr'
        exacts [absurd (by rw [hφa, torusExp_zero]) h, absurd (by rw [hφb, torusExp_zero]) h, hr']
      have hs' := hI s hs h1
      have ht' := hI t ht (hG ▸ h1)
      obtain rfl := hγi hs' ht' (hGi (hγU hs') (hγU ht') (by rw [hφG s hs, hφG t ht, hG]))
      exact hv (by simpa using hts)
  have hR₁Θ : MapsTo m.Θ R₁ (Jordan.inside J) := by
    have hR₁C : R₁ ⊆ C := fun z hz => Or.inl hz
    have hopen : IsOpen (m.Θ '' R₁) := Complex.isOpen_image_of_continuousOn_of_injOn
      hJC.isOpen_inside (hΘC.mono hR₁C)
      (m.Θ_injOn.mono (show R₁ ⊆ ball 0 1 \ {0} from
        fun z hz => ⟨hR₁ball hz, (hCball (hR₁C hz)).2⟩))
    have hCc : IsCompact (m.Θ '' C) := hJC.isCompact_cell.image_of_continuousOn hΘC
    have hcl : closure (m.Θ '' R₁) ⊆ m.Θ '' R₁ ∪ J := by
      refine (closure_minimal (image_mono hR₁C) hCc.isClosed).trans ?_
      rintro _ ⟨z, hz | hz, rfl⟩
      exacts [Or.inl (mem_image_of_mem _ hz), Or.inr (hJbd z hz)]
    have hdisj : Disjoint (m.Θ '' R₁) J := by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨t, ht, htz⟩
      have hz' := hR₁ball hz
      have hz0 := (hCball (hR₁C hz)).2
      rcases hcases t ht with rfl | rfl | ht'
      · exact (mem_ball_zero_iff.1 hz').ne ((m.Θ_eq_zero z (hCball (hR₁C hz))).1
          (htz ▸ hφa))
      · exact (mem_ball_zero_iff.1 hz').ne ((m.Θ_eq_zero z (hCball (hR₁C hz))).1
          (htz ▸ hφb))
      · have hzw : w t = z := m.Θ_injOn
          ⟨mem_ball_zero_iff.2 (hwI t ht'), (hCball (Or.inr (Or.inr (mem_image_of_mem w ht)))).2⟩
          ⟨hz', hz0⟩ ((hwΘ t ht).trans htz)
        exact hz.1 (Or.inr ⟨t, ht, hzw⟩)
    rintro z hz
    by_contra hin
    have hzJ : m.Θ z ∉ J := disjoint_left.1 hdisj (mem_image_of_mem _ hz)
    have hzo : m.Θ z ∈ Jordan.outside J :=
      (Jordan.mem_inside_or_mem_outside hzJ).resolve_left hin
    have hsub : Jordan.outside J ⊆ m.Θ '' R₁ := by
      refine (Jordan.isPreconnected_outside hJ.isCompact).subset_left_of_subset_union hopen
        isClosed_closure.isOpen_compl (disjoint_left.2 fun x h h' => h' (subset_closure h)) ?_
        ⟨_, hzo, mem_image_of_mem _ hz⟩
      intro x hx
      by_cases h : x ∈ closure (m.Θ '' R₁)
      · exact Or.inl ((hcl h).resolve_right fun hxJ =>
          (Jordan.disjoint_outside J).le_bot ⟨hx, hxJ⟩)
      · exact Or.inr h
    exact Jordan.not_isBounded_outside hJ.isCompact
      (hCc.isBounded.subset (hsub.trans (image_mono hR₁C)))
  have hCΘ : MapsTo m.Θ C (Jordan.cell J) := fun z hz => by
    rcases hz with h | h
    exacts [Or.inl (hR₁Θ h), Or.inr (hJbd z h)]
  have hCdom : C ⊆ m.dom := by
    rintro z (hz | hz)
    · refine m.mem_dom z (hCball (Or.inl hz)).1 (hCball (Or.inl hz)).2 (Or.inr fun h1 => ?_)
      by_cases h0 : m.Θ z = 0
      · exact (mem_ball_zero_iff.1 (hR₁ball hz)).ne ((m.Θ_eq_zero z (hCball (Or.inl hz))).1 h0)
      · exact (hJ.disjoint_cell_translate h0 (htr _ h0 h1)).le_bot ⟨Or.inl (hR₁Θ hz),
          ⟨0, Or.inr ⟨a, haI, hφa⟩, zero_add _⟩⟩
    · rcases hz with hz | ⟨t, ht, rfl⟩
      · exact m.mem_dom z (hCball (Or.inr (Or.inl hz))).1 (hCball (Or.inr (Or.inl hz))).2
          (Or.inl (mem_sphere_zero_iff_norm.1 (hcut.left_subset hz)))
      · exact hwd t ht
  -- the surface map is injective near the cell
  have hqi : InjOn m.q C := by
    intro y hy z hz hyz
    have hy' := mem_closedBall_zero_iff.1 (hCball hy).1
    have hz' := mem_closedBall_zero_iff.1 (hCball hz).1
    rcases hy'.lt_or_eq with hy1 | hy1
    · have hz1 : ‖z‖ < 1 := lt_of_le_of_ne hz' fun h => hy1.ne
        ((m.mem_frontier y (hCdom hy)).1 (hyz ▸ (m.mem_frontier z (hCdom hz)).2 h))
      have hG : torusExp (m.Θ y) = torusExp (m.Θ z) := by
        rw [← m.lift y (hCdom hy) hy', ← m.lift z (hCdom hz) hz', hyz]
      have hzero : m.Θ y - m.Θ z = 0 := by
        by_contra h0
        obtain ⟨i, j, hij⟩ := torusExp_eq_iff.1 hG
        have hv1 : torusExp (m.Θ y - m.Θ z) = 1 := by
          rw [← torusExp_zero, torusExp_eq_iff]
          exact ⟨i, j, by rw [hij]; ring⟩
        exact (hJ.disjoint_cell_translate h0 (htr _ h0 hv1)).le_bot
          ⟨hCΘ hy, m.Θ z, hCΘ hz, add_sub_cancel _ _⟩
      exact m.Θ_injOn ⟨mem_ball_zero_iff.2 hy1, (hCball hy).2⟩
        ⟨mem_ball_zero_iff.2 hz1, (hCball hz).2⟩ (sub_eq_zero.1 hzero)
    · have hz1 : ‖z‖ = 1 :=
        (m.mem_frontier z (hCdom hz)).1 (hyz ▸ (m.mem_frontier y (hCdom hy)).2 hy1)
      exact m.q_injOn (mem_sphere_zero_iff_norm.2 hy1) (mem_sphere_zero_iff_norm.2 hz1) hyz
  obtain ⟨W, hW, hWi⟩ := hqi.exists_mem_nhdsSet hJC.isCompact_cell
    (fun z hz => m.continuousAt_q z (hCdom hz)) fun z hz => m.locally_injOn z (hCdom hz)
  obtain ⟨V, hV, hCV, hVW⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem hW (m.isOpen_dom.mem_nhdsSet.2 hCdom))
  -- the chart
  have hne' : Nonempty V := ⟨⟨w a, hCV (Or.inr (Or.inr (mem_image_of_mem w haI)))⟩⟩
  have hc0 : Continuous fun z : V => m.q z :=
    continuousOn_iff_continuous_domRestrict.1 fun z hz =>
      (m.continuousAt_q z (hVW hz).2).continuousWithinAt
  have hopen : IsOpenMap fun z : V => m.q z :=
    Brouwer.isOpenMap_of_continuous_of_injective (ι := id) rfl continuous_id injective_id
      (fun p => ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩) hB hc0
      fun y z h => Subtype.ext (hWi (hVW y.2).1 (hVW z.2).1 h)
  have hemb : IsOpenEmbedding fun z : V => m.q z :=
    .of_continuous_injective_isOpenMap hc0
      (fun y z h => Subtype.ext (hWi (hVW y.2).1 (hVW z.2).1 h)) hopen
  set e : OpenPartialHomeomorph B ℂ := (hemb.toOpenPartialHomeomorph _).symm.trans
    (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)
  have het : ∀ z ∈ V, z ∈ e.target ∧ e.symm z = m.q z := by
    intro z hz
    have hl : (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm z =
        (⟨z, hz⟩ : V) := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
          Subtype.val hV.isOpenEmbedding_subtypeVal (x := ⟨z, hz⟩)
    refine ⟨?_, ?_⟩
    · simp only [e, OpenPartialHomeomorph.trans_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source]
      exact ⟨⟨⟨z, hz⟩, rfl⟩, trivial⟩
    · show m.q ↑((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm z) = m.q z
      rw [hl]
  have hes : ∀ x ∈ e.source, e x ∈ V ∧ m.q (e x) = x := by
    intro x hx
    have hx1 : x ∈ range (fun z : V => m.q z) := by simpa [e] using hx.1
    obtain ⟨z, rfl⟩ := hx1
    have hl : (hemb.toOpenPartialHomeomorph _).symm (m.q z) = z :=
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    have he : e (m.q z) = z := by
      show (((hemb.toOpenPartialHomeomorph _).symm (m.q z) : V) : ℂ) = z
      rw [hl]
    rw [he]
    exact ⟨z.2, rfl⟩
  have heC : ∀ z ∈ C, e.symm z = m.q z := fun z hz => (het z (hCV hz)).2
  refine ⟨e, Γ₁, Γ₂, L, w a, w b, hcut, fun z hz => (het z (hCV hz)).1, fun x hx => ?_,
    fun z hz => ?_, ?_, ?_, ?_, fun δ s t hst hδ hδi hδC hδs hδt hδI => ?_⟩
  · obtain ⟨hxV, hxq⟩ := hes x hx
    rw [mem_sphere_zero_iff_norm, ← m.mem_frontier _ (hVW hxV).2, hxq]
  · rw [heC z (Or.inl hz)]
    exact m.mem_open z (hCdom (Or.inl hz)) (mem_ball_zero_iff.1 (hR₁ball hz))
  · rw [image_image]
    exact image_congr fun t ht => by
      rw [heC _ (Or.inr (Or.inr (mem_image_of_mem w ht))), hwq t ht]
  · rw [heC _ (Or.inr (Or.inr hL.left_mem)), hwq a haI]
  · rw [heC _ (Or.inr (Or.inr hL.right_mem)), hwq b hbI]
  · -- an arc from the curve to the curve leaves the meridian
    by_contra! hall
    have hδcont : ContinuousOn (fun x => m.Θ (δ x)) (Icc s t) := hΘC.comp hδ hδC
    have hre : ∀ x ∈ Ioo s t, ∃ i : ℤ, (m.Θ (δ x)).re = i := by
      intro x hx
      have hxC := hδC (Ioo_subset_Icc_self hx)
      have h := hall x hx
      rw [heC _ hxC, m.lift _ (hCdom hxC) (mem_closedBall_zero_iff.1 (hCball hxC).1)] at h
      obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 h
      exact ⟨i, mul_left_cancel₀ Real.two_pi_pos.ne' (hi.trans (mul_comm _ _))⟩
    have hzero : ∀ x, x = s ∨ x = t → m.Θ (δ x) = 0 := by
      rintro x (rfl | rfl)
      · exact (m.Θ_eq_zero _ (hCball (hδC (left_mem_Icc.2 hst.le)))).2
          (mem_sphere_zero_iff_norm.1 hδs)
      · exact (m.Θ_eq_zero _ (hCball (hδC (right_mem_Icc.2 hst.le)))).2
          (mem_sphere_zero_iff_norm.1 hδt)
    have hre0 : ∀ x ∈ Icc s t, (m.Θ (δ x)).re = 0 := by
      intro x hx
      by_contra h0
      have hrc : ContinuousOn (fun x => (m.Θ (δ x)).re) (uIcc s x) :=
        (Complex.continuous_re.comp_continuousOn hδcont).mono
          (uIcc_of_le hx.1 ▸ Icc_subset_Icc le_rfl hx.2)
      have hs0 : (m.Θ (δ s)).re = 0 := by rw [hzero s (Or.inl rfl)]; rfl
      have hxI : x ∈ Ioo s t := by
        refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩ <;> intro h <;> subst h
        exacts [h0 hs0, h0 (by rw [hzero _ (Or.inr rfl)]; rfl)]
      obtain ⟨i, hi⟩ := hre x hxI
      -- a value of the real part that is not an integer
      set r : ℝ := if (0 : ℤ) < i then 1 / 2 else -1 / 2
      have hr : r ∈ uIcc (m.Θ (δ s)).re (m.Θ (δ x)).re := by
        rw [hs0, hi]
        have hi0 : i ≠ 0 := by rintro rfl; exact h0 (by simpa using hi)
        simp only [r]
        split_ifs with hp
        · have : (1 : ℝ) ≤ i := by exact_mod_cast hp
          exact mem_uIcc_of_le (by norm_num) (by linarith)
        · have : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
          exact mem_uIcc_of_ge (by linarith) (by norm_num)
      obtain ⟨y, hy, hyr⟩ := intermediate_value_uIcc hrc hr
      rw [uIcc_of_le hx.1] at hy
      have hy' : y ∈ Ioo s t := by
        refine ⟨lt_of_le_of_ne hy.1 ?_, hy.2.trans_lt hxI.2⟩
        rintro rfl
        simp only at hyr
        rw [hs0] at hyr
        simp only [r] at hyr
        split_ifs at hyr <;> norm_num at hyr
      obtain ⟨j, hj⟩ := hre y hy'
      simp only at hyr
      rw [hj] at hyr
      simp only [r] at hyr
      split_ifs at hyr
      · have h2 : (2 * j : ℝ) = 1 := by linarith
        have h3 : 2 * j = 1 := by exact_mod_cast h2
        omega
      · have h2 : (2 * j : ℝ) = -1 := by linarith
        have h3 : 2 * j = -1 := by exact_mod_cast h2
        omega
    set g : ℝ → ℝ := fun x => (m.Θ (δ x)).im
    have hgc : ContinuousOn g (Icc s t) := Complex.continuous_im.comp_continuousOn hδcont
    have hgi : InjOn g (Ioo s t) := fun x hx y hy hxy => hδi hx hy (m.Θ_injOn
      ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne
        (mem_closedBall_zero_iff.1 (hCball (hδC (Ioo_subset_Icc_self hx))).1)
        fun h => hδI x hx (mem_sphere_zero_iff_norm.2 h)),
        (hCball (hδC (Ioo_subset_Icc_self hx))).2⟩
      ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne
        (mem_closedBall_zero_iff.1 (hCball (hδC (Ioo_subset_Icc_self hy))).1)
        fun h => hδI y hy (mem_sphere_zero_iff_norm.2 h)),
        (hCball (hδC (Ioo_subset_Icc_self hy))).2⟩
      (Complex.ext ((hre0 x (Ioo_subset_Icc_self hx)).trans
        (hre0 y (Ioo_subset_Icc_self hy)).symm) hxy))
    have hgs : g s = 0 := by simp [g, hzero s (Or.inl rfl)]
    have hgt : g t = 0 := by simp [g, hzero t (Or.inr rfl)]
    set k : ℝ := (s + t) / 2
    have hk : k ∈ Ioo s t := ⟨by simp only [k]; linarith, by simp only [k]; linarith⟩
    have hgk : g k ≠ 0 := by
      intro h
      have hΘk : m.Θ (δ k) = 0 := Complex.ext (hre0 k (Ioo_subset_Icc_self hk)) h
      exact hδI k hk (mem_sphere_zero_iff_norm.2
        ((m.Θ_eq_zero _ (hCball (hδC (Ioo_subset_Icc_self hk)))).1 hΘk))
    have hm' : g k / 2 ∈ uIcc 0 (g k) ∧ g k / 2 ≠ 0 ∧ g k / 2 ≠ g k := by
      refine ⟨?_, div_ne_zero hgk two_ne_zero, fun h => hgk (by linarith)⟩
      rcases le_total 0 (g k) with h | h
      · exact mem_uIcc_of_le (by linarith) (by linarith)
      · exact mem_uIcc_of_ge (by linarith) (by linarith)
    obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (f := g) (a := s) (b := k)
      (hgc.mono (uIcc_of_le hk.1.le ▸ Icc_subset_Icc le_rfl hk.2.le)) (by rw [hgs]; exact hm'.1)
    obtain ⟨z, hz, hzv⟩ := intermediate_value_uIcc (f := g) (a := k) (b := t)
      (hgc.mono (uIcc_of_le hk.2.le ▸ Icc_subset_Icc hk.1.le le_rfl))
      (by rw [hgt, uIcc_comm]; exact hm'.1)
    rw [uIcc_of_le hk.1.le] at hy
    rw [uIcc_of_le hk.2.le] at hz
    have hy' : y ∈ Ioo s t := ⟨lt_of_le_of_ne hy.1 fun h => hm'.2.1 (by rw [← hyv, ← h, hgs]),
      hy.2.trans_lt hk.2⟩
    have hz' : z ∈ Ioo s t := ⟨hk.1.trans_le hz.1,
      lt_of_le_of_ne hz.2 fun h => hm'.2.1 (by rw [← hzv, h, hgt])⟩
    obtain rfl := hgi hy' hz' (hyv.trans hzv.symm)
    exact hm'.2.2 (by rw [← hyv, le_antisymm hy.2 hz.1])

end Surface
