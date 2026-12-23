import Canon.Lemmas.Port.Topology.Plane.LogBranch
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Order.Filter.Ultrafilter.Basic
/-!
# The Riemann mapping theorem for bounded domains with logarithms

A bounded connected open set on which every holomorphic function without zeros has a continuous
logarithm is the image of the unit disc under an injective holomorphic map with holomorphic inverse.
The map is the inverse of an injective map into the disc that has the largest derivative at a base
point.
-/

noncomputable section

open Complex Set Filter Metric Bornology
open scoped Topology Real ComplexConjugate

namespace Port

variable {Ω : Set ℂ} {f g h : ℂ → ℂ} {a w z : ℂ}

/-- A continuous logarithm of a differentiable function is differentiable. -/
lemma differentiableAt_of_exp_eq {θ : ℂ → ℂ} (hθ : ContinuousAt θ z)
    (he : ∀ᶠ x in 𝓝 z, exp (θ x) = f x) (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ θ z := by
  have hz : f z ≠ 0 := he.self_of_nhds ▸ exp_ne_zero _
  have him : ∀ᶠ x in 𝓝 z, (θ x - θ z).im ∈ Ioo (-π) π :=
    ((Complex.continuous_im.continuousAt.comp (hθ.sub continuousAt_const)).eventually_mem
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos])))
  have : DifferentiableAt ℂ (fun x ↦ log (f x / f z) + θ z) z :=
    ((hf.div_const _).clog (by simp [div_self hz])).add_const _
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [he, him] with x hx hx'
  rw [← hx, ← he.self_of_nhds, ← exp_sub, log_exp hx'.1 hx'.2.le, sub_add_cancel]

/-- The automorphism of the unit disc that sends `w` to zero. -/
def discShift (w z : ℂ) : ℂ := (z - w) / (1 - conj w * z)

/-- The denominator of a disc shift does not vanish on the disc. -/
lemma one_sub_conj_mul_ne_zero (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : 1 - conj w * z ≠ 0 := fun h ↦ by
  have := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp only [norm_one, norm_mul, norm_conj] at this
  nlinarith [norm_nonneg w, norm_nonneg z]

/-- A disc shift keeps the open disc. -/
lemma norm_discShift_lt_one (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : ‖discShift w z‖ < 1 := by
  have h0 := one_sub_conj_mul_ne_zero hw hz
  rw [discShift, norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hw2 : normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hz2 : normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  have key : normSq (1 - conj w * z) - normSq (z - w) = (1 - normSq w) * (1 - normSq z) := by
    simp [normSq_apply]; ring
  nlinarith [mul_pos (sub_pos.2 hw2) (sub_pos.2 hz2)]

/-- A disc shift is injective on the open disc. -/
lemma injOn_discShift (hw : ‖w‖ < 1) : InjOn (discShift w) (ball 0 1) := fun x hx y hy h ↦ by
  have hx' := one_sub_conj_mul_ne_zero hw (mem_ball_zero_iff.1 hx)
  have hy' := one_sub_conj_mul_ne_zero hw (mem_ball_zero_iff.1 hy)
  simp only [discShift, div_eq_div_iff hx' hy'] at h
  have hne := one_sub_conj_mul_ne_zero hw hw
  exact mul_right_cancel₀ hne (by linear_combination h)

/-- The derivative of a disc shift. -/
lemma hasDerivAt_discShift (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (discShift w) ((1 - conj w * w) / (1 - conj w * z) ^ 2) z := by
  have := ((hasDerivAt_id z).sub_const w).div (((hasDerivAt_id z).const_mul (conj w)).const_sub 1)
    (one_sub_conj_mul_ne_zero hw hz)
  refine this.congr_deriv ?_
  simp only [id, mul_one, one_mul]
  ring

/-- **Hurwitz**: a non-constant locally uniform limit of injective holomorphic maps is
injective. -/
lemma injOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hinj : ∀ n, InjOn (F n) Ω) (hh : TendstoLocallyUniformlyOn F h l Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hd : deriv h z₀ ≠ 0) : InjOn h Ω := by
  intro a ha b hb hab
  by_contra hne
  have han : AnalyticOnNhd ℂ h Ω := (hh.differentiableOn (.of_forall hF) hΩ).analyticOnNhd hΩ
  have hiso : ∀ᶠ x in 𝓝[≠] b, h x ≠ h a := by
    rcases (han b hb).eventually_eq_or_eventually_ne (g := fun _ ↦ h a) analyticAt_const with
      h' | h'
    · have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hb h'
      refine absurd ?_ hd
      rw [(this.eventuallyEq_of_mem (hΩ.mem_nhds hz₀)).deriv_eq, deriv_const]
    · exact h'
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (hΩ.mem_nhds hb) (inter_mem (eventually_nhdsWithin_iff.1 hiso)
      (isOpen_compl_singleton.mem_nhds (Ne.symm hne : b ∈ ({a}ᶜ : Set ℂ)))))
  have hsph : ∀ x ∈ sphere b r, 0 < ‖h x - h a‖ := fun x hx ↦
    norm_pos_iff.2 (sub_ne_zero.2 ((hrsub (sphere_subset_closedBall hx)).2.1
      (Metric.ne_of_mem_sphere hx hr.ne')))
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere b r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le)
    ((han.continuousOn.mono fun x hx ↦ (hrsub (sphere_subset_closedBall hx)).1).sub
      continuousOn_const).norm
  set m := ‖h x₀ - h a‖
  have hm : 0 < m := hsph x₀ hx₀
  have hball : closedBall b r ⊆ Ω := fun x hx ↦ (hrsub hx).1
  have hu := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hh _ hball (isCompact_closedBall b r))
    (m / 4) (by linarith)
  obtain ⟨n, hn, hna⟩ := (hu.and
    ((hh.tendsto_at ha).eventually (ball_mem_nhds _ (by linarith : (0 : ℝ) < m / 4)))).exists
  rw [dist_eq_norm] at hna
  have hne' : ∀ x ∈ closedBall b r, F n x - F n a ≠ 0 := fun x hx ↦
    sub_ne_zero.2 fun h' ↦ (hrsub hx).2.2 (hinj n (hball hx) ha h')
  have hbound : ∀ x ∈ frontier (ball b r), ‖(F n x - F n a)⁻¹‖ ≤ 2 / m := fun x hx ↦ by
    rw [frontier_ball b hr.ne'] at hx
    have h1 := hn x (sphere_subset_closedBall hx)
    rw [dist_eq_norm] at h1
    have h2 : m ≤ ‖h x - h a‖ := hmin hx
    have h3 : ‖h x - h a‖ ≤ ‖h x - F n x‖ + ‖F n x - F n a‖ + ‖F n a - h a‖ :=
      (le_of_eq (by rw [show h x - h a = (h x - F n x) + (F n x - F n a) + (F n a - h a) by
        ring])).trans norm_add₃_le
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (hne' x (sphere_subset_closedBall hx))),
      div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hb' := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (DiffContOnCl.mk_ball ((((hF n).mono hball).mono ball_subset_closedBall).sub_const _ |>.inv
      fun x hx ↦ hne' x (ball_subset_closedBall hx))
      ((((hF n).mono hball).continuousOn.sub continuousOn_const).inv₀ hne'))
    hbound (subset_closure (mem_ball_self hr))
  have hnb := hn b (mem_closedBall_self hr.le)
  rw [dist_eq_norm] at hnb
  have h4 : ‖F n b - F n a‖ < m / 2 := by
    have : F n b - F n a = -(h b - F n b) - (F n a - h a) := by rw [hab]; ring
    rw [this]
    exact (norm_sub_le _ _).trans_lt (by rw [norm_neg]; linarith)
  have hpos : 0 < ‖F n b - F n a‖ := norm_pos_iff.2 (hne' b (mem_closedBall_self hr.le))
  rw [Pi.inv_apply, norm_inv, inv_le_iff_one_le_mul₀ hpos, div_mul_eq_mul_div,
    le_div_iff₀ hm] at hb'
  linarith

/-- A pointwise limit of holomorphic maps into the disc is a locally uniform one. -/
lemma tendstoLocallyUniformlyOn_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} (hΩ : IsOpen Ω) (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hmaps : ∀ n, MapsTo (F n) Ω (ball 0 1))
    (hh : ∀ x ∈ Ω, Tendsto (fun n ↦ F n x) l (𝓝 (h x))) :
    TendstoLocallyUniformlyOn F h l Ω := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  set ρ := r / 2 with hρ
  have hρpos : 0 < ρ := half_pos hr
  have hsub : ∀ y ∈ ball x ρ, closedBall y ρ ⊆ closedBall x r := fun y hy ↦
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])
  have hder : ∀ n, ∀ y ∈ ball x ρ, ‖deriv (F n) y‖ ≤ 1 / ρ := fun n y hy ↦
    norm_deriv_le_of_forall_mem_sphere_norm_le hρpos
      (((hF n).mono ((hsub y hy).trans hrΩ)).diffContOnCl_ball Subset.rfl)
      fun u hu ↦ (mem_ball_zero_iff.1 (hmaps n (hrΩ (hsub y hy (sphere_subset_closedBall hu))))).le
  have hlip : ∀ n, ∀ y ∈ ball x ρ, dist (F n y) (F n x) ≤ 1 / ρ * dist y x := fun n y hy ↦ by
    simp only [dist_eq_norm]
    exact (convex_ball x ρ).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hF n).differentiableAt (hΩ.mem_nhds (hrΩ (hsub u hu
        (mem_closedBall_self hρpos.le))))) (hder n) (mem_ball_self hρpos) hy
  set η := min ρ (ρ * ε / 4) with hη
  have hηpos : 0 < η := lt_min hρpos (by positivity)
  have hclose : ∀ n, ∀ y ∈ ball x η, dist (F n y) (F n x) ≤ ε / 4 := fun n y hy ↦ by
    refine (hlip n y (ball_subset_ball (min_le_left _ _) hy)).trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ hρpos]
    linarith [(mem_ball.1 hy).le.trans (min_le_right ρ (ρ * ε / 4))]
  have hη' : ball x η ⊆ Ω := fun y hy ↦ hrΩ (ball_subset_closedBall
    (ball_subset_ball (by linarith [min_le_left ρ (ρ * ε / 4)]) hy))
  refine ⟨ball x η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hηpos), ?_⟩
  filter_upwards [(hh x hx).eventually (ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 4))] with n hn
    y hy
  have hlim : dist (h y) (h x) ≤ ε / 4 :=
    le_of_tendsto' ((hh y (hη' hy)).dist (hh x hx)) fun k ↦ hclose k y hy
  calc dist (h y) (F n y) ≤ dist (h y) (h x) + dist (h x) (F n x) + dist (F n x) (F n y) :=
        dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (h x), dist_comm (F n x) (F n y)]
      linarith [hclose n y hy, mem_ball.1 hn]

/-- The maps of `Ω` injectively into the disc that send `z₀` to the centre. -/
def discMaps (Ω : Set ℂ) (z₀ : ℂ) : Set (ℂ → ℂ) :=
  {g | DifferentiableOn ℂ g Ω ∧ InjOn g Ω ∧ MapsTo g Ω (ball 0 1) ∧ g z₀ = 0}

/-- Some normalised map to the disc has non-zero derivative at the base point. -/
lemma exists_mem_discMaps_deriv_ne_zero (hb : IsBounded Ω) {z₀ : ℂ} :
    ∃ g ∈ discMaps Ω z₀, deriv g z₀ ≠ 0 := by
  obtain ⟨R, hR, hRΩ⟩ := hb.subset_closedBall_lt 0 z₀
  have h2 : (((2 * R : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  refine ⟨fun x ↦ (x - z₀) / ((2 * R : ℝ) : ℂ), ⟨by fun_prop, ?_, ?_, by simp⟩, ?_⟩
  · intro x _ y _ hxy
    exact sub_left_inj.1 ((div_left_inj' h2).1 hxy)
  · intro x hx
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (by linarith),
      div_lt_one (by linarith), ← dist_eq_norm]
    linarith [mem_closedBall.1 (hRΩ hx)]
  · simp [hR.ne']

/-- An extremal map exists. -/
lemma exists_maximal_discMap (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hb : IsBounded Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ g ∈ discMaps Ω z₀, deriv g z₀ ≠ 0 ∧
      ∀ k ∈ discMaps Ω z₀, ‖deriv k z₀‖ ≤ ‖deriv g z₀‖ := by
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  have hbdd : BddAbove ((fun g : ℂ → ℂ ↦ ‖deriv g z₀‖) '' discMaps Ω z₀) :=
    ⟨1 / ρ, by
      rintro _ ⟨g, ⟨hd, -, hm, h0⟩, rfl⟩
      exact norm_deriv_le_div_of_mapsTo_ball (hd.mono hρΩ)
        (fun x hx ↦ h0.symm ▸ ball_subset_closedBall (hm (hρΩ hx))) hρ⟩
  obtain ⟨g₀, hg₀, hd₀⟩ := exists_mem_discMaps_deriv_ne_zero (z₀ := z₀) hb
  set M := sSup ((fun g : ℂ → ℂ ↦ ‖deriv g z₀‖) '' discMaps Ω z₀)
  have hM : 0 < M := (norm_pos_iff.2 hd₀).trans_le (le_csSup hbdd ⟨g₀, hg₀, rfl⟩)
  obtain ⟨u, -, hu, hus⟩ := exists_seq_tendsto_sSup
    (Set.Nonempty.image (fun g : ℂ → ℂ ↦ ‖deriv g z₀‖) ⟨g₀, hg₀⟩) hbdd
  choose G hG hGu using hus
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have hlim : ∀ x ∈ Ω, ∃ c, Tendsto (fun n ↦ G n x) 𝒰 (𝓝 c) := fun x hx ↦
    let ⟨c, _, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
      (𝒰.map fun n ↦ G n x) (le_principal_iff.2 (mem_map.2
        (univ_mem' fun n ↦ ball_subset_closedBall ((hG n).2.2.1 hx))))
    ⟨c, hc⟩
  choose! h hh using hlim
  have hloc := tendstoLocallyUniformlyOn_of_pointwise hΩ (fun n ↦ (hG n).1)
    (fun n ↦ (hG n).2.2.1) hh
  have hhd : DifferentiableOn ℂ h Ω := hloc.differentiableOn (.of_forall fun n ↦ (hG n).1) hΩ
  have hder : ‖deriv h z₀‖ = M := tendsto_nhds_unique
    ((hloc.deriv (.of_forall fun n ↦ (hG n).1) hΩ).tendsto_at hz₀).norm
    ((hu.mono_left (Ultrafilter.of_le _)).congr fun n ↦ (hGu n).symm)
  have hne : deriv h z₀ ≠ 0 := norm_pos_iff.1 (hder ▸ hM)
  have hinj := injOn_of_tendstoLocallyUniformlyOn hΩ hc (fun n ↦ (hG n).1)
    (fun n ↦ (hG n).2.1) hloc hz₀ hne
  have hclosed : MapsTo h Ω (closedBall 0 1) := fun x hx ↦
    isClosed_closedBall.mem_of_tendsto (hh x hx)
      (.of_forall fun n ↦ ball_subset_closedBall ((hG n).2.2.1 hx))
  refine ⟨h, ⟨hhd, hinj, fun x hx ↦ ?_, ?_⟩, hne, fun k hk ↦ hder ▸ le_csSup hbdd ⟨k, hk, rfl⟩⟩
  · rcases (hhd.analyticOnNhd hΩ).is_constant_or_isOpen hc with ⟨c, hconst⟩ | hopen
    · refine absurd ?_ hne
      have : h =ᶠ[𝓝 z₀] fun _ ↦ c := eventually_of_mem (hΩ.mem_nhds hz₀) hconst
      rw [this.deriv_eq, deriv_const]
    · have := interior_maximal hclosed.image_subset (hopen Ω Subset.rfl hΩ)
        (mem_image_of_mem h hx)
      rwa [interior_closedBall _ one_ne_zero] at this
  · exact tendsto_nhds_unique (hh z₀ hz₀) (by simp [fun n ↦ (hG n).2.2.2])

/-- Composing an omitted-value square root trick with an injective map into the disc increases its
derivative at the base point. -/
lemma exists_discMap_deriv_gt (hΩ : IsOpen Ω)
    (hlog : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0) → HasLogOn f Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) {g : ℂ → ℂ} (hg : g ∈ discMaps Ω z₀) (hd : deriv g z₀ ≠ 0) {w : ℂ}
    (hw : ‖w‖ < 1) (hwg : w ∉ g '' Ω) :
    ∃ k ∈ discMaps Ω z₀, ‖deriv g z₀‖ < ‖deriv k z₀‖ := by
  obtain ⟨hgd, hgi, hgm, hg0⟩ := hg
  have hnorm : ∀ x ∈ Ω, ‖g x‖ < 1 := fun x hx ↦ mem_ball_zero_iff.1 (hgm hx)
  have hw0 : w ≠ 0 := fun h ↦ hwg ⟨z₀, hz₀, hg0.trans h.symm⟩
  set p : ℂ → ℂ := fun x ↦ discShift w (g x) with hp
  have hpd : DifferentiableOn ℂ p Ω := fun x hx ↦
    ((hasDerivAt_discShift hw (hnorm x hx)).differentiableAt.comp x
      (hgd.differentiableAt (hΩ.mem_nhds hx))).differentiableWithinAt
  have hp0 : ∀ x ∈ Ω, p x ≠ 0 := fun x hx ↦
    div_ne_zero (sub_ne_zero.2 fun h ↦ hwg ⟨x, hx, h⟩) (one_sub_conj_mul_ne_zero hw (hnorm x hx))
  obtain ⟨θ, hθ, eθ⟩ := hlog p hpd hp0
  have hθd : ∀ x ∈ Ω, DifferentiableAt ℂ θ x := fun x hx ↦
    differentiableAt_of_exp_eq (hθ.continuousAt (hΩ.mem_nhds hx))
      (eventually_of_mem (hΩ.mem_nhds hx) eθ) (hpd.differentiableAt (hΩ.mem_nhds hx))
  set s : ℂ → ℂ := fun x ↦ exp (θ x / 2) with hs
  have hs2 : ∀ x ∈ Ω, s x * s x = p x := fun x hx ↦ by
    rw [hs, ← exp_add, add_halves, eθ x hx]
  have hs1 : ∀ x ∈ Ω, ‖s x‖ < 1 := fun x hx ↦ by
    have : ‖s x‖ * ‖s x‖ < 1 := by
      rw [← norm_mul, hs2 x hx]; exact norm_discShift_lt_one hw (hnorm x hx)
    nlinarith [norm_nonneg (s x)]
  have hsd : ∀ x ∈ Ω, DifferentiableAt ℂ s x := fun x hx ↦ by
    simp only [hs]; exact ((hθd x hx).div_const 2).cexp
  set b := s z₀ with hb
  have hb1 : ‖b‖ < 1 := hs1 z₀ hz₀
  refine ⟨fun x ↦ discShift b (s x), ⟨fun x hx ↦
    ((hasDerivAt_discShift hb1 (hs1 x hx)).differentiableAt.comp x
      (hsd x hx)).differentiableWithinAt, fun x hx y hy hxy ↦ ?_,
    fun x hx ↦ mem_ball_zero_iff.2 (norm_discShift_lt_one hb1 (hs1 x hx)),
    by simp [discShift, hb]⟩, ?_⟩
  · have h1 := injOn_discShift hb1 (mem_ball_zero_iff.2 (hs1 x hx))
      (mem_ball_zero_iff.2 (hs1 y hy)) hxy
    have h2 : p x = p y := by rw [← hs2 x hx, ← hs2 y hy, h1]
    exact hgi hx hy (injOn_discShift hw (hgm hx) (hgm hy) h2)
  have hbp : b * b = -w := by rw [hb, hs2 z₀ hz₀]; simp [hp, hg0, discShift]
  have hbn : ‖b‖ * ‖b‖ = ‖w‖ := by rw [← norm_mul, hbp, norm_neg]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 (exp_ne_zero _)
  have hnear : (fun x ↦ s x * s x) =ᶠ[𝓝 z₀] p := eventually_of_mem (hΩ.mem_nhds hz₀) hs2
  have hder : deriv s z₀ * b + b * deriv s z₀ = (1 - conj w * w) * deriv g z₀ := by
    refine (((hsd z₀ hz₀).hasDerivAt.mul (hsd z₀ hz₀).hasDerivAt).congr_of_eventuallyEq
      hnear.symm).unique ?_
    refine ((hasDerivAt_discShift hw (hnorm z₀ hz₀)).comp z₀
      (hgd.differentiableAt (hΩ.mem_nhds hz₀)).hasDerivAt).congr_deriv ?_
    simp [hg0]
  have hreal : ∀ v : ℂ, ‖v‖ < 1 → ‖1 - conj v * v‖ = 1 - ‖v‖ * ‖v‖ := fun v hv ↦ by
    rw [mul_comm, mul_conj, Complex.normSq_eq_norm_sq, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg v])]
    ring
  have hk := ((hasDerivAt_discShift hb1 (hs1 z₀ hz₀)).comp z₀ (hsd z₀ hz₀).hasDerivAt).deriv
  have hnum := congrArg (‖·‖) hder
  rw [show deriv s z₀ * b + b * deriv s z₀ = 2 * b * deriv s z₀ by ring, norm_mul, norm_mul,
    Complex.norm_two, norm_mul, hreal w hw] at hnum
  rw [show (fun x ↦ discShift b (s x)) = discShift b ∘ s from rfl, hk, ← hb, norm_mul, norm_div,
    norm_pow, hreal b hb1, hbn]
  have hw1 : (0 : ℝ) < 1 - ‖w‖ := by linarith
  rw [div_mul_eq_mul_div, sq, lt_div_iff₀ (mul_pos hw1 hw1)]
  refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 2 * ‖b‖)
  have hD : 0 < ‖deriv g z₀‖ := norm_pos_iff.2 hd
  calc 2 * ‖b‖ * (‖deriv g z₀‖ * ((1 - ‖w‖) * (1 - ‖w‖)))
      < (1 + ‖w‖) * (‖deriv g z₀‖ * ((1 - ‖w‖) * (1 - ‖w‖))) := by
        gcongr
        nlinarith [mul_pos (sub_pos.2 hb1) (sub_pos.2 hb1)]
    _ = 2 * ‖b‖ * ((1 - ‖w‖) * ‖deriv s z₀‖) := by linear_combination (1 - ‖w‖) * hnum.symm

/-- **Riemann mapping theorem** for bounded domains with logarithms: a biholomorphism from the
unit disc. -/
theorem exists_invOn_ball_of_hasLogOn (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hb : IsBounded Ω)
    (hlog : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0) → HasLogOn f Ω) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) Ω ∧
      DifferentiableOn ℂ g Ω ∧ MapsTo g Ω (ball 0 1) ∧ InvOn g f (ball 0 1) Ω := by
  obtain ⟨z₀, hz₀⟩ := hc.nonempty
  obtain ⟨g, hg, hgne, hmax⟩ := exists_maximal_discMap hΩ hc.isPreconnected hb hz₀
  have hsurj : g '' Ω = ball 0 1 := by
    refine hg.2.2.1.image_subset.antisymm fun w hw ↦ by_contra fun h ↦ ?_
    obtain ⟨k, hk, hlt⟩ :=
      exists_discMap_deriv_gt hΩ hlog hz₀ hg hgne (mem_ball_zero_iff.1 hw) h
    exact (hmax k hk).not_gt hlt
  set f := Function.invFunOn g Ω with hf
  have hfm : MapsTo f (ball 0 1) Ω := fun w hw ↦ Function.invFunOn_mem (hsurj.ge hw)
  have hgf : ∀ w ∈ ball (0 : ℂ) 1, g (f w) = w := fun w hw ↦ Function.invFunOn_eq (hsurj.ge hw)
  have hfg : ∀ x ∈ Ω, f (g x) = x := fun x hx ↦ hg.2.1.leftInvOn_invFunOn hx
  refine ⟨f, g, ?_, hfm, hg.1, hg.2.2.1, fun w hw ↦ hgf w hw, fun x hx ↦ hfg x hx⟩
  have han := hg.1.analyticOnNhd hΩ
  have hopen : ∀ s ⊆ Ω, IsOpen s → IsOpen (g '' s) :=
    (han.is_constant_or_isOpen hc.isPreconnected).resolve_left fun ⟨c, hconst⟩ ↦ hgne (by
      rw [(show g =ᶠ[𝓝 z₀] fun _ ↦ c from eventually_of_mem (hΩ.mem_nhds hz₀) hconst).deriv_eq,
        deriv_const])
  have hfc : ∀ w ∈ ball (0 : ℂ) 1, ContinuousAt f w := fun w hw ↦ by
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro U hU hfU
    refine mem_of_superset ((hopen _ inter_subset_right (hU.inter hΩ)).mem_nhds
      ⟨f w, ⟨hfU, hfm hw⟩, hgf w hw⟩) ?_
    rintro _ ⟨x, ⟨hxU, hxΩ⟩, rfl⟩
    exact mem_preimage.2 ((hfg x hxΩ).symm ▸ hxU)
  have hregular : ∀ w ∈ ball (0 : ℂ) 1, deriv g (f w) ≠ 0 → DifferentiableAt ℂ f w :=
    fun w hw h ↦ (HasDerivAt.of_local_left_inverse (hfc w hw)
      (hg.1.differentiableAt (hΩ.mem_nhds (hfm hw))).hasDerivAt h
      (eventually_of_mem (isOpen_ball.mem_nhds hw) hgf)).differentiableAt
  -- the zeros of the derivative are isolated, so the singularities are removable
  intro w hw
  refine (DifferentiableAt.differentiableWithinAt ?_)
  by_cases hd : deriv g (f w) = 0
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hfc w hw)).differentiableAt
    have hiso : ∀ᶠ x in 𝓝[≠] f w, deriv g x ≠ 0 := by
      rcases ((han.deriv) _ (hfm hw)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact absurd ((han.deriv).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          hc.isPreconnected (hfm hw) h hz₀) hgne
      · exact h
    have hsep : ∀ᶠ x in 𝓝[≠] w, f x ∈ ({f w}ᶜ : Set ℂ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)]
        with x hne hx h
      exact hne (mem_singleton_iff.2
        (by rw [← hgf x hx, ← hgf w hw, mem_singleton_iff.1 h]))
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨(hfc w hw).tendsto.mono_left nhdsWithin_le_nhds,
      hsep⟩).eventually hiso, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)] with x hx hxb
    exact hregular x hxb hx
  · exact hregular w hw hd

end Port

end
