/-
Straightening rays about a closed curve in an open solid torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Angle
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Straightening
import Canon.Lemmas.Knot.SolidTorusSpread
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Straightening rays about a closed curve

An open solid torus `j` in a normed space has a continuously differentiable disc coordinate `ψ`,
and rays leave its core `c` with the velocities `F`.  If the velocities seen through the
differential of `ψ` go round the origin monotonically, a homeomorphism of small support takes the
short rays onto the radii of the solid torus with some number of twists, keeping their length.

## Main definitions

* `LowDimensionalTopology.Tower.tubeRayPoint`.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_tubeRayPoint`.
-/

open Set Filter Topology intervalIntegral
open scoped Real RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point at the given time on the ray from the curve `c` with velocity `F`. -/
def tubeRayPoint (c : Circle → E) (F : Circle × Circle → E) (p : (Circle × Circle) × ℝ) : E :=
  c p.1.1 + p.2 • F p.1

/-- The nearest time in a stretch. -/
def clampTime (r s : ℝ) : ℝ :=
  max 0 (min r s)

/-- In the stretch the nearest time is the time. -/
theorem clampTime_of_mem {r s : ℝ} (h : s ∈ Icc 0 r) : clampTime r s = s := by
  rw [clampTime, min_eq_right h.2, max_eq_right h.1]

/-- The nearest time is in the stretch. -/
theorem clampTime_mem {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : clampTime r s ∈ Icc 0 r :=
  ⟨le_max_left _ _, max_le hr (min_le_left _ _)⟩

/-- An open set round the floor of the rays holds a whole stretch. -/
theorem exists_stretch_subset {O : Set ((Circle × Circle) × ℝ)} (hO : IsOpen O)
    (h : ∀ x, (x, 0) ∈ O) : ∃ r > 0, ∀ x, ∀ s ∈ Icc 0 r, (x, s) ∈ O := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle × Circle)) (isCompact_singleton (x := (0 : ℝ))) hO
    (fun p hp => by obtain ⟨x, s⟩ := p; obtain rfl : s = 0 := hp.2; exact h x)
  obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  refine ⟨e / 2, half_pos he, fun x s hs => huv ⟨hu (mem_univ x), hev ?_⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
  linarith [hs.2]

/-- Radii of a round solid torus are rescaled by a homeomorphism of bounded support. -/
theorem exists_homeomorph_rescale {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ (Ψ : Circle × ℂ ≃ₜ Circle × ℂ) (R : ℝ), (∀ y, R ≤ ‖y.2‖ → Ψ y = y) ∧
      ∀ (x : Circle × Circle) (δ : ℝ), δ ∈ Icc 0 a →
        Ψ (polarPoint (x, δ)) = polarPoint (x, δ * κ) := by
  set d := a + a * κ with hd
  have hd0 : 0 < d := by positivity
  let ℓ : ℝ → ℝ := fun δ => if δ ≤ a then δ * κ else a * κ + (δ - a) * ((d - a * κ) / (d - a))
  have hda : d - a = a * κ := by rw [hd]; ring
  have hdk : d - a * κ = a := by rw [hd]; ring
  have hℓc : Continuous ℓ := continuous_if_le continuous_id continuous_const
    (by fun_prop) (by fun_prop) fun δ hδ => by subst hδ; ring
  have hℓm : StrictMono ℓ := by
    intro s t hst
    simp only [ℓ, hda, hdk]
    have hp : 0 < a / (a * κ) := by positivity
    split_ifs with h1 h2
    · exact mul_lt_mul_of_pos_right hst hκ
    · nlinarith [mul_le_mul_of_nonneg_right h1 hκ.le, mul_pos (sub_pos.2 (not_le.1 h2)) hp]
    · linarith
    · nlinarith [mul_lt_mul_of_pos_right hst hp]
  have hℓ0 : ℓ 0 = 0 := by simp [ℓ, ha.le]
  have hℓd : ℓ d = d := by
    simp only [ℓ, if_neg (show ¬ d ≤ a by rw [hd]; nlinarith [mul_pos ha hκ]), hda, hdk]
    field_simp
    rw [hd]; ring
  have hbij : BijOn (fun p : (Circle × Circle) × ℝ => (p.1, ℓ p.2)) (univ ×ˢ Icc 0 d)
      (univ ×ˢ Icc 0 d) := by
    refine ⟨fun p hp => ⟨trivial, hℓ0 ▸ hℓm.monotone hp.2.1, hℓd ▸ hℓm.monotone hp.2.2⟩,
      fun p _ q _ h => Prod.ext (congrArg Prod.fst h :) (hℓm.injective (congrArg Prod.snd h :)),
      fun p hp => ?_⟩
    obtain ⟨δ, hδ, hδp⟩ := intermediate_value_Icc hd0.le hℓc.continuousOn
      (show p.2 ∈ Icc (ℓ 0) (ℓ d) by rw [hℓ0, hℓd]; exact hp.2)
    exact ⟨(p.1, δ), ⟨trivial, hδ⟩, Prod.ext rfl hδp⟩
  obtain ⟨e, he⟩ := exists_homeomorph_polar (F := fun p => (p.1, ℓ p.2)) (by fun_prop) hbij
    (fun p _ => ⟨fun h => hℓm.injective (h.trans hℓ0.symm), fun h => by
      show ℓ p.2 = 0
      rw [h, hℓ0]⟩) Function.injective_id fun _ => rfl
  obtain ⟨Ψ, hΨ, hout⟩ := exists_homeomorph_extend e fun y hy => by
    obtain ⟨u, hu⟩ := exists_polarPoint_eq y.1
    have hy' : y = ⟨polarPoint ((y.1.1, u), d),
        (norm_polarPoint hd0.le).le⟩ := Subtype.ext (hu.symm.trans (by rw [hy]))
    rw [hy']
    exact Subtype.ext ((he _ d _ (right_mem_Icc.2 hd0.le)).trans (by simp only [hℓd]))
  refine ⟨Ψ, d, hout, fun x δ hδ => ?_⟩
  have hδd : δ ∈ Icc 0 d := ⟨hδ.1, hδ.2.trans (by rw [hd]; nlinarith [mul_pos ha hκ])⟩
  rw [hΨ ⟨polarPoint (x, δ), (norm_polarPoint hδ.1).trans_le hδd.2⟩, he x δ _ hδd]
  simp only [ℓ, if_pos hδ.2]

/-- **Straightening rays about a closed curve.**  The short rays go onto the twisted radii of the
solid torus, and each loop at a fixed short time is homotopic, off the core, to a twisted
longitude. -/
theorem exists_homeomorph_tubeRayPoint [T2Space E] {j : Circle × ℂ → E} (hj : IsOpenEmbedding j)
    {ψ : E → ℂ} (hψ : ContDiffOn ℝ 1 ψ (range j)) (hψj : ∀ p, ψ (j p) = p.2)
    {c : Circle → E} (hc : ∀ z, j (z, 0) = c z) {F : Circle × Circle → E} (hF : Continuous F)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hinj : InjOn (tubeRayPoint c F) (univ ×ˢ Ioc 0 r₀))
    {δ : ℝ} (hδ : 0 < δ) (hloc : ∀ z u, ∀ β ∈ Ioo 0 δ, 0 < planeCross
      (fderiv ℝ ψ (c z) (F (z, u))) (fderiv ℝ ψ (c z) (F (z, u * Circle.exp β))))
    {z₀ : Circle} (hhalf : ∀ u, ∀ β ∈ Ioo 0 π, 0 < planeCross
      (fderiv ℝ ψ (c z₀) (F (z₀, u))) (fderiv ℝ ψ (c z₀) (F (z₀, u * Circle.exp β)))) :
    ∃ k : ℤ, ∃ r > 0, r ≤ r₀ ∧ ∀ ε ∈ Ioc 0 r,
      (∃ Ψ : E ≃ₜ E, Bornology.IsBounded {x | Ψ x ≠ x} ∧ (∀ x ∉ range j, Ψ x = x) ∧
        ∀ x, ∀ s ∈ Icc 0 ε,
          Ψ (tubeRayPoint c F (x, s)) = j (x.1, s • ((x.1 ^ k * x.2 : Circle) : ℂ))) ∧
      ∃ H : ℝ × Circle → E, Continuous H ∧ (∀ p z, H p ≠ c z) ∧
        (∀ z, H (0, z) = tubeRayPoint c F ((z, 1), ε)) ∧
        ∀ z, H (1, z) = j (z, ε • ((z ^ k : Circle) : ℂ)) := by
  have hcc : Continuous c := by
    rw [show c = fun z => j (z, 0) from funext fun z => (hc z).symm]
    exact hj.continuous.comp (continuous_id.prodMk continuous_const)
  have hD : ContinuousOn (fderiv ℝ ψ) (range j) :=
    hψ.continuousOn_fderiv_of_isOpen hj.isOpen_range le_rfl
  have hrayc : Continuous (tubeRayPoint c F) :=
    (hcc.comp (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (hF.comp continuous_fst))
  obtain ⟨r₁, hr₁, hrange⟩ := exists_stretch_subset (hj.isOpen_range.preimage hrayc) fun x =>
    ⟨(x.1, 0), by simp [tubeRayPoint, hc]⟩
  -- the rays with their time kept in the stretch
  let cl : (Circle × Circle) × ℝ → E := fun p => tubeRayPoint c F (p.1, clampTime r₁ p.2)
  have hclc : Continuous cl :=
    hrayc.comp (continuous_fst.prodMk (by unfold clampTime; fun_prop))
  have hclr : ∀ p, cl p ∈ range j := fun p => hrange _ _ (clampTime_mem hr₁.le _)
  let A : (Circle × Circle) × ℝ → Circle := fun p =>
    (hj.toIsEmbedding.toHomeomorph.symm ⟨cl p, hclr p⟩).1
  have hAc : Continuous A :=
    continuous_fst.comp (hj.toIsEmbedding.toHomeomorph.symm.continuous.comp (hclc.subtype_mk hclr))
  have hAj : ∀ p, j (A p, ψ (cl p)) = cl p := fun p => by
    have h := congrArg Subtype.val
      (hj.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨cl p, hclr p⟩)
    set w := hj.toIsEmbedding.toHomeomorph.symm ⟨cl p, hclr p⟩
    have hw : j w = cl p := h
    show j (w.1, ψ (cl p)) = cl p
    rw [← hw, hψj]
  -- the speed and the mean speed in the disc
  let v : (Circle × Circle) × ℝ → ℂ := fun p => fderiv ℝ ψ (cl p) (F p.1)
  have hvc : Continuous v :=
    (hD.comp_continuous hclc hclr).clm_apply (hF.comp continuous_fst)
  let q : (Circle × Circle) × ℝ → ℂ := fun p => ∫ τ in (0 : ℝ)..1, v (p.1, τ * clampTime r₁ p.2)
  have hqc : Continuous q := continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : (Circle × Circle) × ℝ) τ => v (p.1, τ * clampTime r₁ p.2)) (hvc.comp
      (f := fun z : ((Circle × Circle) × ℝ) × ℝ => (z.1.1, z.2 * clampTime r₁ z.1.2))
      (by unfold clampTime; fun_prop)) 0 1
  have hcl : ∀ x, ∀ s ∈ Icc 0 r₁, cl (x, s) = tubeRayPoint c F (x, s) := fun x s hs => by
    simp only [cl, clampTime_of_mem hs]
  have hder : ∀ x, ∀ s ∈ Icc 0 r₁,
      HasDerivAt (fun t => ψ (tubeRayPoint c F (x, t))) (v (x, s)) s := fun x s hs => by
    simp only [v, hcl x s hs]
    have hd : HasFDerivAt ψ (fderiv ℝ ψ (tubeRayPoint c F (x, s))) (tubeRayPoint c F (x, s)) :=
      ((hψ.contDiffAt (hj.isOpen_range.mem_nhds (hrange x s hs))).differentiableAt
        one_ne_zero).hasFDerivAt
    refine hd.comp_hasDerivAt s ?_
    simpa [tubeRayPoint] using ((hasDerivAt_id s).smul_const (F x)).const_add (c x.1)
  have hψc : ∀ x : Circle × Circle, ψ (tubeRayPoint c F (x, 0)) = 0 := fun x => by
    simp [tubeRayPoint, ← hc, hψj]
  have hq : ∀ x, ∀ s ∈ Icc 0 r₁, ψ (tubeRayPoint c F (x, s)) = s • q (x, s) := fun x s hs => by
    have hts : ∀ τ ∈ uIcc (0 : ℝ) 1, τ * s ∈ Icc 0 r₁ := fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      exact ⟨mul_nonneg hτ.1 hs.1, (mul_le_of_le_one_left hs.1 hτ.2).trans hs.2⟩
    have h := integral_eq_sub_of_hasDerivAt (f := fun τ => ψ (tubeRayPoint c F (x, τ * s)))
      (f' := fun τ => s • v (x, τ * s))
      (fun τ hτ => HasDerivAt.scomp (g₁ := fun t => ψ (tubeRayPoint c F (x, t)))
        (h := fun τ => τ * s) τ (hder x _ (hts τ hτ))
        (by simpa using (hasDerivAt_id τ).mul_const s))
      (((hvc.comp (f := fun τ : ℝ => (x, τ * s)) (by fun_prop)).const_smul s).intervalIntegrable
        0 1)
    rw [intervalIntegral.integral_smul] at h
    simp only [one_mul, zero_mul, hψc, sub_zero] at h
    rw [← h]
    simp only [q, clampTime_of_mem hs]
  have hq0 : ∀ x, q (x, 0) = fderiv ℝ ψ (c x.1) (F x) := fun x => by
    have h0 : clampTime r₁ 0 = 0 := clampTime_of_mem (left_mem_Icc.2 hr₁.le)
    simp [q, v, cl, h0, tubeRayPoint]
  -- the angle on the core
  let f : ℝ × ℝ → ℂ := fun p => q ((Circle.exp p.1, Circle.exp p.2), 0)
  have hfc : Continuous f := by fun_prop
  have hfD : ∀ p, f p = fderiv ℝ ψ (c (Circle.exp p.1)) (F (Circle.exp p.1, Circle.exp p.2)) :=
    fun p => hq0 _
  have hf0 : ∀ p, f p ≠ 0 := fun p hp => by
    have := hloc (Circle.exp p.1) (Circle.exp p.2) (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    rw [← hfD, hp] at this
    simp [planeCross] at this
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨Q, hQ, hQm, hQ₁, ⟨k, hQ₂⟩, hQe⟩ := exists_angle_family hfc hf0
    (fun θ α => by simp [f]) (fun θ α => by simp [f]) hδ
    (fun θ α β hβ => by
      simpa only [hfD, Circle.exp_add] using hloc (Circle.exp θ) (Circle.exp α) β hβ)
    (θ₀ := θ₀) (fun α β hβ => by
      simpa only [hfD, Circle.exp_add] using hhalf (Circle.exp α) β hβ)
  -- a stretch on which the distance from the core increases
  obtain ⟨r₂, hr₂, hgood⟩ := exists_stretch_subset
    ((isOpen_compl_singleton.preimage hqc).inter (isOpen_Ioi.preimage (hqc.inner (𝕜 := ℝ) hvc)))
    fun x => by
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1
      obtain ⟨α, hα⟩ := Circle.exp_surjective x.2
      have hne : q (x, 0) ≠ 0 := by
        rw [show x = (Circle.exp θ, Circle.exp α) by rw [hθ, hα]]
        exact hf0 (θ, α)
      refine ⟨hne, ?_⟩
      show (0 : ℝ) < ⟪q (x, 0), v (x, 0)⟫
      rw [show v (x, 0) = q (x, 0) by
        have h0 : clampTime r₁ 0 = 0 := clampTime_of_mem (left_mem_Icc.2 hr₁.le)
        simp [hq0, v, cl, h0, tubeRayPoint]]
      exact real_inner_self_pos.2 hne
  set r := min r₀ (min r₁ r₂)
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
  have hI₁ : ∀ {s}, s ∈ Icc 0 r → s ∈ Icc 0 r₁ := fun hs =>
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hI₂ : ∀ {s}, s ∈ Icc 0 r → s ∈ Icc 0 r₂ := fun hs =>
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hray : ∀ x, ∀ s ∈ Icc 0 r, j (A (x, s), s • q (x, s)) = tubeRayPoint c F (x, s) :=
    fun x s hs => by
      have h := hAj (x, s)
      rwa [hcl x s (hI₁ hs), hq x s (hI₁ hs)] at h
  obtain ⟨Ψ₁, R, κ, r', hκ, hr', hr'r, hout, hΨ₁⟩ := exists_homeomorph_straighten hr
    (A := A) (q := q) hAc.continuousOn hqc.continuousOn
    (fun p hp => (hgood p.1 p.2 (hI₂ hp.2)).1)
    (fun p hp p' hp' h => hinj ⟨trivial, hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
      ⟨trivial, hp'.2.1, hp'.2.2.trans (min_le_left _ _)⟩ (by
        rw [← hray _ _ ⟨hp.2.1.le, hp.2.2⟩, ← hray _ _ ⟨hp'.2.1.le, hp'.2.2⟩]
        exact congrArg j h))
    (fun x => by
      have hsq : StrictMonoOn (fun s => ‖ψ (tubeRayPoint c F (x, s))‖ ^ 2) (Icc 0 r) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs =>
          ((hder x s (hI₁ hs)).norm_sq).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [((hder x s (hI₁ (Ioo_subset_Icc_self hs))).norm_sq).deriv,
          hq x s (hI₁ (Ioo_subset_Icc_self hs)), real_inner_smul_left]
        have := mul_pos hs.1 (hgood x s (hI₂ (Ioo_subset_Icc_self hs))).2
        linarith
      intro s hs t ht hst
      have hn : ∀ u ∈ Icc 0 r, u * ‖q (x, u)‖ = ‖ψ (tubeRayPoint c F (x, u))‖ := fun u hu => by
        rw [hq x u (hI₁ hu), norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      simp only [hn s hs, hn t ht]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsq hs ht hst))
    continuous_id strictMono_id (fun _ => rfl) hQ hQm hQ₁ hQ₂
    (fun θ α => by
      refine (Prod.ext_iff.1 (hj.injective (a₁ := (A ((Circle.exp θ, Circle.exp α), 0),
        (0 : ℝ) • q ((Circle.exp θ, Circle.exp α), 0))) (a₂ := (Circle.exp θ, 0)) ?_)).1
      rw [hray _ 0 (left_mem_Icc.2 hr.le), hc]
      simp [tubeRayPoint])
    (fun θ α => hQe (θ, α))
  refine ⟨k, r', hr', hr'r.trans (min_le_left _ _), fun ε hε => ⟨?_, ?_⟩⟩
  · -- the homeomorphism
    obtain ⟨Ψ₂, R₂, hout₂, hΨ₂⟩ :=
      exists_homeomorph_rescale (mul_pos hκ hε.1) (inv_pos.2 hκ)
    obtain ⟨Φ, hΦ, hΦout⟩ := Knot.exists_homeomorph_of_isOpenEmbedding hj (Ψ₁.trans Ψ₂)
      (C := univ ×ˢ Metric.closedBall 0 (max R R₂))
      (isCompact_univ.prod (isCompact_closedBall _ _)) (fun y hy => by
        have hy' : max R R₂ < ‖y.2‖ := by simpa using hy
        rw [Homeomorph.trans_apply, hout y ((le_max_left _ _).trans hy'.le),
          hout₂ y ((le_max_right _ _).trans hy'.le)])
    refine ⟨Φ, ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (max R R₂))).image
      hj.continuous).isBounded.subset fun x hx => ?_, hΦout, fun x s hs => ?_⟩
    · by_contra hnot
      refine hx ?_
      by_cases hxr : x ∈ range j
      · obtain ⟨y, rfl⟩ := hxr
        have hy' : max R R₂ < ‖y.2‖ := by
          by_contra hle
          exact hnot ⟨y, ⟨trivial, by simpa using not_lt.1 hle⟩, rfl⟩
        rw [hΦ, Homeomorph.trans_apply, hout y ((le_max_left _ _).trans hy'.le),
          hout₂ y ((le_max_right _ _).trans hy'.le)]
      · exact hΦout x hxr
    · have hsr' : s ∈ Icc 0 r' := ⟨hs.1, hs.2.trans hε.2⟩
      rw [← hray x s ⟨hs.1, hsr'.2.trans hr'r⟩, hΦ, Homeomorph.trans_apply, hΨ₁ x s hsr']
      have h := hΨ₂ (x.1, x.1 ^ k * x.2) (κ * s)
        ⟨mul_nonneg hκ.le hs.1, mul_le_mul_of_nonneg_left hs.2 hκ.le⟩
      simp only [polarPoint] at h
      rw [h, mul_comm κ s, mul_assoc, mul_inv_cancel₀ hκ.ne', mul_one]
  · -- the loop
    have hexp : IsOpenQuotientMap Circle.exp := ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    let w : Circle → ℝ := fun z => Q (Complex.arg (z : ℂ), 0) - k * Complex.arg (z : ℂ)
    have hw : ∀ θ, w (Circle.exp θ) = Q (θ, 0) - k * θ := fun θ => by
      have hper : Function.Periodic (fun θ => Q (θ, 0) - k * θ) (2 * π) := fun θ => by
        simp only [hQ₂]; ring
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
      show (fun θ => Q (θ, 0) - k * θ) (Complex.arg (Circle.exp θ : ℂ)) = _
      rw [hi]
      exact hper.int_mul i θ
    have hwc : Continuous w := hexp.continuous_comp_iff.1 (by
      rw [show w ∘ Circle.exp = fun θ => Q (θ, 0) - k * θ from funext hw]
      fun_prop)
    let a : ℝ → ℝ := fun τ => max 0 (min 1 (1 - 2 * τ)) * ε
    let b : ℝ → ℝ := fun τ => max 0 (min 1 (2 * τ - 1))
    have haI : ∀ τ, a τ ∈ Icc 0 r := fun τ => ⟨mul_nonneg (le_max_left _ _) hε.1.le,
      (mul_le_of_le_one_left hε.1.le (max_le zero_le_one (min_le_left _ _))).trans
        (hε.2.trans hr'r)⟩
    let N : Circle → ℝ := fun z => ‖q ((z, 1), 0)‖
    have hN : ∀ z, 0 < N z := fun z => norm_pos_iff.2 (hgood (z, 1) 0 (left_mem_Icc.2 hr₂.le)).1
    let H : ℝ × Circle → E := fun p => j (A ((p.2, 1), a p.1),
      ε • (((1 - b p.1) + b p.1 / N p.2) •
        (q ((p.2, 1), a p.1) * (Circle.exp (-(b p.1 * w p.2)) : ℂ))))
    refine ⟨H, ?_, fun p z hH => ?_, fun z => ?_, fun z => ?_⟩
    · have hNc : Continuous N := by fun_prop
      have hdiv : Continuous fun p : ℝ × Circle => b p.1 / N p.2 :=
        (by fun_prop : Continuous fun p : ℝ × Circle => b p.1).div (hNc.comp continuous_snd)
          fun p => (hN _).ne'
      fun_prop
    · rw [← hc z] at hH
      have h2 := (Prod.ext_iff.1 (hj.injective hH)).2
      simp only [smul_eq_zero, mul_eq_zero, Circle.coe_ne_zero, or_false] at h2
      rcases h2 with h | h | h
      · exact hε.1.ne' h
      · have hb1 : b p.1 ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hb0 : 0 ≤ b p.1 := le_max_left _ _
        rcases hb0.eq_or_lt with h0 | h0
        · rw [← h0] at h; simp at h
        · linarith [div_pos h0 (hN p.2)]
      · exact (hgood _ _ (hI₂ (haI _))).1 h
    · have ha : a 0 = ε := by simp [a]
      have hb : b 0 = 0 := by simp [b]
      simp only [H, ha, hb, zero_div, sub_zero, add_zero, one_smul, zero_mul, neg_zero,
        Circle.exp_zero, Circle.coe_one, mul_one]
      exact hray _ ε ⟨hε.1.le, hε.2.trans hr'r⟩
    · have ha : a 1 = 0 := by simp [a]
      have hb : b 1 = 1 := by simp [b]; norm_num
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      have hA0 : A ((Circle.exp θ, 1), 0) = Circle.exp θ := by
        refine (Prod.ext_iff.1 (hj.injective (a₁ := (A ((Circle.exp θ, 1), 0),
          (0 : ℝ) • q ((Circle.exp θ, 1), 0))) (a₂ := (Circle.exp θ, 0)) ?_)).1
        rw [hray _ 0 (left_mem_Icc.2 hr.le), hc]
        simp [tubeRayPoint]
      have hqθ : q ((Circle.exp θ, 1), 0) = N (Circle.exp θ) • (Circle.exp (Q (θ, 0)) : ℂ) := by
        have := hQe (θ, 0)
        simpa only [f, Circle.exp_zero] using this
      simp only [H, ha, hb, hA0, sub_self, zero_add, one_mul, hw]
      congr 3
      rw [hqθ, smul_mul_assoc, smul_smul, div_mul_cancel₀ _ (hN _).ne', one_smul, ← Circle.coe_mul,
        ← Circle.exp_add, show Q (θ, 0) + -(Q (θ, 0) - k * θ) = k * θ by ring,
        Circle.exp_intCast_mul]

end LowDimensionalTopology.Tower
