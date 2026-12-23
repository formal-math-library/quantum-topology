/-
The second variation of length on a piece of a geodesic inside one chart.
-/
import Canon.Lemmas.Riemannian.Geodesic.Coordinate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Second variation on a coordinate piece of a geodesic

A unit speed geodesic `c`, a parallel family `P` along it and an affine function `φ` give the
variations `c_x(s) = c(s) + V - ½ Γ(V, V)`, `V = φ(s) P_s x`, whose covariant acceleration in `x`
vanishes at `x = 0`.

* `Riemannian.exists_quadratic_approx`: uniform second order Taylor approximation along a compact
  set of parameters.
* `Riemannian.secondVariation_energy`: the second derivative of the squared speed.
* `Riemannian.IsGeodesicOn.eventually_integral_sqrt_le`: the length of the varied piece is at most
  its length plus the first variation and half the index form, up to `η ‖x‖²`.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- **Uniform Taylor approximation of second order.** -/
theorem exists_quadratic_approx {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {F : X × S → ℝ} {W : Set (X × S)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W) {K : Set S} (hK : IsCompact K)
    (hKW : ∀ s ∈ K, ((0 : X), s) ∈ W) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ s ∈ K, (x, s) ∈ W ∧
      |F (x, s) - F (0, s) - fderiv ℝ F (0, s) (x, 0) -
        fderiv ℝ (fderiv ℝ F) (0, s) (x, 0) (x, 0) / 2| ≤ η * ‖x‖ ^ 2 := by
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) W := hF.fderiv_of_isOpen hW (by norm_num)
  have hF2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) W := hF1.continuousOn_fderiv_of_isOpen hW le_rfl
  have hev : ∀ᶠ x in 𝓝 (0 : X), ∀ s ∈ K, (x, s) ∈ W ∧
      ‖fderiv ℝ (fderiv ℝ F) (x, s) - fderiv ℝ (fderiv ℝ F) (0, s)‖ < η := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have h0 := hW.mem_nhds (hKW s hs)
    have hpr : Tendsto (fun z : X × S => ((0 : X), z.2)) (𝓝 (0, s)) (𝓝 (0, s)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have hc := hF2.continuousAt h0
    refine Filter.Eventually.and h0 ?_
    have ht : Tendsto (fun z : X × S =>
        ‖fderiv ℝ (fderiv ℝ F) z - fderiv ℝ (fderiv ℝ F) (0, z.2)‖) (𝓝 (0, s)) (𝓝 0) := by
      simpa using (hc.tendsto.sub (hc.tendsto.comp hpr)).norm
    exact ht.eventually_lt_const hη
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : X) hr] with x hx s hs
  refine ⟨(hr' x hx s hs).1, ?_⟩
  let i : X →L[ℝ] X × S := ContinuousLinearMap.inl ℝ X S
  set D := fderiv ℝ F (0, s) with hD
  set B := fderiv ℝ (fderiv ℝ F) (0, s) with hB
  have hFd : ∀ y ∈ Metric.ball (0 : X) r, HasFDerivAt (fun z => F (z, s))
      ((fderiv ℝ F (y, s)).comp i) y := fun y hy =>
    ((hF.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hr' y hy s hs).1)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y s)
  have hDd : ∀ y ∈ Metric.ball (0 : X) r, HasFDerivAt (fun z => fderiv ℝ F (z, s))
      ((fderiv ℝ (fderiv ℝ F) (y, s)).comp i) y := fun y hy =>
    ((hF1.differentiableOn one_ne_zero).differentiableAt
      (hW.mem_nhds (hr' y hy s hs).1)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y s)
  have hi : ‖i‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ X S
  have hsub : Metric.closedBall (0 : X) ‖x‖ ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by simpa using hx)
  -- the derivative of the error
  have h1 : ∀ y ∈ Metric.closedBall (0 : X) ‖x‖,
      ‖fderiv ℝ F (y, s) - D - B (y, 0)‖ ≤ η * ‖x‖ := by
    intro y hy
    have hbd : ∀ z ∈ Metric.closedBall (0 : X) ‖x‖,
        ‖(fderiv ℝ (fderiv ℝ F) (z, s) - B).comp i‖ ≤ η := fun z hz =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hi).trans (hr' z (hsub hz) s hs).2.le)
    have hd : ∀ z ∈ Metric.closedBall (0 : X) ‖x‖, HasFDerivWithinAt
        (fun z => fderiv ℝ F (z, s) - B (z, 0)) ((fderiv ℝ (fderiv ℝ F) (z, s) - B).comp i)
        (Metric.closedBall 0 ‖x‖) z := fun z hz => by
      refine (((hDd z (hsub hz)).sub (B.comp i).hasFDerivAt).congr_fderiv ?_).hasFDerivWithinAt
      exact ContinuousLinearMap.ext fun w => by simp
    have h := (convex_closedBall (0 : X) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd
      (Metric.mem_closedBall_self (norm_nonneg x)) hy
    have h0 : B ((0 : X), (0 : S)) = 0 := map_zero B
    rw [h0, sub_zero, sub_zero] at h
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.1 hy) hη.le))
    rw [hD]
    congr 1
    abel
  have hsym : ∀ u w : X × S, B u w = B w u := fun u w =>
    ((hF.contDiffAt (hW.mem_nhds (hKW s hs))).isSymmSndFDerivAt (by simp)).eq u w
  have hd : ∀ z ∈ Metric.closedBall (0 : X) ‖x‖, HasFDerivWithinAt
      (fun z => F (z, s) - D (z, 0) - B (z, 0) (z, 0) * (1 / 2))
      ((fderiv ℝ F (z, s) - D - B (z, 0)).comp i) (Metric.closedBall 0 ‖x‖) z := fun z hz => by
    have hq := (((B.comp i).hasFDerivAt (x := z)).clm_apply
      (i.hasFDerivAt (x := z))).mul_const (1 / 2 : ℝ)
    refine ((((hFd z (hsub hz)).sub (D.comp i).hasFDerivAt).sub hq).congr_fderiv ?_).hasFDerivWithinAt
    ext w
    simp [i]
    linarith [hsym (w, 0) (z, 0)]
  have h := (convex_closedBall (0 : X) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun z hz => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hi).trans (h1 z hz)))
    (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0 : X) ‖x‖ by simp)
  have h0 : D ((0 : X), (0 : S)) = 0 := map_zero D
  have h0' : B ((0 : X), (0 : S)) = 0 := map_zero B
  simp only [h0, h0', zero_apply, sub_zero, Real.norm_eq_abs] at h
  simp only [zero_mul, sub_zero] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  congr 1
  ring_nf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- The derivative of the Christoffel symbols is symmetric in the lower slots. -/
theorem IsMetricOn.fderiv_christoffelCLM_symm (hg : IsMetricOn g U) {y : E} (hy : y ∈ U)
    (u v w : E) : fderiv ℝ (christoffelCLM g) y u v w = fderiv ℝ (christoffelCLM g) y u w v := by
  have hd := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have e : ∀ a b, HasFDerivAt (fun z => christoffel g z a b)
      (((fderiv ℝ (christoffelCLM g) y).flip a).flip b) y := fun a b => by
    refine ((hd.clm_apply (hasFDerivAt_const a y)).clm_apply
      (hasFDerivAt_const b y)).congr_fderiv ?_
    ext z
    simp
  have := congrArg (fun L : E →L[ℝ] E => L u) ((e v w).unique
    ((e w v).congr_of_eventuallyEq (Eventually.of_forall fun z =>
      christoffel_comm hg.symm z v w)))
  simpa using this

/-- The second derivative of a metric in terms of its Christoffel symbols. -/
theorem IsMetricOn.fderiv_fderiv_apply (hg : IsMetricOn g U) {y : E} (hy : y ∈ U)
    (p q a b : E) :
    fderiv ℝ (fderiv ℝ g) y q p a b =
      g y (fderiv ℝ (christoffelCLM g) y q p a) b + fderiv ℝ g y q (christoffel g y p a) b +
        (g y a (fderiv ℝ (christoffelCLM g) y q p b) +
          fderiv ℝ g y q a (christoffel g y p b)) := by
  have hCd := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((((hg.contDiffAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))).hasFDerivAt
  have hl := ((h2.clm_apply (hasFDerivAt_const p y)).clm_apply
    (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
  have e1 := (hgd.clm_apply ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply
    (hasFDerivAt_const a y))).clm_apply (hasFDerivAt_const b y)
  have e2 := (hgd.clm_apply (hasFDerivAt_const a y)).clm_apply
    ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const b y))
  have := congrArg (fun L : E →L[ℝ] ℝ => L q) (hl.unique ((e1.add e2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => by
      simpa using fderiv_eq_christoffel hg.symm (hg.isInvertible hz) p a b)))
  simpa using this

/-- **The second derivative of the squared speed** of the variation
`y + ε φ p - ε²/2 φ² Γ(p, p)` of a geodesic with velocity `v` and parallel field `p`. -/
theorem secondVariation_energy (hg : IsMetricOn g U) {y : E} (hy : y ∈ U) (v p : E) (φ β : ℝ) :
    let C := christoffel g y
    let V' := β • p - φ • C v p
    let Q' := (2 * φ * β) • C p p +
      φ ^ 2 • (fderiv ℝ (christoffelCLM g) y v p p - (2 : ℝ) • C (C v p) p)
    fderiv ℝ (fderiv ℝ g) y (φ • p) (φ • p) v v - fderiv ℝ g y (φ ^ 2 • C p p) v v +
        4 * fderiv ℝ g y (φ • p) V' v + 2 * g y V' V' - 2 * g y v Q' =
      2 * (β ^ 2 * g y p p + φ ^ 2 * g y (curvature g y p v p) v) := by
  intro C V' Q'
  have hc : ∀ a b c, fderiv ℝ g y a b c = g y (C a b) c + g y b (C a c) :=
    fderiv_eq_christoffel hg.symm (hg.isInvertible hy)
  have hs : ∀ a b, C a b = C b a := christoffel_comm hg.symm y
  set D := fderiv ℝ (christoffelCLM g) y with hD
  have hDs : D p v p = D p p v := hg.fderiv_christoffelCLM_symm hy p v p
  rw [hg.curvature_eq hy]
  simp only [map_smul, smul_apply, smul_eq_mul, hg.fderiv_fderiv_apply hy, ← hD,
    show christoffel g y = C from rfl, hc]
  simp only [V', Q', map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    christoffelCLM_apply]
  have l2 : ∀ a, C a (β • p - φ • C v p) = β • C a p - φ • C a (C v p) := fun a => by
    simp [C, ← christoffelCLM_apply, map_sub, map_smul]
  show _ = 2 * (β ^ 2 * g y p p + φ ^ 2 * (g y (D p v p) v - g y (D v p p) v +
    g y (C p (C v p)) v - g y (C v (C p p)) v))
  simp only [l2, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hs p v, hs (C p p) v, hs (C v p) p, hDs]
  simp only [hg.symm y v, hg.symm y (C v p) p]
  ring

/-- The point `y + V - ½ Γ(V, V)` in the second order direction `V` from `y`. -/
noncomputable def variationPoint (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y V : E) : E :=
  y + V - (1 / 2 : ℝ) • christoffel g y V V

variable {c : ℝ → E} {J : Set ℝ} {P : ℝ → E →L[ℝ] E}

/-- The velocity in the time of the variation `variationPoint g (c r) ((α + β r) • P r x)`. -/
noncomputable def variationVelocity (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E)
    (P : ℝ → E →L[ℝ] E) (α β : ℝ) (s : ℝ) (x : E) : E :=
  deriv c s + (β • P s x - (α + β * s) • christoffel g (c s) (deriv c s) (P s x)) -
    (1 / 2 : ℝ) • ((2 * (α + β * s) * β) • christoffel g (c s) (P s x) (P s x) +
      (α + β * s) ^ 2 • (fderiv ℝ (christoffelCLM g) (c s) (deriv c s) (P s x) (P s x) -
        (2 : ℝ) • christoffel g (c s) (christoffel g (c s) (deriv c s) (P s x)) (P s x)))

/-- The velocity of the variation of a geodesic by a parallel field. -/
theorem IsGeodesicOn.hasDerivAt_variationPoint (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hP : IsParallelAlong g c P J) (α β : ℝ) {s : ℝ} (hs : s ∈ J) (x : E) :
    HasDerivAt (fun r => variationPoint g (c r) ((α + β * r) • P r x))
      (variationVelocity g c P α β s x) s := by
  have hφ : HasDerivAt (fun r => α + β * r) β s := by
    simpa using ((hasDerivAt_id s).const_mul β).const_add α
  have hΓ : HasDerivAt (fun r => christoffelCLM g (c r))
      (fderiv ℝ (christoffelCLM g) (c s) (deriv c s)) s :=
    (hg.differentiableAt_christoffelCLM (h.mem s hs)).hasFDerivAt.comp_hasDerivAt s
      (h.hasDerivAt s hs)
  have hV : HasDerivAt (fun r => (α + β * r) • P r x) _ s := hφ.smul (hP.hasDerivAt_apply hs x)
  have h2 := ((hΓ.clm_apply hV).clm_apply hV).const_smul (1 / 2 : ℝ)
  refine (((h.hasDerivAt s hs).add hV).sub h2).congr_deriv ?_
  have hsy : ∀ a b, christoffelCLM g (c s) a b = christoffelCLM g (c s) b a := fun a b => by
    simpa using christoffel_comm hg.symm (c s) a b
  rw [variationVelocity]
  simp only [← christoffelCLM_apply, map_add, map_smul, map_neg, add_apply, smul_apply,
    neg_apply, smul_neg]
  rw [hsy (P s x) (christoffelCLM g (c s) (deriv c s) (P s x))]
  module

/-- The variation is smooth in the direction and the time. -/
theorem IsGeodesicOn.contDiffOn_variationPoint (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hP : IsParallelAlong g c P J) (α β : ℝ) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1))
      (univ ×ˢ J) := by
  have hm : MapsTo (Prod.snd : E × ℝ → ℝ) (univ ×ˢ J) J := fun z hz => hz.2
  have hc : ContDiffOn ℝ ∞ (fun z : E × ℝ => c z.2) (univ ×ˢ J) :=
    (h.contDiffOn hg).1.comp contDiffOn_snd hm
  have hφ : ContDiffOn ℝ ∞ (fun z : E × ℝ => α + β * z.2) (univ ×ˢ J) :=
    (contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn
  have hV : ContDiffOn ℝ ∞ (fun z : E × ℝ => (α + β * z.2) • P z.2 z.1) (univ ×ˢ J) :=
    hφ.smul (((hP.contDiffOn h hg).comp contDiffOn_snd hm).clm_apply contDiffOn_fst)
  exact ((hc.add hV).sub ((((hg.contDiffOn_christoffelCLM.comp hc fun z hz => h.mem _ hz.2).clm_apply
    hV).clm_apply hV).const_smul (1 / 2 : ℝ))).congr fun z _ => rfl

/-- The squared speed of the variation. -/
noncomputable def variationEnergy (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E) (P : ℝ → E →L[ℝ] E)
    (α β : ℝ) (z : E × ℝ) : ℝ :=
  g (variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1))
    (variationVelocity g c P α β z.2 z.1) (variationVelocity g c P α β z.2 z.1)

/-- The squared speed of the variation is smooth where the variation lies in the domain. -/
theorem IsGeodesicOn.contDiffOn_variationEnergy (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hP : IsParallelAlong g c P J) (α β : ℝ) :
    IsOpen ((univ ×ˢ J) ∩
        (fun z : E × ℝ => variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1)) ⁻¹' U) ∧
      ContDiffOn ℝ ∞ (variationEnergy g c P α β) ((univ ×ˢ J) ∩
        (fun z : E × ℝ => variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1)) ⁻¹' U) := by
  have hp := h.contDiffOn_variationPoint hg hP α β
  have ho : IsOpen ((univ : Set E) ×ˢ J) := isOpen_univ.prod h.isOpen
  refine ⟨hp.continuousOn.isOpen_inter_preimage ho hg.isOpen, ?_⟩
  have hv : ContDiffOn ℝ ∞ (fun z : E × ℝ => variationVelocity g c P α β z.2 z.1) (univ ×ˢ J) := by
    refine ((hp.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : E), (1 : ℝ))))).congr fun z hz => ?_
    refine (h.hasDerivAt_variationPoint hg hP α β hz.2 z.1).unique ?_
    exact ((hp.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (z.1, r)) z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  exact ((hg.contDiffOn.comp (hp.mono inter_subset_left) fun z hz => hz.2).clm_apply
    (hv.mono inter_subset_left)).clm_apply (hv.mono inter_subset_left)

/-- **The two jets of the squared speed at the geodesic.** -/
theorem IsGeodesicOn.variationEnergy_jets (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hP : IsParallelAlong g c P J) (α β : ℝ) {s : ℝ} (hs : s ∈ J) (x : E) :
    fderiv ℝ (variationEnergy g c P α β) (0, s) (x, 0) =
        2 * β * g (c s) (P s x) (deriv c s) ∧
      fderiv ℝ (fderiv ℝ (variationEnergy g c P α β)) (0, s) (x, 0) (x, 0) =
        2 * (β ^ 2 * g (c s) (P s x) (P s x) + (α + β * s) ^ 2 *
          g (c s) (curvature g (c s) (P s x) (deriv c s) (P s x)) (deriv c s)) := by
  obtain ⟨hWo, hFs⟩ := h.contDiffOn_variationEnergy hg hP α β
  set φ := α + β * s
  set p := P s x
  set v := deriv c s
  have key := secondVariation_energy hg (h.mem s hs) v p φ β
  simp only at key
  set Γ := christoffel g (c s) with hΓ
  set V' := β • p - φ • Γ v p
  set Q := φ ^ 2 • Γ p p
  set Q' := (2 * φ * β) • Γ p p +
    φ ^ 2 • (fderiv ℝ (christoffelCLM g) (c s) v p p - (2 : ℝ) • Γ (Γ v p) p)
  let y : ℝ → E := fun ε => c s + ε • (φ • p) - (ε ^ 2 / 2) • Q
  let w : ℝ → E := fun ε => v + ε • V' - (ε ^ 2 / 2) • Q'
  have hF : ∀ ε : ℝ, variationEnergy g c P α β (ε • x, s) = g (y ε) (w ε) (w ε) := fun ε => by
    have e1 : variationPoint g (c s) (φ • P s (ε • x)) = y ε := by
      simp only [variationPoint, y, Q, hΓ, p, ← christoffelCLM_apply, map_smul, smul_apply]
      module
    have e2 : variationVelocity g c P α β s (ε • x) = w ε := by
      simp only [variationVelocity, w, Q', V', hΓ, p, v, φ, ← christoffelCLM_apply, map_smul,
        smul_apply]
      module
    rw [← e1, ← e2]
    rfl
  have hy : ∀ ε, HasDerivAt y (φ • p - ε • Q) ε := fun ε => by
    refine (((hasDerivAt_id ε).smul_const (φ • p)).const_add (c s)).sub
      ((((hasDerivAt_id ε).pow 2).div_const 2).smul_const Q) |>.congr_deriv ?_
    simp
  have hw : ∀ ε, HasDerivAt w (V' - ε • Q') ε := fun ε => by
    refine (((hasDerivAt_id ε).smul_const V').const_add v).sub
      ((((hasDerivAt_id ε).pow 2).div_const 2).smul_const Q') |>.congr_deriv ?_
    simp
  have hid : ∀ ε : ℝ, HasDerivAt (fun ε : ℝ => (ε • x, s)) (x, 0) ε := fun ε => by
    simpa using ((hasDerivAt_id ε).smul_const x).prodMk (hasDerivAt_const ε s)
  have h0W : ((0 : E), s) ∈ (univ ×ˢ J) ∩
      (fun z : E × ℝ => variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1)) ⁻¹' U :=
    ⟨⟨trivial, hs⟩, by simpa [variationPoint, ← christoffelCLM_apply] using h.mem s hs⟩
  have hyU : ∀ᶠ ε in 𝓝 (0 : ℝ), y ε ∈ U :=
    (hy 0).continuousAt.eventually_mem (hg.isOpen.mem_nhds (by simpa [y] using h.mem s hs))
  have hεW : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε • x, s) ∈ (univ ×ˢ J) ∩
      (fun z : E × ℝ => variationPoint g (c z.2) ((α + β * z.2) • P z.2 z.1)) ⁻¹' U :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto (fun ε : ℝ => (ε • x, s)) (𝓝 0)
      (𝓝 ((0 : E), s))).eventually (hWo.mem_nhds h0W)
  set f' : ℝ → ℝ := fun ε => fderiv ℝ g (y ε) (φ • p - ε • Q) (w ε) (w ε) +
    g (y ε) (V' - ε • Q') (w ε) + g (y ε) (w ε) (V' - ε • Q') with hf'
  have hF' : ∀ᶠ ε in 𝓝 (0 : ℝ),
      fderiv ℝ (variationEnergy g c P α β) (ε • x, s) (x, 0) = f' ε := by
    filter_upwards [hεW, hyU] with ε hε hyε
    have h1 := ((hFs.differentiableOn (by simp)).differentiableAt
      (hWo.mem_nhds hε)).hasFDerivAt.comp_hasDerivAt ε (hid ε)
    have h2 := ((((hg.contDiffAt hyε).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ε
      (hy ε)).clm_apply (hw ε)).clm_apply (hw ε)
    exact h1.unique ((h2.congr_deriv (by simp only [hf', add_apply, Function.comp_apply])
      ).congr_of_eventuallyEq (Eventually.of_forall hF))
  have hy0 : y 0 = c s := by simp [y]
  have hw0 : w 0 = v := by simp [w]
  have hc := fderiv_eq_christoffel hg.symm (hg.isInvertible (h.mem s hs))
  constructor
  · have h0 := hF'.self_of_nhds
    simp only [zero_smul, hf', hy0, hw0, sub_zero] at h0
    rw [h0, hc, hg.symm (c s) v, hg.symm (c s) v]
    have hsv : christoffelCLM g (c s) p v = christoffelCLM g (c s) v p := by
      simpa using christoffel_comm hg.symm (c s) p v
    simp only [V', hΓ, ← christoffelCLM_apply, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hsv]
    ring
  · have hgy : HasFDerivAt g (fderiv ℝ g (c s)) (y 0) := by
      rw [hy0]
      exact ((hg.contDiffAt (h.mem s hs)).differentiableAt (by simp)).hasFDerivAt
    have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (c s)) (y 0) := by
      rw [hy0]
      exact ((((hg.contDiffAt (h.mem s hs)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp))).hasFDerivAt
    have hDF : HasFDerivAt (fderiv ℝ (variationEnergy g c P α β))
        (fderiv ℝ (fderiv ℝ (variationEnergy g c P α β)) (0, s)) ((0 : ℝ) • x, s) := by
      rw [zero_smul]
      exact ((hFs.fderiv_of_isOpen hWo (m := ∞) (by simp)).differentiableOn
        (by simp) |>.differentiableAt (hWo.mem_nhds h0W)).hasFDerivAt
    have hev0 : HasDerivAt (fun ε : ℝ => fderiv ℝ (variationEnergy g c P α β) (ε • x, s))
        (fderiv ℝ (fderiv ℝ (variationEnergy g c P α β)) (0, s) (x, 0)) 0 :=
      hDF.comp_hasDerivAt (f := fun ε : ℝ => (ε • x, s)) (0 : ℝ) (hid 0)
    have h1 : HasDerivAt (fun ε : ℝ => fderiv ℝ (variationEnergy g c P α β) (ε • x, s) (x, 0))
        (fderiv ℝ (fderiv ℝ (variationEnergy g c P α β)) (0, s) (x, 0) (x, 0)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ ((x, 0) : E × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hev0
    have hy' : HasDerivAt (fun ε : ℝ => φ • p - ε • Q) (-Q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_sub (φ • p)
    have hw' : HasDerivAt (fun ε : ℝ => V' - ε • Q') (-Q') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q').const_sub V'
    have h2 := ((((hDg.comp_hasDerivAt 0 (hy 0)).clm_apply hy').clm_apply
      (hw 0)).clm_apply (hw 0)).add
      (((hgy.comp_hasDerivAt 0 (hy 0)).clm_apply hw').clm_apply (hw 0)) |>.add
      (((hgy.comp_hasDerivAt 0 (hy 0)).clm_apply (hw 0)).clm_apply hw')
    have e := h1.unique (h2.congr_of_eventuallyEq hF')
    refine e.trans ?_
    simp only [Function.comp_apply, add_apply, hy0, hw0, zero_smul, sub_zero, map_neg,
      neg_apply] at key ⊢
    simp only [hg.symm (c s) v, fderiv_bilin_symm hg.symm (c s) _ v] at key ⊢
    linarith [key]

/-- **Second variation of length on a coordinate piece.** The curves
`s ↦ variationPoint g (c s) ((α + β s) • P s x)` stay in the domain for small `x`, and their
lengths are at most the length of the piece, the first variation and half the index form, with
an error `η ‖x‖²`. -/
theorem IsGeodesicOn.eventually_integral_sqrt_le
    (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hP : IsParallelAlong g c P J) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hunit : ∀ s ∈ Icc a b, g (c s) (deriv c s) (deriv c s) = 1) (α β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 (0 : E),
      ContDiffOn ℝ ∞ (fun s => variationPoint g (c s) ((α + β * s) • P s x)) J ∧
      (∀ s ∈ Icc a b, variationPoint g (c s) ((α + β * s) • P s x) ∈ U) ∧
      (∫ s in a..b, √(g (variationPoint g (c s) ((α + β * s) • P s x))
          (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s)
          (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s))) ≤
        (b - a) * (1 + β * g (c a) (P a x) (deriv c a)) +
          (∫ s in a..b, (β ^ 2 * (g (c a) (P a x) (P a x) - g (c a) (P a x) (deriv c a) ^ 2) +
            (α + β * s) ^ 2 *
              g (c s) (curvature g (c s) (P s x) (deriv c s) (P s x)) (deriv c s))) / 2 +
          η * ‖x‖ ^ 2 := by
  obtain ⟨hWo, hFs⟩ := h.contDiffOn_variationEnergy hg hP α β
  have hpts := h.contDiffOn_variationPoint hg hP α β
  obtain ⟨hcs, hvs⟩ := h.contDiffOn hg
  have hPs := hP.contDiffOn h hg
  set ℓ : E → ℝ → ℝ := fun x s => g (c s) (P s x) (deriv c s) with hℓdef
  set A : E → ℝ → ℝ := fun x s => β ^ 2 * g (c s) (P s x) (P s x) +
    (α + β * s) ^ 2 * g (c s) (curvature g (c s) (P s x) (deriv c s) (P s x)) (deriv c s) with hAdef
  -- constants along the piece
  obtain ⟨a', b', ha', hb', hJ'⟩ : ∃ a' b', a' < a ∧ b < b' ∧ Ioo a' b' ⊆ J := by
    obtain ⟨δ, hδ, hδJ⟩ := isCompact_Icc.exists_cthickening_subset_open h.isOpen hJ
    refine ⟨a - δ, b + δ, by linarith, by linarith, fun s hs => hδJ ?_⟩
    obtain ⟨hs1, hs2⟩ := hs
    by_cases h1 : s < a
    · refine Metric.mem_cthickening_of_dist_le s a δ _ (left_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    by_cases h2 : b < s
    · refine Metric.mem_cthickening_of_dist_le s b δ _ (right_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact Metric.self_subset_cthickening _ ⟨not_lt.1 h1, not_lt.1 h2⟩
  have hsubJ : Icc a b ⊆ Ioo a' b' := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hP' : IsParallelAlong g c P (Ioo a' b') := fun s hs => hP s (hJ' hs)
  have h' := h.mono isOpen_Ioo hJ'
  have haI : a ∈ Ioo a' b' := hsubJ (left_mem_Icc.2 hab)
  have hℓ : ∀ x, ∀ s ∈ Icc a b, ℓ x s = ℓ x a := fun x s hs =>
    hP'.apply_deriv_eq h' hg isPreconnected_Ioo (hsubJ hs) haI x
  have hpp : ∀ x, ∀ s ∈ Icc a b, g (c s) (P s x) (P s x) = g (c a) (P a x) (P a x) :=
    fun x s hs => hP'.apply_eq h' hg isPreconnected_Ioo (hsubJ hs) haI x x
  -- bound of the quadratic part
  have hsnd : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F},
      ContDiffOn ℝ ∞ f J → ContDiffOn ℝ ∞ (fun z : E × ℝ => f z.2) (univ ×ˢ J) :=
    fun hf => hf.comp contDiffOn_snd fun z hz => hz.2
  have hPx : ContDiffOn ℝ ∞ (fun z : E × ℝ => P z.2 z.1) (univ ×ˢ J) :=
    (hsnd hPs).clm_apply contDiffOn_fst
  have hA'c : ContinuousOn (fun z : E × ℝ => A z.1 z.2) (univ ×ˢ Icc a b) := by
    have hsub : (univ : Set E) ×ˢ Icc a b ⊆ univ ×ˢ J := prod_mono le_rfl hJ
    have hcU : MapsTo (fun z : E × ℝ => c z.2) (univ ×ˢ Icc a b) U :=
      fun z hz => h.mem _ (hJ hz.2)
    have hp := hPx.continuousOn.mono hsub
    have hc' := (hsnd hcs).continuousOn.mono hsub
    have hv' := (hsnd hvs).continuousOn.mono hsub
    have hgc := hg.contDiffOn.continuousOn.comp hc' hcU
    have hΓc := hg.contDiffOn_christoffelCLM.continuousOn.comp hc' hcU
    have hDc := (hg.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hg.isOpen
      (by simp)).comp hc' hcU
    refine ((continuousOn_const.mul ((hgc.clm_apply hp).clm_apply hp)).add
      ((((continuous_const.add (continuous_const.mul continuous_snd)).continuousOn).pow 2).mul ?_))
    refine ((hgc.clm_apply ?_).clm_apply hv')
    refine ContinuousOn.congr ((((hDc.clm_apply hp).clm_apply hv').clm_apply hp).sub
      (((hDc.clm_apply hv').clm_apply hp).clm_apply hp) |>.add
      ((hΓc.clm_apply hp).clm_apply ((hΓc.clm_apply hv').clm_apply hp)) |>.sub
      ((hΓc.clm_apply hv').clm_apply ((hΓc.clm_apply hp).clm_apply hp))) fun z hz => ?_
    exact hg.curvature_eq (h.mem _ (hJ hz.2)) _ _ _
  set A₀ : E → ℝ → ℝ := fun x s => A x s - β ^ 2 * ℓ x a ^ 2 with hA₀
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ x, ∀ s ∈ Icc a b, |A₀ x s| ≤ K * ‖x‖ ^ 2 := by
    have hℓc : Continuous fun z : E × ℝ => ℓ z.1 a :=
      (((g (c a)).comp (P a)).continuous.comp continuous_fst).clm_apply continuous_const
    obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : E) 1).prod
      (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
      ((hA'c.mono (prod_mono (subset_univ _) le_rfl)).sub
        (continuousOn_const.mul ((hℓc.pow 2).continuousOn)))
    refine ⟨max K 0, le_max_right _ _, fun x s hs => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hA₀, A, ℓ, -christoffelCLM_apply, hg.curvature_eq (h.mem s (hJ hs))]
    · have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul, norm_ne_zero_iff.2 hx]
      have hsc : A₀ (‖x‖⁻¹ • x) s = (‖x‖⁻¹) ^ 2 * A₀ x s := by
        simp only [hA₀, A, ℓ, map_smul, smul_apply, smul_eq_mul,
          hg.curvature_eq (h.mem s (hJ hs))]
        simp only [christoffelCLM_apply]
        simp only [← christoffelCLM_apply, map_smul, smul_apply, map_sub, map_add, smul_eq_mul,
          sub_apply, add_apply]
        ring
      have := hK (‖x‖⁻¹ • x, s) ⟨mem_closedBall_zero_iff.2 hu, hs⟩
      rw [Real.norm_eq_abs] at this
      change |A₀ (‖x‖⁻¹ • x) s| ≤ K at this
      rw [hsc, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, inv_mul_le_iff₀ (by positivity)]
        at this
      refine this.trans ?_
      rw [mul_comm]
      gcongr
      exact le_max_left _ _
  -- the estimate
  set T := b - a + 1 with hT
  have hT0 : 0 < T := by linarith
  have hlc : Continuous fun x : E => ℓ x a :=
    ((g (c a)).comp (P a)).continuous.clm_apply continuous_const
  have hμ : ∀ᶠ x in 𝓝 (0 : E), |β * ℓ x a| ≤ min (1 / 2) (η / (2 * T * (K + 1))) := by
    have ht : Tendsto (fun x : E => |β * ℓ x a|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (continuous_const.mul hlc).abs _ _ (by simp [ℓ])
    exact ht.eventually_le_const (lt_min (by norm_num) (by positivity))
  filter_upwards [exists_quadratic_approx hWo (hFs.of_le (WithTop.coe_le_coe.2 le_top))
    (isCompact_Icc (a := a) (b := b)) (fun s hs => ⟨⟨trivial, hJ hs⟩, by
      simpa [variationPoint, ← christoffelCLM_apply] using h.mem s (hJ hs)⟩)
    (show 0 < η / (2 * T) by positivity), hμ] with x hx hxμ
  have hsm : ContDiffOn ℝ ∞ (fun s => variationPoint g (c s) ((α + β * s) • P s x)) J :=
    hpts.comp ((contDiff_const (c := x)).prodMk contDiff_id).contDiffOn fun s hs => ⟨trivial, hs⟩
  refine ⟨hsm, fun s hs => (hx s hs).1.2, ?_⟩
  set m := β * ℓ x a with hm
  have hm2 : |m| ≤ 1 / 2 := hxμ.trans (min_le_left _ _)
  have hμ0 : 0 < 1 + m := by linarith [(abs_le.1 hm2).1]
  have hpw : ∀ s ∈ Icc a b,
      √(g (variationPoint g (c s) ((α + β * s) • P s x))
          (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s)
          (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s)) ≤
        (1 + m) + A₀ x s / 2 + η / T * ‖x‖ ^ 2 := by
    intro s hs
    rw [(h.hasDerivAt_variationPoint hg hP α β (hJ hs) x).deriv]
    show √(variationEnergy g c P α β (x, s)) ≤ _
    set F := variationEnergy g c P α β with hF
    obtain ⟨hj1, hj2⟩ := h.variationEnergy_jets hg hP α β (hJ hs) x
    have h0 : F (0, s) = 1 := by
      simpa [F, variationEnergy, variationPoint, variationVelocity, ← christoffelCLM_apply]
        using hunit s hs
    have he := (abs_le.1 (hx s hs).2).2
    rw [h0, hj1, hj2, show g (c s) (P s x) (deriv c s) = ℓ x a from hℓ x s hs] at he
    have hA : A₀ x s = A x s - m ^ 2 := by simp [hA₀, hm]; ring
    have hFle : F (x, s) ≤ (1 + m) ^ 2 + A₀ x s + η / (2 * T) * ‖x‖ ^ 2 := by
      rw [hA]
      nlinarith [he]
    have hF0 : 0 ≤ F (x, s) := by
      by_cases hv0 : variationVelocity g c P α β s x = 0
      · simp [F, variationEnergy, hv0]
      · exact (hg.pos _ (hx s hs).1.2 _ hv0).le
    have hsq : √(F (x, s)) ≤ (F (x, s) / (1 + m) + (1 + m)) / 2 := by
      rw [div_add' _ _ _ hμ0.ne', div_div, le_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt hF0, sq_nonneg (√(F (x, s)) - (1 + m))]
    refine hsq.trans ?_
    rw [div_add' _ _ _ hμ0.ne', div_div, div_le_iff₀ (by positivity)]
    have h5 : |m * A₀ x s| ≤ η / (2 * T) * ‖x‖ ^ 2 := by
      rw [abs_mul]
      calc |m| * |A₀ x s| ≤ η / (2 * T * (K + 1)) * (K * ‖x‖ ^ 2) :=
            mul_le_mul (hxμ.trans (min_le_right _ _)) (hK x s hs) (abs_nonneg _) (by positivity)
        _ = η / (2 * T) * ‖x‖ ^ 2 * (K / (K + 1)) := by field_simp
        _ ≤ η / (2 * T) * ‖x‖ ^ 2 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = _ := mul_one _
    have e2 : η / T = 2 * (η / (2 * T)) := by ring_nf
    rw [e2]
    have h0' : 0 ≤ η / (2 * T) * ‖x‖ ^ 2 := by positivity
    nlinarith [abs_le.1 h5, mul_le_mul_of_nonneg_left (abs_le.1 hm2).1 h0',
      mul_nonneg h0' hμ0.le]
  have hic : ContinuousOn (fun s => √(g (variationPoint g (c s) ((α + β * s) • P s x))
      (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s)
      (deriv (fun r => variationPoint g (c r) ((α + β * r) • P r x)) s))) (Icc a b) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have hd := (hsm.continuousOn_deriv_of_isOpen h.isOpen (by simp)).mono hJ
    exact ((hg.contDiffOn.continuousOn.comp (hsm.continuousOn.mono hJ)
      fun s hs => (hx s hs).1.2).clm_apply hd).clm_apply hd
  have hAc : ContinuousOn (fun s => A₀ x s) (Icc a b) :=
    (hA'c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨trivial, hs⟩).sub
      continuousOn_const
  have hint := intervalIntegral.integral_mono_on hab (hic.intervalIntegrable_of_Icc hab)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
      ((continuousOn_const.add (hAc.div_const 2)).add continuousOn_const)) hpw
  refine hint.trans ?_
  have hi1 : IntervalIntegrable (fun s => A₀ x s / 2) MeasureTheory.volume a b :=
    (hAc.div_const 2).intervalIntegrable_of_Icc hab
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi1) intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul, smul_eq_mul]
  refine add_le_add (add_le_add (le_of_eq (by simp [hm, ℓ])) (le_of_eq ?_)) ?_
  · congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    simp only [hA₀, A, hpp x s hs, ℓ]
    ring
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ hT0, hT]
    linarith

end Riemannian
