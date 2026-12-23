/-
A logarithmic Sobolev bound on a parametrised region.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Port.Manifold.Interior.Inverse
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Surgery.Entropy.Comparable
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm

/-!
# The local logarithmic Sobolev bound

A ball of fixed radius in `ℝⁿ` sits, by one chart, in the round sphere.  So a region of a closed
manifold with an injective parametrisation by that ball in which the metric lies between half and
twice the Euclidean one is comparable with an open set of the sphere, with fixed constants.

* `Riemannian.Surgery.exists_parametrisation_sphere`: the model in the sphere.
* `Riemannian.Surgery.exists_comparable_of_parametrisations`: the comparison.
* `Riemannian.Surgery.exists_le_entropySq_of_parametrisation`: the functions supported in such a
  region have entropy bounded below by their mass alone.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter Function
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian.Surgery

open Coord (Space)

variable {n : ℕ}

local instance (n : ℕ) : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- An injective smooth map of an open set with bijective differentials is a partial
homeomorphism, smooth both ways. -/
private theorem exists_diffeomorphOn {N : Type*} [TopologicalSpace N] [ChartedSpace (Space n) N]
    [IsManifold (𝓡 n) ∞ N] {f : Space n → N} {U : Set (Space n)} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ f U) (hinj : InjOn f U)
    (hd : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    ∃ L : OpenPartialHomeomorph (Space n) N, L.source = U ∧ L.target = f '' U ∧ ⇑L = f ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ L L.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ L.symm L.target :=
  Manifold.exists_openPartialHomeomorph_of_injOn hU hinj fun x hx =>
    Port.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hU.mem_nhds hx) hf (hd x hx)

/-- A map whose pulled back form is bounded below has bijective differential. -/
theorem bijective_mfderiv_of_le_comapForm {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N]
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x))
    (f : Space n → N) (y : Space n) {c : ℝ} (hc : 0 < c)
    (hle : ∀ v : Space n, c * ‖v‖ ^ 2 ≤ comapForm f h y v v) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f y) := by
  set D : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) f y
  have hi : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : c * ‖v‖ ^ 2 ≤ h.inner (f y) (D v) (D v) := hle v
    have h0 : h.inner (f y) (D v) (D v) = 0 := by
      rw [hv]
      exact map_zero (h.inner (f y) (0 : Space n))
    have h2 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h2 (sq_nonneg _)))
  exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩

/-- The affine map of a ball of radius `ρ` onto one of radius `a`. -/
private theorem exists_affine_ball {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (c : Space n) :
    ∃ A : Space n → Space n, MapsTo A (Metric.ball 0 ρ) (Metric.closedBall c a) ∧
      ContDiff ℝ ∞ A ∧ (∀ y v, fderiv ℝ A y v = (a / ρ) • v) ∧ Injective A := by
  have hk : 0 < a / ρ := div_pos ha hρ
  refine ⟨fun y => c + (a / ρ) • y, fun y hy => ?_, ?_, fun y v => ?_, fun y z h => ?_⟩
  · rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk]
    rw [mem_ball_zero_iff] at hy
    calc a / ρ * ‖y‖ ≤ a / ρ * ρ := mul_le_mul_of_nonneg_left hy.le hk.le
      _ = a := div_mul_cancel₀ a hρ.ne'
  · exact contDiff_const.add (contDiff_id.const_smul _)
  · have h : HasFDerivAt (fun y : Space n => c + (a / ρ) • y)
        ((a / ρ) • ContinuousLinearMap.id ℝ (Space n)) y :=
      ((hasFDerivAt_id y).const_smul (a / ρ)).const_add c
    rw [h.fderiv]
    rfl
  · exact smul_right_injective (Space n) hk.ne' (add_left_cancel h)

/-- A chart inverse composed with a smooth map into the chart's target is smooth. -/
private theorem contMDiffOn_symm_comp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N] {e : OpenPartialHomeomorph N (Space n)}
    (he : e ∈ atlas (Space n) N) {A : Space n → Space n} (hA : ContDiff ℝ ∞ A) {s : Set (Space n)}
    (hs : MapsTo A s e.target) : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => e.symm (A y)) s :=
  (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
    hA.contMDiff.contMDiffOn hs

/-- A form bounded on unit vectors, on scaled vectors. -/
private theorem form_bounds {k b B : ℝ} (hk : 0 < k) {v : Space n}
    (Q : Space n →L[ℝ] Space n →L[ℝ] ℝ) (h1 : b * ‖k • v‖ ^ 2 ≤ Q (k • v) (k • v))
    (hQ : ‖Q‖ ≤ B) :
    b * k ^ 2 * ‖v‖ ^ 2 ≤ Q (k • v) (k • v) ∧ Q (k • v) (k • v) ≤ B * k ^ 2 * ‖v‖ ^ 2 := by
  have h2 := (le_abs_self _).trans (Q.le_opNorm₂ (k • v) (k • v))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ
    (norm_nonneg (k • v))) (norm_nonneg (k • v))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk] at h1 h2 h3
  rw [mul_pow] at h1
  exact ⟨by linarith, by linarith⟩

/-- The round sphere has a parametrisation by the ball of any radius in which its metric is
comparable with the Euclidean one. -/
theorem exists_parametrisation_sphere (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (b B : ℝ) (P : Space n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 < b ∧ 0 ≤ B ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ P (Metric.ball 0 ρ) ∧
      InjOn P (Metric.ball 0 ρ) ∧ ∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ v : Space n,
        b * ‖v‖ ^ 2 ≤ comapForm P (sphereRoundMetric n) y v v ∧
          comapForm P (sphereRoundMetric n) y v v ≤ B * ‖v‖ ^ 2 := by
  obtain ⟨p₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set e := chartAt (Space n) p₀ with he_def
  have he := chart_mem_atlas (Space n) p₀
  obtain ⟨a, ha, hat⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (e.map_source (mem_chart_source _ p₀)))
  set k := a / ρ with hk_def
  have hk : 0 < k := div_pos ha hρ
  have hm := isMetricOn_chartMetric (sphereRoundMetric n) he
  have hK : IsCompact (Metric.closedBall (e p₀) a) := isCompact_closedBall _ _
  have hGc := hm.contDiffOn.continuousOn.mono hat
  obtain ⟨b, hb, hlo⟩ := Width.exists_pos_forall_mul_sq_le hK hGc fun z hz v hv =>
    hm.pos z (hat hz) v hv
  obtain ⟨B, hB0, hB⟩ := Width.exists_forall_norm_le hK hGc
  obtain ⟨A, hA, hAc, hAd, hAi⟩ := exists_affine_ball hρ ha (e p₀)
  have hP : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun y => e.symm (A y)) (Metric.ball 0 ρ) :=
    contMDiffOn_symm_comp he hAc fun y hy => hat (hA hy)
  refine ⟨b * k ^ 2, B * k ^ 2, fun y => e.symm (A y), by positivity, by positivity, hP,
    fun y hy z hz h => hAi (e.symm.injOn (hat (hA hy)) (hat (hA hz)) h), fun y hy v => ?_⟩
  have hyt := hat (hA hy)
  rw [(contDiffAt_chart_comp Metric.isOpen_ball hP hy he (e.map_target hyt)).2 v v]
  have hev : (e ∘ fun y => e.symm (A y)) =ᶠ[𝓝 y] A := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using e.right_inv (hat (hA hz))
  rw [hev.fderiv_eq, hAd, e.right_inv hyt]
  exact form_bounds hk (chartMetric (sphereRoundMetric n).inner e (A y))
    (hlo _ (hA hy) (k • v)) (hB _ (hA hy))

/-- Two parametrisations by one ball, the first with metric between half and twice the Euclidean
one, the second with metric comparable with it, give comparable open sets. -/
theorem exists_comparable_of_parametrisations {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N]
    [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x)}
    {ρ b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) {ψ : Space n → M} {P : Space n → N}
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball 0 ρ)) (hinj : InjOn ψ (Metric.ball 0 ρ))
    (hell : ∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ v : Space n,
      ‖v‖ ^ 2 ≤ 2 * comapForm ψ g y v v ∧ comapForm ψ g y v v ≤ 2 * ‖v‖ ^ 2)
    (hP : ContMDiffOn (𝓡 n) (𝓡 n) ∞ P (Metric.ball 0 ρ)) (hPinj : InjOn P (Metric.ball 0 ρ))
    (hPform : ∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ v : Space n,
      b * ‖v‖ ^ 2 ≤ comapForm P h y v v ∧ comapForm P h y v v ≤ B * ‖v‖ ^ 2) :
    ∃ Φ : OpenPartialHomeomorph M N, ψ '' Metric.ball 0 ρ ⊆ Φ.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, ∀ v, b / 2 * g.inner x v v ≤ Global.comapForm h Φ x v v) ∧
      ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ 2 * B * g.inner x v v := by
  have hψd : ∀ y ∈ Metric.ball (0 : Space n) ρ, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) ψ y) :=
    fun y hy => bijective_mfderiv_of_le_comapForm g ψ y (c := 1 / 2) (by norm_num)
      fun v => by linarith [(hell y hy v).1]
  have hPd : ∀ y ∈ Metric.ball (0 : Space n) ρ, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) P y) :=
    fun y hy => bijective_mfderiv_of_le_comapForm h P y hb fun v => (hPform y hy v).1
  obtain ⟨L, hLs, hLt, hLf, hL, hL'⟩ := exists_diffeomorphOn Metric.isOpen_ball hψ hinj hψd
  obtain ⟨Q, hQs, -, hQf, hQ, hQ'⟩ := exists_diffeomorphOn Metric.isOpen_ball hP hPinj hPd
  set Φ := L.symm.trans Q
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := by
    exact hQ.comp (hL'.mono fun x hx => hx.1) fun x hx => hx.2
  have hsm' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target := by
    exact hL.comp (hQ'.mono fun x hx => hx.1) fun x hx => hx.2
  have hsrc : ψ '' Metric.ball 0 ρ ⊆ Φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hLt ▸ mem_image_of_mem ψ hy, ?_⟩
    show L.symm (ψ y) ∈ Q.source
    rw [← hLf, L.left_inv (hLs.symm ▸ hy), hQs]
    exact hy
  have key : ∀ x ∈ Φ.source, ∀ v : TangentSpace (𝓡 n) x,
      b / 2 * g.inner x v v ≤ Global.comapForm h Φ x v v ∧
        Global.comapForm h Φ x v v ≤ 2 * B * g.inner x v v := by
    intro x hx v
    obtain ⟨y, hy, rfl⟩ : x ∈ ψ '' Metric.ball 0 ρ := hLt ▸ hx.1
    obtain ⟨w, rfl⟩ := (hψd y hy).2 v
    have hev : (fun z => Φ (ψ z)) =ᶠ[𝓝 y] P := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      show Q (L.symm (ψ z)) = P z
      rw [← hLf, L.left_inv (hLs.symm ▸ hz), hQf]
    have hchain := mfderiv_comp y ((hsm.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)) ((hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
    have e1 : comapForm P h y w w = comapForm (fun z => Φ (ψ z)) h y w w := by
      have he0 : Φ (ψ y) = P y := hev.self_of_nhds
      simp only [comapForm, hev.mfderiv_eq]
      rw [he0]
    have e2 : comapForm (fun z => Φ (ψ z)) h y w w =
        Global.comapForm h Φ (ψ y) (mfderiv (𝓡 n) (𝓡 n) ψ y w)
          (mfderiv (𝓡 n) (𝓡 n) ψ y w) := by
      simp only [Function.comp_def] at hchain
      simp only [comapForm, hchain]
      rfl
    have hg : g.inner (ψ y) (mfderiv (𝓡 n) (𝓡 n) ψ y w) (mfderiv (𝓡 n) (𝓡 n) ψ y w) =
        comapForm ψ g y w w := rfl
    rw [← e2, ← e1, hg]
    obtain ⟨h1, h2⟩ := hell y hy w
    obtain ⟨h3, h4⟩ := hPform y hy w
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h2 hb.le],
      by nlinarith [mul_le_mul_of_nonneg_left h1 hB]⟩
  exact ⟨Φ, hsrc, hsm, hsm', fun x hx v => (key x hx v).1, fun x hx v => (key x hx v).2⟩

/-- **The local logarithmic Sobolev bound.** The functions supported in an injectively
parametrised ball of a fixed radius with metric between half and twice the Euclidean one and
scalar curvature at least `-R₀` have entropy at least `-C m + negMulLog m`, `m` their mass. -/
theorem exists_le_entropySq_of_parametrisation (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (τmax R₀ : ℝ) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (ψ : Space n → M), ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball 0 ρ) →
      InjOn ψ (Metric.ball 0 ρ) →
      (∀ y ∈ Metric.ball (0 : Space n) ρ, ∀ v : Space n, ‖v‖ ^ 2 ≤ 2 * comapForm ψ g y v v ∧
        comapForm ψ g y v v ≤ 2 * ‖v‖ ^ 2) →
      ∀ τ ∈ Ioc 0 τmax, ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
        tsupport w ⊆ ψ '' Metric.ball 0 ρ → (∀ x, w x ≠ 0 → -R₀ ≤ Global.scal g x) →
        -C * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
          Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
            Global.entropySq g τ w := by
  obtain ⟨b, B, P, hb, hB, hP, hPinj, hPform⟩ := exists_parametrisation_sphere n hρ
  let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := borel _
  have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨rfl⟩
  obtain ⟨C, hC⟩ := exists_le_entropySq_of_comparable.{u} (sphereRoundMetric n) hn (half_pos hb)
    (mul_nonneg two_pos.le hB) τmax R₀
  refine ⟨C, fun M _ _ _ _ _ _ _ g ψ hψ hinj hell τ hτ w hw hsupp hR => ?_⟩
  obtain ⟨Φ, hsrc, hs, hs', hlo, hhi⟩ :=
    exists_comparable_of_parametrisations hb hB hψ hinj hell hP hPinj hPform
  exact hC M g Φ hs hs' hlo hhi τ hτ w hw (hsupp.trans hsrc) hR

end Riemannian.Surgery
