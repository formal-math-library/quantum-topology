/-
The curvature mass of a cutoff along a Ricci flow of surfaces.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Global.CompactSupport
import Canon.Lemmas.Riemannian.PositiveRicci.DerivCombination
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceIdentities

/-!
# The curvature in a cutoff

For a smooth function `φ` with compact support the area `A(t) = ∫ φ` along a Ricci flow of a
surface has `A' = -m` with `m = ∫ φ R`, and `m' = -∫ ⟨dφ, dR⟩`. Where `ΔR ≥ -R²`, as it is when
`R` grows with time, the Caccioppoli inequality bounds `∫ |dR|²` on the set where `φ` varies, so
`|m'|` is bounded by a bound for `R` there, the size of the cutoffs and the area of their support.
So the curvature at the last time is at most what the area at an earlier time allows.

* `Riemannian.Global.integral_sq_mul_gradInner_le`: the Caccioppoli inequality for `Δu ≥ -u²`.
* `Riemannian.Global.abs_integral_gradInner_le`: the resulting bound for `∫ ⟨dφ, du⟩`.
* `Riemannian.IsRicciFlowOn.hasDerivWithinAt_integral_mul`: `d/dt ∫ φ = -∫ φ R`.
* `Riemannian.IsRicciFlowOn.hasDerivWithinAt_integral_mul_scal`: `d/dt ∫ φ R = -∫ ⟨dφ, dR⟩` on a
  surface.
* `Riemannian.IsRicciFlowOn.mul_integral_mul_scal_le`: `τ m(t) ≤ A(t - τ) + L τ² / 2` when
  `|∫ ⟨dφ, dR⟩| ≤ L` between `t - τ` and `t`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

namespace Global

variable (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x))

/-- The inner product of the differentials of `ψ² u` and `u`. -/
theorem gradInner_sq_mul_left {ψ u : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    gradInner g (fun z => ψ z ^ 2 * u z) u x =
      2 * ψ x * u x * gradInner g ψ u x + ψ x ^ 2 * gradInner g u u x := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy := chartPt_mem (n := n) x
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ e.symm) (chartPt x) := fun hf =>
    Coord.differentiableAt_of_contDiffOn e.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ x) hf) hy
  have hl : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
  have hm := isMetricOn_chartG g x
  simp only [gradInner]
  have he : (fun z => ψ z ^ 2 * u z) ∘ e.symm =
      ((ψ ∘ e.symm) * (ψ ∘ e.symm)) * (u ∘ e.symm) := by
    funext z
    simp [pow_two]
  rw [he, Coord.gradInner_comm hm, Coord.gradInner_mul_right ((hd hψ).mul (hd hψ)) (hd hu),
    Coord.gradInner_mul_right (hd hψ) (hd hψ), Coord.gradInner_comm hm (ψ ∘ e.symm)]
  simp only [Pi.mul_apply, Function.comp_apply, hl]
  ring

/-- The pointwise Cauchy–Schwarz inequality for differentials, with a weight. -/
theorem abs_gradInner_le {a : ℝ} (ha : 0 < a) (f h : M → ℝ) (x : M) :
    |gradInner g f h x| ≤ a / 2 * gradInner g f f x + 1 / (2 * a) * gradInner g h h x := by
  have hm := isMetricOn_chartG g x
  have hy := chartPt_mem (n := n) x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hs := Coord.sq_gradInner_le hm hy (f ∘ e.symm) (h ∘ e.symm)
  have hp : 0 ≤ gradInner g f f x := Coord.gradInner_self_nonneg hm hy _
  have hq : 0 ≤ gradInner g h h x := Coord.gradInner_self_nonneg hm hy _
  have hsum : 0 ≤ a / 2 * gradInner g f f x + 1 / (2 * a) * gradInner g h h x := by positivity
  refine abs_le_of_sq_le_sq ?_ hsum
  calc gradInner g f h x ^ 2 ≤ gradInner g f f x * gradInner g h h x := hs
    _ = 4 * (a / 2 * gradInner g f f x) * (1 / (2 * a) * gradInner g h h x) := by field_simp; ring
    _ ≤ _ := four_mul_le_sq_add _ _

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Caccioppoli inequality**: if `u ≥ 0` and `Δu ≥ -u²` then
`∫ ψ² |du|² ≤ 4 ∫ u² |dψ|² + 2 ∫ ψ² u³` for every `ψ` with compact support. -/
theorem integral_sq_mul_gradInner_le {ψ u : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψc : HasCompactSupport ψ) (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 ≤ u x)
    (hlap : ∀ x, -u x ^ 2 ≤ lap g u x) :
    ∫ x, ψ x ^ 2 * gradInner g u u x ∂(Riemannian.volumeMeasure g) ≤
      4 * ∫ x, u x ^ 2 * gradInner g ψ ψ x ∂(Riemannian.volumeMeasure g) +
        2 * ∫ x, ψ x ^ 2 * u x ^ 3 ∂(Riemannian.volumeMeasure g) := by
  set μ := Riemannian.volumeMeasure g
  have hK : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hint : ∀ {F : M → ℝ}, Continuous F → (∀ x ∉ tsupport ψ, F x = 0) → Integrable F μ :=
    fun hF hF0 => integrable_of_hasCompactSupport g hF (HasCompactSupport.intro hψc hF0)
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => ψ z ^ 2 * u z := (hψ.pow 2).mul hu
  have hFc : HasCompactSupport fun z => ψ z ^ 2 * u z :=
    HasCompactSupport.intro hψc fun x hx => by simp [hK x hx]
  have hgreen := integral_mul_lap_of_hasCompactSupport g hF hFc hu
  have cψu := (contMDiff_gradInner g hψ hu).continuous
  have cuu := (contMDiff_gradInner g hu hu).continuous
  have cψψ := (contMDiff_gradInner g hψ hψ).continuous
  have cu := hu.continuous
  have cψ := hψ.continuous
  have cl := (contMDiff_lap g hu).continuous
  have z0 : ∀ x ∉ tsupport ψ, ∀ h : M → ℝ, gradInner g ψ h x = 0 := fun x hx h =>
    gradInner_eq_zero_of_notMem_tsupport g h hx
  simp only [gradInner_sq_mul_left g hψ hu] at hgreen
  rw [integral_add (f := fun x => 2 * ψ x * u x * gradInner g ψ u x)
    (g := fun x => ψ x ^ 2 * gradInner g u u x)
    (hint (((cψ.const_mul 2).mul cu).mul cψu) fun x hx => by simp [hK x hx])
    (hint ((cψ.pow 2).mul cuu) fun x hx => by simp [hK x hx])] at hgreen
  have h1 : -∫ x, ψ x ^ 2 * u x * lap g u x ∂μ ≤ ∫ x, ψ x ^ 2 * u x ^ 3 ∂μ := by
    rw [← integral_neg]
    refine integral_mono
      (hint (((cψ.pow 2).mul cu).mul cl).neg fun x hx => by simp [hK x hx])
      (hint ((cψ.pow 2).mul (cu.pow 3)) fun x hx => by simp [hK x hx]) fun x => ?_
    nlinarith [hlap x, mul_nonneg (sq_nonneg (ψ x)) (hu0 x)]
  have h2 : -∫ x, 2 * ψ x * u x * gradInner g ψ u x ∂μ ≤
      ∫ x, (1 / 2 * (ψ x ^ 2 * gradInner g u u x) + 2 * (u x ^ 2 * gradInner g ψ ψ x)) ∂μ := by
    rw [← integral_neg]
    refine integral_mono (hint (((cψ.const_mul 2).mul cu).mul cψu).neg fun x hx => by
        simp [hK x hx])
      (hint (((cψ.pow 2).mul cuu).const_mul _ |>.add (((cu.pow 2).mul cψψ).const_mul 2))
        fun x hx => by simp [hK x hx, z0 x hx]) fun x => ?_
    have hψψ : 0 ≤ gradInner g ψ ψ x :=
      Coord.gradInner_self_nonneg (isMetricOn_chartG g x) (chartPt_mem (n := n) x) _
    have huu : 0 ≤ gradInner g u u x :=
      Coord.gradInner_self_nonneg (isMetricOn_chartG g x) (chartPt_mem (n := n) x) _
    have hcs := Coord.sq_gradInner_le (isMetricOn_chartG g x) (chartPt_mem (n := n) x)
      (ψ ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    calc (-(2 * ψ x * u x * gradInner g ψ u x)) ^ 2
        = 4 * (ψ x ^ 2 * u x ^ 2) * gradInner g ψ u x ^ 2 := by ring
      _ ≤ 4 * (ψ x ^ 2 * u x ^ 2) * (gradInner g ψ ψ x * gradInner g u u x) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 4 * (1 / 2 * (ψ x ^ 2 * gradInner g u u x)) * (2 * (u x ^ 2 * gradInner g ψ ψ x)) := by
          ring
      _ ≤ _ := four_mul_le_sq_add _ _
  rw [integral_add (f := fun x => 1 / 2 * (ψ x ^ 2 * gradInner g u u x))
    (g := fun x => 2 * (u x ^ 2 * gradInner g ψ ψ x))
    (hint (((cψ.pow 2).mul cuu).const_mul _) fun x hx => by simp [hK x hx])
    (hint (((cu.pow 2).mul cψψ).const_mul 2) fun x hx => by simp [z0 x hx]),
    integral_const_mul, integral_const_mul] at h2
  linarith

/-- If `u ≥ 0`, `Δu ≥ -u²`, the cutoff `ψ` is `1` where `φ` varies, `|dφ|², |dψ|² ≤ D` and on a
compact set that carries `dφ` and `ψ` the function `u` is at most `B`, then
`|∫ ⟨dφ, du⟩| ≤ B (3 D + B)` times the volume of that set. -/
theorem abs_integral_gradInner_le {φ ψ u : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ x, 0 ≤ u x) (hlap : ∀ x, -u x ^ 2 ≤ lap g u x) {K : Set M} (hK : IsCompact K)
    (hφK : ∀ x ∉ K, ∀ f : M → ℝ, gradInner g φ f x = 0) (hψK : tsupport ψ ⊆ K) {B D : ℝ}
    (hB : 0 < B)
    (huB : ∀ x ∈ K, u x ≤ B) (hψ1 : ∀ x, gradInner g φ φ x = 0 ∨ ψ x = 1)
    (hψle : ∀ x, |ψ x| ≤ 1) (hφD : ∀ x, gradInner g φ φ x ≤ D)
    (hψD : ∀ x, gradInner g ψ ψ x ≤ D) :
    |∫ x, gradInner g φ u x ∂(Riemannian.volumeMeasure g)| ≤
      B * (3 * D + B) * (Riemannian.volumeMeasure g).real K := by
  set μ := Riemannian.volumeMeasure g
  have hψc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hψK
  have hnn : ∀ (f : M → ℝ) (x : M), 0 ≤ gradInner g f f x := fun f x =>
    Coord.gradInner_self_nonneg (isMetricOn_chartG g x) (chartPt_mem (n := n) x) _
  have hint : ∀ {F : M → ℝ}, Continuous F → (∀ x ∉ K, F x = 0) → Integrable F μ :=
    fun hF hF0 => integrable_of_hasCompactSupport g hF (HasCompactSupport.intro hK hF0)
  have hbound : ∀ {F : M → ℝ} {c : ℝ}, Continuous F → (∀ x ∈ K, F x ≤ c) → (∀ x ∉ K, F x = 0) →
      ∫ x, F x ∂μ ≤ c * μ.real K := fun {F c} hF hFc hF0 => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0]
    refine (setIntegral_mono_on ((hint hF hF0).integrableOn) ?_ hK.isClosed.measurableSet
      hFc).trans_eq (by simp [mul_comm])
    exact integrableOn_const (volumeMeasure_compact_lt_top g hK).ne
  have z0 : ∀ x ∉ K, ∀ h : M → ℝ, gradInner g φ h x = 0 ∧ gradInner g ψ h x = 0 := fun x hx h =>
    ⟨hφK x hx h,
      gradInner_eq_zero_of_notMem_tsupport g h fun h' => hx (hψK h')⟩
  have hψ0 : ∀ x ∉ K, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hψK h)
  have hψ2 : ∀ x, ψ x ^ 2 ≤ 1 := fun x => (sq_le_one_iff_abs_le_one _).2 (hψle x)
  have hu3 : ∀ x ∈ K, ψ x ^ 2 * u x ^ 3 ≤ B ^ 3 := fun x hx =>
    (mul_le_mul (hψ2 x) (pow_le_pow_left₀ (hu0 x) (huB x hx) 3) (pow_nonneg (hu0 x) 3)
      zero_le_one).trans_eq (one_mul _)
  have cφu := (contMDiff_gradInner g hφ hu).continuous
  have cφφ := (contMDiff_gradInner g hφ hφ).continuous
  have cuu := (contMDiff_gradInner g hu hu).continuous
  have cψψ := (contMDiff_gradInner g hψ hψ).continuous
  have cψ := hψ.continuous
  have cu := hu.continuous
  have h1 : |∫ x, gradInner g φ u x ∂μ| ≤
      ∫ x, (B / 2 * gradInner g φ φ x + 1 / (2 * B) * (ψ x ^ 2 * gradInner g u u x)) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hint cφu.abs fun x hx => by simp [(z0 x hx u).1])
      (hint ((cφφ.const_mul _).add (((cψ.pow 2).mul cuu).const_mul _)) fun x hx => by
        simp [(z0 x hx φ).1, hψ0 x hx]) fun x => ?_)
    rcases hψ1 x with h | h
    · have hs := Coord.sq_gradInner_le (isMetricOn_chartG g x) (chartPt_mem (n := n) x)
        (φ ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      change gradInner g φ u x ^ 2 ≤ gradInner g φ φ x * gradInner g u u x at hs
      rw [h, zero_mul] at hs
      rw [show gradInner g φ u x = 0 from pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm hs (sq_nonneg _)), abs_zero]
      have := hnn u x
      have := hnn φ x
      positivity
    · simpa [h] using abs_gradInner_le g hB φ u x
  rw [integral_add (f := fun x => B / 2 * gradInner g φ φ x)
    (g := fun x => 1 / (2 * B) * (ψ x ^ 2 * gradInner g u u x))
    (hint (cφφ.const_mul _) fun x hx => by simp [(z0 x hx φ).1])
    (hint (((cψ.pow 2).mul cuu).const_mul _) fun x hx => by simp [hψ0 x hx]),
    integral_const_mul, integral_const_mul] at h1
  have h2 := hbound cφφ (fun x _ => hφD x) fun x hx => (z0 x hx φ).1
  have h3 := hbound ((cu.pow 2).mul cψψ) (c := B ^ 2 * D)
    (fun x hx => mul_le_mul (pow_le_pow_left₀ (hu0 x) (huB x hx) 2) (hψD x) (hnn ψ x)
      (sq_nonneg B)) fun x hx => by simp [(z0 x hx ψ).2]
  have h4 := hbound ((cψ.pow 2).mul (cu.pow 3)) (c := B ^ 3) hu3
    fun x hx => by simp [hψ0 x hx]
  have h5 := integral_sq_mul_gradInner_le g hψ hψc hu hu0 hlap
  refine h1.trans ?_
  have hB2 : (0 : ℝ) ≤ B / 2 := by positivity
  have hB3 : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left h2 hB2) (mul_le_mul_of_nonneg_left
    (h5.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
      (mul_le_mul_of_nonneg_left h4 (by norm_num)))) hB3)).trans ?_
  have hV : 0 ≤ μ.real K := measureReal_nonneg
  have e : 1 / (2 * B) * (4 * (B ^ 2 * D * μ.real K) + 2 * (B ^ 3 * μ.real K)) =
      2 * B * D * μ.real K + B ^ 2 * μ.real K := by field_simp; ring
  rw [e]
  have hD : 0 ≤ D * μ.real K := by
    rcases isEmpty_or_nonempty M with h | ⟨⟨x⟩⟩
    · simp [Measure.real, eq_empty_of_isEmpty K]
    · exact mul_nonneg ((hnn φ x).trans (hφD x)) hV
  nlinarith

end Global

namespace IsRicciFlowOn

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ} {φ : M → ℝ}

/-- The volume weighted by a fixed function with compact support changes by `-∫ φ R`. -/
theorem hasDerivWithinAt_integral_mul (hg : IsRicciFlowOn g I)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => ∫ x, φ x ∂(Riemannian.volumeMeasure (g s)))
      (-∫ x, φ x * Global.scal (g t) x ∂(Riemannian.volumeMeasure (g t))) I t := by
  have h := Global.hasDerivWithinAt_integral_of_isCompact (F := fun _ => φ) (F' := fun _ _ => 0)
    hg (fun e he => (Global.contDiffOn_comp_symm he hφ).comp contDiffOn_snd fun p hp => hp.2)
    hφc.isCompact (fun _ _ x hx => image_eq_zero_of_notMem_tsupport hx) ht
    fun x => hasDerivWithinAt_const t I (φ x)
  refine h.congr_deriv ?_
  rw [← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The scalar curvature of a flow, read in a chart, is smooth in time and space. -/
theorem contDiffOn_scal_comp_symm (hg : IsRicciFlowOn g I)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Global.scal (g p.1) (e.symm p.2))
      (I ×ˢ e.target) :=
  (((hg.isFlowOn_chart he).isMetricFamilyOn hg.ordConnected hg.nontrivial).contDiffOn_scal).congr
    fun p hp => by rw [Global.scal_eq _ he (e.map_target hp.2), e.right_inv hp.2]

end IsRicciFlowOn

namespace IsRicciFlowOn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S => TangentSpace (𝓡 2) x)} {I : Set ℝ} {t : ℝ} {φ : S → ℝ}

/-- On a surface `∂R = ΔR + R²`. -/
theorem hasDerivWithinAt_scal_of_two (hg : IsRicciFlowOn g I) (ht : t ∈ I) (x : S) :
    HasDerivWithinAt (fun s => Global.scal (g s) x)
      (Global.lap (g t) (Global.scal (g t)) x + Global.scal (g t) x ^ 2) I t := by
  refine (hg.hasDerivWithinAt_scal ht x).congr_deriv ?_
  rw [Global.ricNormSq, Coord.tensorInner_ric_self_eq (Global.isMetricOn_chartG _ x)
    (Global.chartPt_mem x), Global.scal]
  ring

variable [MeasurableSpace S] [BorelSpace S] [T2Space S] [SigmaCompactSpace S]

/-- On a surface the curvature in a cutoff changes by `-∫ ⟨dφ, dR⟩`. -/
theorem hasDerivWithinAt_integral_mul_scal (hg : IsRicciFlowOn g I)
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => ∫ x, φ x * Global.scal (g s) x ∂(Riemannian.volumeMeasure (g s)))
      (-∫ x, Global.gradInner (g t) φ (Global.scal (g t)) x ∂(Riemannian.volumeMeasure (g t)))
      I t := by
  have h := Global.hasDerivWithinAt_integral_of_isCompact
    (F := fun s x => φ x * Global.scal (g s) x)
    (F' := fun s x => φ x * (Global.lap (g s) (Global.scal (g s)) x + Global.scal (g s) x ^ 2)) hg
    (fun e he => ((Global.contDiffOn_comp_symm he hφ).comp contDiffOn_snd fun p hp => hp.2).mul
      (hg.contDiffOn_scal_comp_symm he))
    hφc.isCompact (fun _ _ x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) ht
    fun x => (hg.hasDerivWithinAt_scal_of_two ht x).const_mul (φ x)
  refine h.congr_deriv ?_
  rw [← Global.integral_mul_lap_of_hasCompactSupport (g t) hφ hφc (Global.contMDiff_scal (g t))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- **The curvature at the last time against the area at an earlier one**: if
`|∫ ⟨dφ, dR⟩| ≤ L` at all times of `[a, b]` then
`(b - a) ∫ φ R ≤ ∫ φ dA_a - ∫ φ dA_b + L (b - a)² / 2`, the curvature taken at `b`. -/
theorem mul_integral_mul_scal_le {a b L : ℝ} (hg : IsRicciFlowOn g I) (hab : a ≤ b)
    (hI : Icc a b ⊆ I) (hφ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hL : ∀ s ∈ Icc a b,
      |∫ x, Global.gradInner (g s) φ (Global.scal (g s)) x ∂(Riemannian.volumeMeasure (g s))| ≤ L) :
    (b - a) * ∫ x, φ x * Global.scal (g b) x ∂(Riemannian.volumeMeasure (g b)) ≤
      (∫ x, φ x ∂(Riemannian.volumeMeasure (g a))) - (∫ x, φ x ∂(Riemannian.volumeMeasure (g b))) +
        L * (b - a) ^ 2 / 2 := by
  set A := fun s => ∫ x, φ x ∂(Riemannian.volumeMeasure (g s))
  set m := fun s => ∫ x, φ x * Global.scal (g s) x ∂(Riemannian.volumeMeasure (g s))
  have hA : ∀ s ∈ Icc a b, HasDerivWithinAt A (-m s) (Icc a b) s := fun s hs =>
    (hg.hasDerivWithinAt_integral_mul hφ hφc (hI hs)).mono hI
  have hm : ∀ s ∈ Icc a b, HasDerivWithinAt m
      (-∫ x, Global.gradInner (g s) φ (Global.scal (g s)) x ∂(Riemannian.volumeMeasure (g s)))
      (Icc a b) s := fun s hs => (hg.hasDerivWithinAt_integral_mul_scal hφ hφc (hI hs)).mono hI
  have hlow : ∀ s ∈ Icc a b, m b - L * (b - s) ≤ m s := fun s hs => by
    have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hm
      (fun u hu => by rw [Real.norm_eq_abs, abs_neg]; exact hL u hu) hs (right_mem_Icc.2 hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)] at this
    linarith [abs_le.1 this]
  set F := fun s => A s + (s - b) * m b + L * (s - b) ^ 2 / 2 with hFdef
  have hF : ∀ s ∈ Icc a b, HasDerivWithinAt F (-m s + m b + L * (s - b)) (Icc a b) s :=
    fun s hs => (((hA s hs).fun_add
      (((hasDerivWithinAt_id s _).sub_const b).mul_const (m b))).fun_add
      (((((hasDerivWithinAt_id s _).sub_const b).fun_pow 2).const_mul L).div_const 2)).congr_deriv
        (by simp only [id_eq]; push_cast; ring)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f := F) (f' := fun s => -m s + m b + L * (s - b))
    (fun s hs => (hF s hs).continuousWithinAt)
    (fun s hs => (hF s (interior_subset hs)).mono interior_subset)
    fun s hs => by linarith [hlow s (interior_subset hs)]
  have h := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [hFdef, sub_self, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div] at h
  change (b - a) * m b ≤ A a - A b + L * (b - a) ^ 2 / 2
  linarith [sq_abs (a - b), show (a - b) ^ 2 = (b - a) ^ 2 by ring]

end IsRicciFlowOn

end Riemannian
