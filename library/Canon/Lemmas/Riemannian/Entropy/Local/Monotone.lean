/-
Perelman's entropy weighted by a solution of the heat equation.
-/
import Canon.Lemmas.Riemannian.Entropy.Monotone
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy
import Canon.Lemmas.Riemannian.Entropy.Local.HeatEquation

/-!
# The localised entropy

If `u > 0` solves the conjugate heat equation along a Ricci flow and `h ≥ 0` the heat equation,
then `∫ u h` is constant and `∫ v h` is non-decreasing, `v` Perelman's function of `u`. For
`h = η²` the second integral is the entropy of `√u η` up to `∫ (4τ |dη|² + negMulLog η²) u`, so
a lower bound of the entropy of functions supported in a ball passes to later times on the region
that heat from the ball reaches.

* `Riemannian.Global.localEntropy_le`: the two facts.
* `Riemannian.Global.integral_entropyV_mul_sq`: the identity.
* `Riemannian.Global.integral_entropyV_mul_le`: the upper bound by the entropy of `u h`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Parabolic (IsSolutionOnManifold)

namespace Riemannian

/-- The squared differential of `w η`. -/
theorem Coord.gradInner_mul_self {n : ℕ}
    {g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {U : Set (Coord.Space n)}
    (hg : IsMetricOn g U) {w η : Coord.Space n → ℝ} {y : Coord.Space n}
    (hw : DifferentiableAt ℝ w y) (hη : DifferentiableAt ℝ η y) :
    Coord.gradInner g (fun z => w z * η z) (fun z => w z * η z) y =
      η y ^ 2 * Coord.gradInner g w w y + 2 * (w y * η y) * Coord.gradInner g w η y +
        w y ^ 2 * Coord.gradInner g η η y := by
  rw [show 2 * (w y * η y) * Coord.gradInner g w η y =
    w y * η y * Coord.gradInner g w η y + w y * η y * Coord.gradInner g η w y by
    rw [Coord.gradInner_comm hg η w]; ring]
  simp only [Coord.gradInner, Coord.pd_mul hw hη, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The inner product of differentials is symmetric. -/
theorem gradInner_comm (f k : M → ℝ) (x : M) : gradInner g f k x = gradInner g k f x :=
  Coord.gradInner_comm (isMetricOn_chartG g x) _ _ _

/-- The entropy integrand of `√u η`. -/
theorem entropySqDensity_sqrt_mul {u η : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (τ : ℝ) (x : M) :
    entropySqDensity g τ (fun z => √(u z) * η z) x =
      entropyDensity g τ u x * η x ^ 2 + 2 * τ * gradInner g (fun z => η z ^ 2) u x +
        (4 * τ * gradInner g η η x + Real.negMulLog (η x ^ 2)) * u x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hcx : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ c.symm) (chartPt x) := fun hf =>
    Coord.differentiableAt_of_contDiffOn c.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ x) hf) hy
  have hwd := hd (contMDiff_sqrt hu hpos)
  have hux : (u ∘ c.symm) (chartPt x) = u x := by rw [Function.comp_apply, hcx]
  have hηx : (η ∘ c.symm) (chartPt x) = η x := by rw [Function.comp_apply, hcx]
  have hgm := isMetricOn_chartG g x
  have h1 : gradInner g (fun z => √(u z) * η z) (fun z => √(u z) * η z) x =
      η x ^ 2 * gradInner g (fun z => √(u z)) (fun z => √(u z)) x +
        2 * (√(u x) * η x) * gradInner g (fun z => √(u z)) η x + u x * gradInner g η η x := by
    have h := Coord.gradInner_mul_self hgm hwd (hd hη)
    simp only [Function.comp_apply, hcx, Real.sq_sqrt (hpos x).le] at h
    exact h
  have h2 : gradInner g (fun z => √(u z)) η x = 1 / (2 * √(u x)) * gradInner g u η x := by
    have := Coord.gradInner_comp_left (g := chartG g x) (h := η ∘ c.symm) (hd hu)
      (φ := fun s => √s) (hux.symm ▸ Real.hasDerivAt_sqrt (hpos x).ne' :
        HasDerivAt (fun s => √s) (1 / (2 * √(u x))) ((u ∘ c.symm) (chartPt x)))
    exact this
  have h3 : gradInner g (fun z => η z ^ 2) u x = 2 * η x * gradInner g η u x := by
    have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * η x) ((η ∘ c.symm) (chartPt x)) := by
      rw [hηx]
      simpa using hasDerivAt_pow 2 (η x)
    exact (Coord.gradInner_comp_left (g := chartG g x) (h := u ∘ c.symm) (φ := fun s : ℝ => s ^ 2)
      (hd hη) hp :)
  simp only [entropySqDensity, entropyDensity, mul_pow, Real.sq_sqrt (hpos x).le,
    Real.negMulLog_mul, gradInner_self_div_eq g hu hpos x, h3, h1, h2, gradInner_comm g η u]
  have hs : √(u x) ≠ 0 := (Real.sqrt_pos.2 (hpos x)).ne'
  rw [Real.negMulLog, Real.negMulLog]
  field_simp
  ring

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Green's formula, symmetrised. -/
theorem integral_mul_lap_comm {f k : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) :
    ∫ x, f x * lap g k x ∂(Riemannian.volumeMeasure g) =
      ∫ x, k x * lap g f x ∂(Riemannian.volumeMeasure g) := by
  rw [integral_mul_lap g hf hk, integral_mul_lap g hk hf]
  simp only [gradInner_comm g f k]

/-- **The weighted integral of Perelman's function** at the weight `η²`. -/
theorem integral_entropyV_mul_sq {u η : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (hη : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (τ : ℝ) :
    ∫ x, entropyV g τ u x * η x ^ 2 ∂(Riemannian.volumeMeasure g) =
      entropySq g τ (fun z => √(u z) * η z) -
        ∫ x, (4 * τ * gradInner g η η x + Real.negMulLog (η x ^ 2)) * u x
          ∂(Riemannian.volumeMeasure g) := by
  have hη2 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => η x ^ 2 := hη.pow 2
  have hi1 := integrable_of_continuous g (f := fun x => entropyDensity g τ u x * η x ^ 2)
    ((contMDiff_entropyDensity g hu hpos).continuous.mul hη2.continuous)
  have hi2 := integrable_of_continuous g (f := fun x => η x ^ 2 * lap g u x)
    (hη2.continuous.mul (contMDiff_lap g hu).continuous)
  have hi3 := integrable_of_continuous g (f := fun x => gradInner g (fun z => η z ^ 2) u x)
    (contMDiff_gradInner g hη2 hu).continuous
  have hi4 := integrable_of_continuous g
    (f := fun x => (4 * τ * gradInner g η η x + Real.negMulLog (η x ^ 2)) * u x)
    (((continuous_const.mul (contMDiff_gradInner g hη hη).continuous).add
      (Real.continuous_negMulLog.comp hη2.continuous)).mul hu.continuous)
  have hG := integral_mul_lap g hη2 hu
  calc ∫ x, entropyV g τ u x * η x ^ 2 ∂(Riemannian.volumeMeasure g)
      = ∫ x, (entropyDensity g τ u x * η x ^ 2 - 2 * τ * (η x ^ 2 * lap g u x))
          ∂(Riemannian.volumeMeasure g) :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only [entropyV]; ring)
    _ = ∫ x, (entropyDensity g τ u x * η x ^ 2 + 2 * τ * gradInner g (fun z => η z ^ 2) u x)
          ∂(Riemannian.volumeMeasure g) := by
        rw [integral_sub hi1 (hi2.const_mul _), integral_add hi1 (hi3.const_mul _),
          integral_const_mul, integral_const_mul, hG]
        ring
    _ = ∫ x, (entropySqDensity g τ (fun z => √(u z) * η z) x -
          (4 * τ * gradInner g η η x + Real.negMulLog (η x ^ 2)) * u x)
          ∂(Riemannian.volumeMeasure g) :=
        integral_congr_ae (Eventually.of_forall fun x => by
          show _ = entropySqDensity g τ (fun z => √(u z) * η z) x - _
          rw [entropySqDensity_sqrt_mul g hu hpos hη τ x]
          ring)
    _ = _ := integral_sub (integrable_entropySqDensity g τ ((contMDiff_sqrt hu hpos).mul hη)) hi4

/-- For `0 < h ≤ 1` the weighted integral is at most the entropy of `u h`. -/
theorem integral_entropyV_mul_le {u h : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x) (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hh0 : ∀ x, 0 < h x)
    (hh1 : ∀ x, h x ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ x, entropyV g τ u x * h x ∂(Riemannian.volumeMeasure g) ≤
      entropy g τ (fun z => u z * h z) := by
  have hsq : ∀ x, √(h x) ^ 2 = h x := fun x => Real.sq_sqrt (hh0 x).le
  have hid := integral_entropyV_mul_sq g hu hpos (contMDiff_sqrt hh hh0) τ
  simp only [hsq] at hid
  rw [hid, ← entropySq_sqrt g τ (u := fun z => u z * h z) (hu.mul hh)
      fun x => mul_pos (hpos x) (hh0 x),
    show (fun z => √(u z * h z)) = fun z => √(u z) * √(h z) from
      funext fun z => Real.sqrt_mul (hpos z).le _]
  refine sub_le_self _ (integral_nonneg fun x => mul_nonneg (add_nonneg
    (mul_nonneg (by linarith) (gradInner_self_nonneg g _ x)) ?_) (hpos x).le)
  exact Real.negMulLog_nonneg (hh0 x).le (hh1 x)

variable {g}
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T a : ℝ} {u h : ℝ → M → ℝ}

/-- **The localised entropy increases.** For `u > 0` solving the conjugate heat equation and
`h ≥ 0` the heat equation, `∫ u h` is constant and `∫ v h` is non-decreasing. -/
theorem localEntropy_le (hT : 0 ≤ T) (hG : IsRicciFlowOn G (Icc 0 T))
    (hu : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 (e.symm p.2)) (Icc 0 T ×ˢ e.target))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < u t x)
    (heq : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => u s x)
      (-lap (G t) (u t) x + scal (G t) x * u t x) (Icc 0 T) t)
    (hh : IsSolutionOnManifold n (fun s => lap (G s)) 0 T h) (hnn : ∀ x, 0 ≤ h 0 x) (ha : T < a) :
    ∫ x, u 0 x * h 0 x ∂(Riemannian.volumeMeasure (G 0)) =
        ∫ x, u T x * h T x ∂(Riemannian.volumeMeasure (G T)) ∧
      ∫ x, entropyV (G 0) a (u 0) x * h 0 x ∂(Riemannian.volumeMeasure (G 0)) ≤
        ∫ x, entropyV (G T) (a - T) (u T) x * h T x ∂(Riemannian.volumeMeasure (G T)) := by
  have haI : ∀ t ∈ Icc 0 T, t < a := fun t ht => ht.2.trans_lt ha
  have hus := fun s (hs : s ∈ Icc 0 T) => contMDiff_of_jointly hu hs
  have hhs := fun s (hs : s ∈ Icc 0 T) => hh.contMDiff hs
  constructor
  · have hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt
        (fun s => ∫ x, u s x * h s x ∂(Riemannian.volumeMeasure (G s))) 0 (Icc 0 T) t :=
      fun t ht => by
      refine (hasDerivWithinAt_integral hG (F := fun s x => u s x * h s x)
        (fun e he => (hu e he).mul (hh.contDiffOn e he)) ht
        (F' := fun s x => (-lap (G s) (u s) x + scal (G s) x * u s x) * h s x +
          u s x * lap (G s) (h s) x)
        fun x => (heq t ht x).fun_mul (hh.equation t ht x)).congr_deriv ?_
      have hi1 := integrable_of_continuous (G t) (f := fun x => u t x * lap (G t) (h t) x)
        ((hus t ht).continuous.mul (contMDiff_lap _ (hhs t ht)).continuous)
      have hi2 := integrable_of_continuous (G t) (f := fun x => h t x * lap (G t) (u t) x)
        ((hhs t ht).continuous.mul (contMDiff_lap _ (hus t ht)).continuous)
      calc ∫ x, ((-lap (G t) (u t) x + scal (G t) x * u t x) * h t x +
            u t x * lap (G t) (h t) x - scal (G t) x * (u t x * h t x))
              ∂(Riemannian.volumeMeasure (G t))
          = ∫ x, (u t x * lap (G t) (h t) x - h t x * lap (G t) (u t) x)
              ∂(Riemannian.volumeMeasure (G t)) :=
            integral_congr_ae (Eventually.of_forall fun x => by ring)
        _ = 0 := by
            rw [integral_sub hi1 hi2, integral_mul_lap_comm (G t) (hus t ht) (hhs t ht), sub_self]
    exact (constant_of_has_deriv_right_zero (fun t ht => (hm t ht).continuousWithinAt)
      (fun t ht => ((hm t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))) T (right_mem_Icc.2 hT)).symm
  · choose! N hN hV using fun t (ht : t ∈ Icc 0 T) (x : M) =>
      exists_hasDerivWithinAt_entropyV (a := a) hG hu hpos haI heq ht x
    set V : ℝ → M → ℝ := fun s => entropyV (G s) (a - s) (u s)
    have hVs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) => V p.1 (e.symm p.2)) (Icc 0 T ×ˢ e.target) :=
      fun e he => contDiffOn_entropyV_time hG hu hpos haI he
    set D : ℝ → M → ℝ := fun s x =>
      (N s x - lap (G s) (V s) x + scal (G s) x * V s x) * h s x + V s x * lap (G s) (h s) x
    have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt
        (fun s => ∫ x, V s x * h s x ∂(Riemannian.volumeMeasure (G s)))
        (∫ x, (D t x - scal (G t) x * (V t x * h t x)) ∂(Riemannian.volumeMeasure (G t)))
        (Icc 0 T) t := fun t ht =>
      hasDerivWithinAt_integral hG (F := fun s x => V s x * h s x)
        (fun e he => (hVs e he).mul (hh.contDiffOn e he)) ht
        fun x => (hV t ht x).fun_mul (hh.equation t ht x)
    have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => by
        have ht' := interior_subset ht
        have hVt := contMDiff_of_jointly hVs ht'
        have hi1 := integrable_of_continuous (G t) (f := fun x => V t x * lap (G t) (h t) x)
          (hVt.continuous.mul (contMDiff_lap _ (hhs t ht')).continuous)
        have hi2 := integrable_of_continuous (G t) (f := fun x => h t x * lap (G t) (V t) x)
          ((hhs t ht').continuous.mul (contMDiff_lap _ hVt).continuous)
        set μ := Riemannian.volumeMeasure (G t)
        by_cases hi : Integrable (fun x => D t x - scal (G t) x * (V t x * h t x)) μ
        · have hle := integral_mono (hi1.sub hi2) hi fun x => by
            show V t x * lap (G t) (h t) x - h t x * lap (G t) (V t) x ≤
              D t x - scal (G t) x * (V t x * h t x)
            simp only [D]
            linarith [mul_nonneg (hN t ht' x) (le_of_le_heat hh hnn ht' x)]
          rwa [integral_sub' hi1 hi2, integral_mul_lap_comm (G t) hVt (hhs t ht'), sub_self] at hle
        · exact (integral_undef hi).ge
    have := hmon (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    simpa only [V, sub_zero] using this

end Global

end Riemannian
