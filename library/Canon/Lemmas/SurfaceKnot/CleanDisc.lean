/-
Small discs across a member of a family meet it only at their centre.
-/
import Canon.Lemmas.SurfaceKnot.Sheet
import Canon.Lemmas.SurfaceKnot.FourCross
import Canon.Lemmas.SurfaceKnot.Colouring

/-!
# Small normal discs

A disc spanned by a vector `u` and its meridian partner meets the surface only at its centre when
it is small, uniformly in the time and in `u`.

## Main definitions

* `SurfaceKnot.Family.IsClean`: the disc of a radius meets the surface only at its centre.

## Main results

* `SurfaceKnot.Family.eventually_isClean`: small discs are clean, uniformly nearby.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Asymptotics

namespace SurfaceKnot

/-- Near a point at which a map has an injective strict derivative the map is injective. -/
theorem eventually_eq_of_eq_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f L x) (hL : Function.Injective L) :
    ∀ᶠ p : E × E in 𝓝 (x, x), f p.1 = f p.2 → p.1 = p.2 := by
  obtain ⟨K, hK, hKL⟩ := (L : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have h := hasStrictFDerivAt_iff_isLittleO.1 hf |>.def (c := 1 / (2 * (K : ℝ))) (by positivity)
  filter_upwards [h] with p hp heq
  rw [heq, sub_self, zero_sub, norm_neg] at hp
  have h1 := hKL.le_mul_norm (map_zero _) (p.1 - p.2)
  simp only [ContinuousLinearMap.coe_coe] at h1
  have h2 : (K : ℝ) * ‖L (p.1 - p.2)‖ ≤ (K : ℝ) * (1 / (2 * (K : ℝ)) * ‖p.1 - p.2‖) :=
    mul_le_mul_of_nonneg_left hp hK'.le
  rw [← mul_assoc, show (K : ℝ) * (1 / (2 * (K : ℝ))) = 1 / 2 by field_simp] at h2
  have : ‖p.1 - p.2‖ ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The disc of radius `ε` spanned by `u` and its meridian partner meets the surface only at its
centre. -/
def IsClean (t : ℝ) (a : M) (u : E4) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ p q : ℝ, 0 < p ^ 2 + q ^ 2 → p ^ 2 + q ^ 2 ≤ ε ^ 2 →
    e.toFun t a + (p • u + q • e.meridianPartner t a u) ∉ e.surface t

/-- The vectors in which meridians may be taken. -/
def IsTransverse (t : ℝ) (a : M) (u : E4) : Prop :=
  LinearIndependent ℝ ![A.tangent (e.toFun t) a 0, A.tangent (e.toFun t) a 1, u]

/-- The tangent vectors are partial derivatives in the chart. -/
theorem tangent_eq (t : ℝ) (a : M) (i : Fin 2) :
    A.tangent (e.toFun t) a i =
      fderiv ℝ (e.chartMap a) (t, A.chart a a) (0, EuclideanSpace.single i 1) := by
  have := (((e.contDiffAt_chartMap (p := (t, A.chart a a))
    ((A.chart a).map_source (A.mem_source a))).differentiableAt (by simp)).hasFDerivAt.comp
      (A.chart a a) ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).fderiv
  exact congrArg (fun L : E2 →L[ℝ] E4 => L (EuclideanSpace.single i 1)) this

/-- The tangent vectors depend continuously on the time. -/
theorem continuous_tangent (a : M) (i : Fin 2) :
    Continuous fun t => A.tangent (e.toFun t) a i := by
  have hx : A.chart a a ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  simp only [tangent_eq]
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (((e.contDiffAt_chartMap (p := (t, A.chart a a)) hx).continuousAt_fderiv (by simp)).comp
    (f := fun t : ℝ => (t, A.chart a a)) (by fun_prop)).clm_apply continuousAt_const

/-- The meridian partner depends continuously on the time and the vector. -/
theorem continuous_meridianPartner (a : M) :
    Continuous fun p : ℝ × E4 => e.meridianPartner p.1 a p.2 :=
  continuous_cross₄ ((e.continuous_tangent a 0).comp continuous_fst)
    ((e.continuous_tangent a 1).comp continuous_fst) continuous_snd

/-- The transverse vectors form an open set. -/
theorem eventually_isTransverse {a : M} {t : ℝ} {u : E4} (hu : e.IsTransverse t a u) :
    ∀ᶠ p : ℝ × E4 in 𝓝 (t, u), e.IsTransverse p.1 a p.2 := by
  have hc : Continuous fun p : ℝ × E4 =>
      ![A.tangent (e.toFun p.1) a 0, A.tangent (e.toFun p.1) a 1, p.2] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (e.continuous_tangent a 0).comp continuous_fst
    · exact (e.continuous_tangent a 1).comp continuous_fst
    · exact continuous_snd
  exact (isOpen_setOfPred_linearIndependent.preimage hc).mem_nhds hu

variable [CompactSpace M] [T2Space M]

/-- Small discs across the surface are clean, uniformly in the time and the vector. -/
theorem eventually_isClean {a : M} {t : ℝ} {u : E4} (hu : e.IsTransverse t a u) :
    ∀ᶠ p : (ℝ × E4) × ℝ in 𝓝 (t, u) ×ˢ 𝓝[>] (0 : ℝ), e.IsClean p.1.1 a p.1.2 p.2 := by
  set χ := A.chart a
  set x₀ := χ a
  have hx₀ : x₀ ∈ χ.target := χ.map_source (A.mem_source a)
  set T₀ := A.tangent (e.toFun t) a 0
  set T₁ := A.tangent (e.toFun t) a 1
  set v := e.meridianPartner t a u
  let G : ℝ × E2 × (ℝ × ℝ) × (E4 × E4) → ℝ × E4 × (E4 × E4) := fun z =>
    (z.1, e.chartMap a (z.1, z.2.1) - e.chartMap a (z.1, x₀) -
      (z.2.2.1.1 • z.2.2.2.1 + z.2.2.1.2 • z.2.2.2.2), z.2.2.2)
  set z₀ : ℝ × E2 × (ℝ × ℝ) × (E4 × E4) := (t, x₀, (0, 0), (u, v))
  set D := fderiv ℝ (e.chartMap a) (t, x₀)
  let Q := ℝ × E2 × (ℝ × ℝ) × (E4 × E4)
  let πt : Q →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E2 × (ℝ × ℝ) × (E4 × E4))
  let πr : Q →L[ℝ] E2 × (ℝ × ℝ) × (E4 × E4) :=
    ContinuousLinearMap.snd ℝ ℝ (E2 × (ℝ × ℝ) × (E4 × E4))
  let πx : Q →L[ℝ] E2 := (ContinuousLinearMap.fst ℝ E2 _).comp πr
  let πpq : Q →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E4 × E4)).comp ((ContinuousLinearMap.snd ℝ E2 _).comp πr)
  let πuv : Q →L[ℝ] E4 × E4 :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E4 × E4)).comp ((ContinuousLinearMap.snd ℝ E2 _).comp πr)
  have h1 : HasStrictFDerivAt (fun z : Q => e.chartMap a (z.1, z.2.1))
      (D.comp (πt.prod πx)) z₀ :=
    ((e.contDiffAt_chartMap (p := (t, x₀)) hx₀).hasStrictFDerivAt (by simp)).comp z₀
      (πt.prod πx).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun z : Q => e.chartMap a (z.1, x₀))
      (D.comp (πt.prod (0 : Q →L[ℝ] E2))) z₀ :=
    ((e.contDiffAt_chartMap (p := (t, x₀)) hx₀).hasStrictFDerivAt (by simp)).comp z₀
      (πt.hasStrictFDerivAt.prodMk (hasStrictFDerivAt_const x₀ z₀))
  have hp := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp πpq).hasStrictFDerivAt (x := z₀)).smul
    (((ContinuousLinearMap.fst ℝ E4 E4).comp πuv).hasStrictFDerivAt (x := z₀))
  have hq := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp πpq).hasStrictFDerivAt (x := z₀)).smul
    (((ContinuousLinearMap.snd ℝ E4 E4).comp πuv).hasStrictFDerivAt (x := z₀))
  have hG := (πt.hasStrictFDerivAt (x := z₀)).prodMk
    (((h1.sub h2).sub (hp.add hq)).prodMk (πuv.hasStrictFDerivAt (x := z₀)))
  have hinj := eventually_eq_of_eq_of_injective hG ((injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨dt, dx, ⟨dp, dq⟩, du, dv⟩ := w
    obtain ⟨hdt, hmid, huv⟩ : dt = 0 ∧ D (dt, dx) - D (dt, 0) - (dp • u + dq • v) = 0 ∧
        (du, dv) = 0 := by
      have := Prod.ext_iff.1 hw
      have h' := Prod.ext_iff.1 this.2
      refine ⟨this.1, ?_, h'.2⟩
      simpa [z₀, πt, πx, πr, πpq, πuv, v, Q] using h'.1
    subst hdt
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 huv
    have hD : D (0, dx) = dx 0 • T₀ + dx 1 • T₁ := by
      have e : ∀ c : ℝ, ∀ w : E2, ((0 : ℝ), c • w) = c • ((0 : ℝ), w) := by simp
      conv_lhs => rw [E2.eq_sum_single dx]
      rw [show ((0 : ℝ), dx 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          dx 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          dx 0 • ((0 : ℝ), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
          dx 1 • ((0 : ℝ), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) by simp]
      rw [map_add, map_smul, map_smul]
      simp [T₀, T₁, tangent_eq, D, x₀, χ]
    rw [show D ((0 : ℝ), (0 : E2)) = 0 from map_zero D, sub_zero, hD] at hmid
    have hli := linearIndependent_cross₄ hu
    have := Fintype.linearIndependent_iff.1 hli ![dx 0, dx 1, -dp, -dq] (by
      simp [Fin.sum_univ_four]
      rw [← hmid]
      show _ = dx 0 • T₀ + dx 1 • T₁ - (dp • u + dq • v)
      simp [T₀, T₁, v, meridianPartner]
      abel)
    have e0 := this 0
    have e1 := this 1
    have e2 := this 2
    have e3 := this 3
    simp at e0 e1 e2 e3
    obtain rfl : dx = 0 := by ext i; fin_cases i <;> simp [e0, e1]
    simp [e2, e3]
    rfl)
  rw [nhds_prod_eq] at hinj
  obtain ⟨U, hU, hUinj⟩ := Filter.mem_prod_self_iff.1 hinj
  -- the points of the disc are met only near the centre
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hN : χ.source ∩ χ ⁻¹' Metric.ball x₀ η ∈ 𝓝 a :=
    Filter.inter_mem (χ.open_source.mem_nhds (A.mem_source a))
      ((χ.continuousAt (A.mem_source a)) (Metric.ball_mem_nhds _ hη))
  have hW := e.eventually_mem_of_toFun_eq (t := t) hN
  have hΨ : Continuous fun z : (ℝ × E4) × (ℝ × ℝ) =>
      (z.1.1, e.toFun z.1.1 a + (z.2.1 • z.1.2 + z.2.2 • e.meridianPartner z.1.1 a z.1.2)) :=
    continuous_fst.fst.prodMk ((e.continuous_uncurry.comp
      (continuous_fst.fst.prodMk continuous_const)).add
        ((continuous_snd.fst.smul continuous_fst.snd).add
          (continuous_snd.snd.smul ((e.continuous_meridianPartner a).comp continuous_fst))))
  have hW' := (hΨ.continuousAt (x := ((t, u), ((0 : ℝ), (0 : ℝ))))).eventually
    (p := fun q => ∀ x, e.toFun q.1 x = q.2 → x ∈ χ.source ∩ χ ⁻¹' Metric.ball x₀ η)
    (by simpa using hW)
  rw [nhds_prod_eq] at hW'
  obtain ⟨P, hP, Q', hQ', hPQ⟩ := Filter.eventually_prod_iff.1 hW'
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.mem_nhds_iff.1 hQ'
  have hnear : ∀ᶠ τu : ℝ × E4 in 𝓝 (t, u), |τu.1 - t| < η ∧ dist τu.2 u < η ∧
      dist (e.meridianPartner τu.1 a τu.2) v < η := by
    refine ((continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using hη)).and (((continuous_snd.dist continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hη)).and
      (((e.continuous_meridianPartner a).dist continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa [v] using hη)))
  filter_upwards [(hP.and hnear).prod_mk (inter_mem (Ioo_mem_nhdsGT (lt_min hη hρ))
    self_mem_nhdsWithin)] with z hz
  obtain ⟨⟨hPz, h1', h2', h3'⟩, hεlt, hε⟩ := hz
  refine ⟨hε, fun p q hpq hle hmem => ?_⟩
  obtain ⟨x, hx⟩ := hmem
  have habs : |p| < min η ρ ∧ |q| < min η ρ := by
    constructor <;> refine lt_of_le_of_lt ?_ hεlt.2 <;>
      refine abs_le_of_sq_le_sq ?_ (le_of_lt hε) <;> nlinarith [sq_nonneg p, sq_nonneg q]
  have hpq' : (p, q) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ := by
    simp [Prod.dist_eq, habs.1.trans_le (min_le_right _ _), habs.2.trans_le (min_le_right _ _)]
  obtain ⟨hxs, hxb⟩ := hPQ hPz (hρQ hpq') x hx
  set w := e.meridianPartner z.1.1 a z.1.2
  have hz1 : (z.1.1, χ x, (p, q), (z.1.2, w)) ∈ Metric.ball z₀ η := by
    simp only [Metric.mem_ball, Prod.dist_eq, z₀, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨h1', hxb, ⟨habs.1.trans_le (min_le_left _ _), habs.2.trans_le (min_le_left _ _)⟩,
      h2', h3'⟩
  have hz2 : (z.1.1, x₀, ((0 : ℝ), (0 : ℝ)), (z.1.2, w)) ∈ Metric.ball z₀ η := by
    simp only [Metric.mem_ball, Prod.dist_eq, z₀, max_lt_iff, Real.dist_eq, sub_zero, dist_self]
    exact ⟨h1', hη, by simpa using hη, h2', h3'⟩
  have := hUinj (Set.mk_mem_prod (hball hz1) (hball hz2)) ?_
  · have h0 : (p, q) = ((0 : ℝ), (0 : ℝ)) := congrArg (fun z : Q => z.2.2.1) this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    norm_num at hpq
  · simp [chartMap, χ, x₀, (A.chart a).left_inv hxs, (A.chart a).left_inv (A.mem_source a),
      hx, w, πt, πx, πr, πpq, πuv, Q]

end Family

end SurfaceKnot
