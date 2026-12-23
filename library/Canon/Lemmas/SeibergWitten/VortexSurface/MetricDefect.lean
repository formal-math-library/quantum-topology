/-
The metric that a section defines on a line bundle of spinors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The metric of a section

The derivatives `φ k` of a section `σ` of the line bundle `v σ = σ n`, projected to the line bundle,
define the symmetric form `∑ ⟪φ k, a⟫ ⟪φ k, b⟫` there. At the zeros it is the length of the normal
vectors. We compare it with the given metric and compute the derivative of the difference.

## Main definition

* `SeibergWitten.VortexSurface.metricDefect`: the difference of the metrics.

## Main results

* `SeibergWitten.VortexSurface.norm_normalVector_sq_sub`: the length of normal vectors.
* `SeibergWitten.VortexSurface.pathDeriv_metricDefect_add`: the derivative after a change of the
  section by terms of second order.
-/

open Filter Manifold Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (n : Y → Fin 3 → ℝ)
  (σ : ℝ → Y → ℍ[ℝ])

/-- The derivatives of a section, projected to the line bundle. -/
def alphaDeriv (k : Fin 4) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  alphaCLM (v t y) (n y) (pathDeriv e σ t y (unit k))

/-- The difference of the metric that a section defines on the line bundle and the given one. -/
def metricDefect (t : ℝ) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ k, innerSMul (alphaDeriv e v n σ k t y) (alphaDeriv e v n σ k t y) - alphaCLM (v t y) (n y)

variable {e v n σ} {σ' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

theorem metricDefect_apply (w : ℍ[ℝ]) : metricDefect e v n σ t y w =
    ∑ k, ⟪alphaDeriv e v n σ k t y, w⟫ • alphaDeriv e v n σ k t y - alphaCLM (v t y) (n y) w := by
  simp [metricDefect, sum_apply, innerSMul_apply]

theorem inner_metricDefect_comm (a b : ℍ[ℝ]) :
    ⟪metricDefect e v n σ t y a, b⟫ = ⟪a, metricDefect e v n σ t y b⟫ := by
  simp only [metricDefect_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, inner_alphaCLM]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm a]; exact mul_comm _ _

/-- The vectors `normalVector` in terms of the projected derivatives. -/
theorem normalVector_alphaCLM (w : ℍ[ℝ]) : normalVector e σ t y (alphaCLM (v t y) (n y) w) =
    ∑ k, ⟪alphaDeriv e v n σ k t y, w⟫ • unit k := by
  simp only [normalVector, alphaDeriv, inner_alphaCLM]

/-- The difference of the metrics depends on the section near the point. -/
theorem metricDefect_congr (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), σ p.1 p.2 = σ' p.1 p.2) :
    metricDefect e v n σ t y = metricDefect e v n σ' t y := by
  have h1 (k : Fin 4) : pathDeriv e σ t y (unit k) = pathDeriv e σ' t y (unit k) :=
    congrFun (pathDeriv_congr h) _
  simp only [metricDefect, alphaDeriv, h1]

section

variable (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The projection is one. -/
theorem alphaCLM_alphaCLM (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (w : ℍ[ℝ]) :
    alphaCLM (v t y) (n y) (alphaCLM (v t y) (n y) w) = alphaCLM (v t y) (n y) w :=
  alphaCLM_eq_self (hn1 y) (imQ_mul_alphaCLM (hv1 t y) (hn1 y) w)

include hn1 hv1 in
/-- The difference of the metrics lives on the line bundle. -/
theorem alphaCLM_metricDefect (w : ℍ[ℝ]) : alphaCLM (v t y) (n y)
    (metricDefect e v n σ t y (alphaCLM (v t y) (n y) w)) = metricDefect e v n σ t y w := by
  have h1 (k : Fin 4) : alphaCLM (v t y) (n y) (alphaDeriv e v n σ k t y) =
      alphaDeriv e v n σ k t y := alphaCLM_alphaCLM hv1 hn1 _
  simp only [metricDefect_apply, map_sub, map_sum, map_smul, h1, ← inner_alphaCLM,
    alphaCLM_alphaCLM hv1 hn1]

include hn1 in
/-- Where the metrics agree, vectors of the line bundle are sums of the derivatives. -/
theorem sum_inner_smul_alphaDeriv (h0 : metricDefect e v n σ t y = 0) {a : ℍ[ℝ]}
    (ha : imQ (v t y) * a = a * imQ (n y)) :
    ∑ k, ⟪alphaDeriv e v n σ k t y, a⟫ • alphaDeriv e v n σ k t y = a := by
  have h1 := metricDefect_apply (e := e) (v := v) (n := n) (σ := σ) (t := t) (y := y) a
  rw [h0, zero_apply, alphaCLM_eq_self (hn1 y) ha] at h1
  exact sub_eq_zero.1 h1.symm

include hn1 in
/-- Derivatives along the vectors `normalVector`. -/
theorem pathDeriv_normalVector {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ → Y → W)
    {s : ℍ[ℝ]} (hs : imQ (v t y) * s = s * imQ (n y)) : pathDeriv e f t y (normalVector e σ t y s) =
      ∑ k, ⟪alphaDeriv e v n σ k t y, s⟫ • pathDeriv e f t y (unit k) := by
  have h1 := normalVector_alphaCLM (e := e) (v := v) (n := n) (σ := σ) (t := t) (y := y) s
  rw [alphaCLM_eq_self (hn1 y) hs] at h1
  rw [h1, pathDeriv_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [inner_sum, real_inner_smul_right, ← unitBasis_apply, unitBasis.inner_eq_ite]
  simp

/-- The inner products of normal vectors. -/
theorem inner_normalVector_normalVector (a b : ℍ[ℝ]) :
    ⟪normalVector e σ t y a, normalVector e σ t y b⟫ =
      ∑ k, ⟪pathDeriv e σ t y (unit k), a⟫ * ⟪pathDeriv e σ t y (unit k), b⟫ := by
  simp only [normalVector, inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left,
    ← unitBasis_apply, unitBasis.inner_eq_ite]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

include hn1 in
/-- The length of normal vectors. -/
theorem norm_normalVector_sq_sub {w : ℍ[ℝ]}
    (hw : imQ (v t y) * w = w * imQ (n y)) :
    ‖normalVector e σ t y w‖ ^ 2 - ‖w‖ ^ 2 = ⟪metricDefect e v n σ t y w, w⟫ := by
  have h1 (k : Fin 4) : ⟪alphaDeriv e v n σ k t y, w⟫ = ⟪pathDeriv e σ t y (unit k), w⟫ := by
    rw [alphaDeriv, inner_alphaCLM, alphaCLM_eq_self (hn1 y) hw]
  rw [metricDefect_apply, inner_sub_left, sum_inner, alphaCLM_eq_self (hn1 y) hw,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq w, inner_normalVector_normalVector]
  simp only [real_inner_smul_left, h1]

end

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [CompactSpace Y] [T2Space Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include he hn hv

/-- The projections to the line bundle for fields that come to rest. -/
theorem isSteady_alphaCLM : IsSteady e fun t y => alphaCLM (v t y) (n y) := by
  have h1 := IsSteady.bilin he (hv.clm he (.mul ℝ ℍ[ℝ] ∘L imQCLM))
    (IsSteady.clm he (.const he hn) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM))
    (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])
  exact .smul he (.const he (contMDiff_const (c := (1 / 2 : ℝ))))
    (.sub he (.const he (contMDiff_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ]))) h1)

/-- The projected derivatives of paths that come to rest. -/
theorem IsSteady.alphaDeriv (h : IsSteady e σ) (k : Fin 4) : IsSteady e (alphaDeriv e v n σ k) :=
  apply he (isSteady_alphaCLM he hn hv) (h.pathDeriv he k)

/-- The differences of the metrics for paths that come to rest. -/
theorem IsSteady.metricDefect (h : IsSteady e σ) : IsSteady e (metricDefect e v n σ) := by
  have h1 (k : Fin 4) := bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (hv.alphaDeriv he hn h k)
    (hv.alphaDeriv he hn h k) innerSMul
  have h2 := (IsSteady.sum he Finset.univ h1).sub he (isSteady_alphaCLM he hn hv)
  exact h2

include hn1 in
/-- At the zeros of a section its derivatives are in the line bundle. -/
theorem alphaDeriv_eq (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (n y))
    (h : IsSteady e σ) (h0 : σ t y = 0) (k : Fin 4) :
    alphaDeriv e v n σ k t y = pathDeriv e σ t y (unit k) := by
  have h1 := (isSteady_alphaCLM he hn hv).pathDeriv_bilin_of_eq_zero h.1
    (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h0 (unit k)
  have h2 : (fun (t : ℝ) (y : Y) => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (alphaCLM (v t y) (n y)) (σ t y)) = σ :=
    funext₂ fun t y => alphaCLM_eq_self (hn1 y) (hσ t y)
  rw [h2] at h1
  exact h1.symm

/-- The derivative of the difference of the metrics is symmetric. -/
theorem inner_pathDeriv_metricDefect_comm (h : IsSteady e σ) (X a b : ℍ[ℝ]) :
    ⟪pathDeriv e (metricDefect e v n σ) t y X a, b⟫ =
      ⟪a, pathDeriv e (metricDefect e v n σ) t y X b⟫ := by
  have h1 (a b : ℍ[ℝ]) := (hv.metricDefect he hn h).pathDeriv_clm (t := t) (y := y)
    (innerSL ℝ b ∘L .apply ℝ ℍ[ℝ] a) X
  have h2 : (fun t y => (innerSL ℝ b ∘L .apply ℝ ℍ[ℝ] a) (metricDefect e v n σ t y)) =
      fun t y => (innerSL ℝ a ∘L .apply ℝ ℍ[ℝ] b) (metricDefect e v n σ t y) := by
    funext t y
    have h3 := inner_metricDefect_comm (e := e) (v := v) (n := n) (σ := σ) (t := t) (y := y) a b
    rw [real_inner_comm] at h3
    exact h3
  have h3 := (h1 a b).symm.trans ((congrArg (fun f => pathDeriv e f t y X) h2).trans (h1 b a))
  rw [real_inner_comm]
  exact h3

include hn1 hv1 in
/-- The derivative of the difference of the metrics at its zeros. -/
theorem pathDeriv_metricDefect_eq_zero (h : IsSteady e σ) (h0 : metricDefect e v n σ t y = 0)
    {X : ℍ[ℝ]} (hX : ∀ a b : ℍ[ℝ], ⟪pathDeriv e (metricDefect e v n σ) t y X
      (alphaCLM (v t y) (n y) a), alphaCLM (v t y) (n y) b⟫ = 0) :
    pathDeriv e (metricDefect e v n σ) t y X = 0 := by
  have hA := isSteady_alphaCLM he hn hv
  have hS := hv.metricDefect he hn h
  refine ContinuousLinearMap.ext fun a => ext_inner_right ℝ fun b => ?_
  have h1 := hA.apply he (.const he (contMDiff_const (c := a)))
  have h2 := hS.apply he h1
  have h3 := hS.pathDeriv_bilin h1.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) X
  have h4 := hA.pathDeriv_bilin_of_eq_zero h2.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y)
    (by rw [h0]; rfl) X
  have h5 := hS.pathDeriv_bilin (IsSteady.const he (contMDiff_const (c := a))).1
    (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) X
  have h6 : (fun (t : ℝ) (y : Y) => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (metricDefect e v n σ t y) a) = fun t y => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (alphaCLM (v t y) (n y)) (metricDefect e v n σ t y (alphaCLM (v t y) (n y) a)) :=
    funext₂ fun t y => (alphaCLM_metricDefect hn1 hv1 a).symm
  rw [h6, pathDeriv_const, map_zero, add_zero] at h5
  rw [h0, map_zero, zero_apply, add_zero] at h3
  have h7 : pathDeriv e (metricDefect e v n σ) t y X a = alphaCLM (v t y) (n y)
      (pathDeriv e (metricDefect e v n σ) t y X (alphaCLM (v t y) (n y) a)) :=
    h5.symm.trans (h4.trans (congrArg (alphaCLM (v t y) (n y)) h3))
  rw [h7, inner_alphaCLM, hX, zero_apply, inner_zero_left]

/-- The change of the metric for a section `ρ` that vanishes to second order. -/
theorem pathDeriv_metricDefect_add {ρ : ℝ → Y → ℍ[ℝ]} (h : IsSteady e σ) (hρ : IsSteady e ρ)
    (h0 : ∀ X, pathDeriv e ρ t y X = 0) (X : ℍ[ℝ]) :
    pathDeriv e (metricDefect e v n fun t y => σ t y + ρ t y) t y X =
      pathDeriv e (metricDefect e v n σ) t y X + ∑ k,
        (innerSMul (alphaDeriv e v n σ k t y) (alphaCLM (v t y) (n y)
          (pathDeriv e (fun t y => pathDeriv e ρ t y (unit k)) t y X)) +
        innerSMul (alphaCLM (v t y) (n y)
          (pathDeriv e (fun t y => pathDeriv e ρ t y (unit k)) t y X))
            (alphaDeriv e v n σ k t y)) := by
  have h1 (k : Fin 4) := hv.alphaDeriv he hn h k
  have h2 (k : Fin 4) := hv.alphaDeriv he hn hρ k
  have h3 (k : Fin 4) (t : ℝ) (y : Y) : alphaDeriv e v n (fun t y => σ t y + ρ t y) k t y =
      alphaDeriv e v n σ k t y + alphaDeriv e v n ρ k t y :=
    (congrArg _ (h.pathDeriv_add hρ.1 (unit k))).trans (map_add _ _ _)
  have h4 (k : Fin 4) : alphaDeriv e v n ρ k t y = 0 := (congrArg _ (h0 _)).trans (map_zero _)
  have h5 (k : Fin 4) : pathDeriv e (alphaDeriv e v n ρ k) t y X = alphaCLM (v t y) (n y)
      (pathDeriv e (fun t y => pathDeriv e ρ t y (unit k)) t y X) :=
    (isSteady_alphaCLM he hn hv).pathDeriv_bilin_of_eq_zero (hρ.pathDeriv he k).1
      (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (h0 _) X
  have h6 (k : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (h1 k) (h2 k) innerSMul
  have h7 (k : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (h2 k) (h1 k) innerSMul
  have h8 (k : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (h2 k) (h2 k) innerSMul
  have h9 (t : ℝ) (y : Y) : metricDefect e v n (fun t y => σ t y + ρ t y) t y =
      metricDefect e v n σ t y + ∑ k,
        (innerSMul (alphaDeriv e v n σ k t y) (alphaDeriv e v n ρ k t y) +
          (innerSMul (alphaDeriv e v n ρ k t y) (alphaDeriv e v n σ k t y) +
            innerSMul (alphaDeriv e v n ρ k t y) (alphaDeriv e v n ρ k t y))) := by
    simp only [metricDefect, h3, map_add, add_apply, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    abel
  have h10 (k : Fin 4) := (h6 k).add he ((h7 k).add he (h8 k))
  have h11 := (hv.metricDefect he hn h).pathDeriv_add (IsSteady.sum he Finset.univ h10).1
    (t := t) (y := y) X
  have h12 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ
    (fun k => (h10 k).1) X
  have h13 (k : Fin 4) := (h6 k).pathDeriv_add ((h7 k).add he (h8 k)).1 (t := t) (y := y) X
  have h14 (k : Fin 4) := (h7 k).pathDeriv_add (h8 k).1 (t := t) (y := y) X
  have h15 (k : Fin 4) := (h1 k).pathDeriv_bilin_of_eq_zero (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h2 k).1
    innerSMul (h4 k) X
  have h16 (k : Fin 4) := (h2 k).pathDeriv_bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h1 k).1 innerSMul
    (t := t) (y := y) X
  have h17 (k : Fin 4) := (h2 k).pathDeriv_bilin_of_eq_zero (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h2 k).1
    innerSMul (h4 k) X
  have h18 : metricDefect e v n (fun t y => σ t y + ρ t y) = fun t y => _ := funext₂ h9
  rw [h18]
  refine h11.trans (congrArg _ (h12.trans (Finset.sum_congr rfl fun k _ => (h13 k).trans ?_)))
  rw [h14 k, h15 k, h16 k, h17 k, h5 k, h4 k]
  simp

end SeibergWitten.VortexSurface
