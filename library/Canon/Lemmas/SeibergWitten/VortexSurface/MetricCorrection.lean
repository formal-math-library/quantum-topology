/-
The correction of a section that makes its metric right to second order.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MetricDefect

/-!
# The correction of the metric of a section

Let `σ` be a section of the line bundle `v σ = σ n` that defines the given metric at its zeros. We
add terms that are quadratic in `σ`, as in the formula of Koszul. For the new section the metrics
agree up to terms of second order.

## Main definition

* `SeibergWitten.VortexSurface.metricCorrection`: the quadratic terms.

## Main result

* `SeibergWitten.VortexSurface.pathDeriv_metricDefect_metricCorrection`: the derivative of the
  difference of the metrics vanishes after the correction.
-/

open Manifold Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- The quadratic terms in the derivative of the metric. -/
def metricVariation (A : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (φ : Fin 4 → ℍ[ℝ])
    (s : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ l, (-(1 / 2 : ℝ) • innerSMul (φ l) (A (S l s)) + (-(1 / 2) * ⟪φ l, s⟫) • (A ∘L S l) +
    (1 / 4 : ℝ) • (innerSMul s (φ l) ∘L S l + innerSMul (S l s) (φ l)))

/-- The quadratic terms have the right symmetric part. -/
theorem inner_metricVariation {A : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {S : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {φ : Fin 4 → ℍ[ℝ]} (hA : ∀ a b, ⟪A a, b⟫ = ⟪a, A b⟫) (hS : ∀ l a b, ⟪S l a, b⟫ = ⟪a, S l b⟫)
    {s a b : ℍ[ℝ]} (ha : A a = a) (hb : A b = b) : ⟪metricVariation A S φ s a, b⟫ +
      ⟪metricVariation A S φ s b, a⟫ = -∑ l, ⟪φ l, s⟫ * ⟪S l a, b⟫ := by
  simp only [metricVariation, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSMul_apply, sum_inner, inner_add_left, real_inner_smul_left, hA, ha, hb]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ⟪s, S l a⟫ = ⟪S l s, a⟫ := (hS l s a).symm
  have h2 : ⟪s, S l b⟫ = ⟪S l s, b⟫ := (hS l s b).symm
  have h3 : ⟪S l b, a⟫ = ⟪S l a, b⟫ := by rw [hS, real_inner_comm]
  rw [h1, h2, h3]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {n : Y → Fin 3 → ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The quadratic terms in the section `σ` with the coefficients `A`, `S` and `φ`. -/
def quadraticSection (A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S : Fin 4 → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (φ : Fin 4 → ℝ → Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  ∑ l, ((-(1 / 2) * ⟪φ l t y, σ t y⟫) • A t y (S l t y (σ t y)) +
    (1 / 4 * ⟪S l t y (σ t y), σ t y⟫) • φ l t y)

/-- The correction of a section for which the metric on the line bundle is the given one up to terms
of second order. -/
def metricCorrection (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ)
    (n : Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) : ℝ → Y → ℍ[ℝ] :=
  quadraticSection (fun t y => alphaCLM (v t y) (n y))
    (fun l t y => pathDeriv e (metricDefect e v n σ) t y (unit l)) (alphaDeriv e v n σ) σ

/-- The quadratic terms are in the line bundle. -/
theorem imQ_mul_metricCorrection (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (t : ℝ) (y : Y) : imQ (v t y) * metricCorrection e v n σ t y =
      metricCorrection e v n σ t y * imQ (n y) := by
  simp only [metricCorrection, quadraticSection, alphaDeriv, Finset.mul_sum, Finset.sum_mul,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaCLM (hv1 t y) (hn1 y)]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The quadratic terms as products of functions that vanish with the section. -/
theorem quadraticSection_eq (A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S : Fin 4 → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (φ : Fin 4 → ℝ → Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) : quadraticSection A S φ σ = fun t y => ∑ l,
      (ContinuousLinearMap.lsmul ℝ ℝ (-(1 / 2) * ⟪φ l t y, σ t y⟫) (A t y (S l t y (σ t y))) +
        ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (innerSMul (S l t y (σ t y)) (φ l t y) (σ t y))) := by
  funext t y
  simp only [quadraticSection, innerSMul_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    ContinuousLinearMap.lsmul_apply]

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [CompactSpace Y] [T2Space Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hv : IsSteady e v)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include he

/-- The quadratic terms for paths that come to rest. -/
theorem IsSteady.quadraticSection {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {S : Fin 4 → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {φ : Fin 4 → ℝ → Y → ℍ[ℝ]} (hA : IsSteady e A)
    (hS : ∀ l, IsSteady e (S l)) (hφ : ∀ l, IsSteady e (φ l)) (h : IsSteady e σ) :
    IsSteady e (quadraticSection A S φ σ) := by
  have h1 (l : Fin 4) := (hS l).apply he h
  have h2 (l : Fin 4) := (((hφ l).inner he h).const_mul he (-(1 / 2))).smul he
    (hA.apply he (h1 l))
  have h3 (l : Fin 4) := (((h1 l).inner he h).const_mul he (1 / 4)).smul he (hφ l)
  exact .sum he _ fun l => (h2 l).add he (h3 l)

include hn hv in
/-- The correction of paths that come to rest. -/
theorem IsSteady.metricCorrection (h : IsSteady e σ) : IsSteady e (metricCorrection e v n σ) :=
  .quadraticSection he (isSteady_alphaCLM he hn hv)
    (fun l => (hv.metricDefect he hn h).pathDeriv he l) (hv.alphaDeriv he hn h) h

/-- The quadratic terms have no derivative at the zeros of the section. -/
theorem pathDeriv_quadraticSection_eq_zero {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {S : Fin 4 → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {φ : Fin 4 → ℝ → Y → ℍ[ℝ]}
    (hA : IsSteady e A) (hS : ∀ l, IsSteady e (S l))
    (hφ : ∀ l, IsSteady e (φ l)) (h : IsSteady e σ) (h0 : σ t y = 0) (X : ℍ[ℝ]) :
    pathDeriv e (quadraticSection A S φ σ) t y X = 0 := by
  have h1 (l : Fin 4) := (hS l).apply he h
  have h2 (l : Fin 4) := ((hφ l).inner he h).const_mul he (-(1 / 2))
  have h3 (l : Fin 4) := hA.apply he (h1 l)
  have h4 (l : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (h1 l) (hφ l) innerSMul
  have h5 (l : Fin 4) := ((h2 l).smul he (h3 l)).add he
    (((h4 l).apply he h).clm he ((1 / 4 : ℝ) • .id ℝ ℍ[ℝ]))
  have h6 (l : Fin 4) := (h2 l).pathDeriv_bilin_of_eq_zero (h3 l).1 (.lsmul ℝ ℝ) (t := t) (y := y)
    (by rw [h0, map_zero, map_zero]) X
  have h7 (l : Fin 4) := (h4 l).pathDeriv_bilin_of_eq_zero h.1
    ((1 / 4 : ℝ) • .id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) h0 X
  have h8 (l : Fin 4) := ((h2 l).smul he (h3 l)).pathDeriv_add (((h4 l).apply he h).clm he
    ((1 / 4 : ℝ) • .id ℝ ℍ[ℝ])).1 (t := t) (y := y) X
  rw [quadraticSection_eq]
  refine (HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ (fun l => (h5 l).1) X).trans
    (Finset.sum_eq_zero fun l _ => ?_)
  refine (h8 l).trans ((congrArg₂ (· + ·) (h6 l) (h7 l)).trans ?_)
  simp only [h0, inner_zero_right, mul_zero, map_zero, zero_apply, add_zero]

/-- The second derivative of the quadratic terms at a zero of the section. -/
theorem pathDeriv_pathDeriv_quadraticSection {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {S : Fin 4 → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {φ : Fin 4 → ℝ → Y → ℍ[ℝ]}
    (hA : IsSteady e A) (hS : ∀ l, IsSteady e (S l))
    (hφ : ∀ l, IsSteady e (φ l)) (h : IsSteady e σ) (h0 : σ t y = 0) (k : Fin 4) (X : ℍ[ℝ]) :
    pathDeriv e (fun t y => pathDeriv e (quadraticSection A S φ σ) t y (unit k)) t y X =
    ∑ l, ((-(1 / 2) * ⟪φ l t y, pathDeriv e σ t y (unit k)⟫) •
        A t y (S l t y (pathDeriv e σ t y X)) +
      (-(1 / 2) * ⟪φ l t y, pathDeriv e σ t y X⟫) •
        A t y (S l t y (pathDeriv e σ t y (unit k))) +
      (1 / 4 * (⟪S l t y (pathDeriv e σ t y (unit k)), pathDeriv e σ t y X⟫ +
        ⟪S l t y (pathDeriv e σ t y X), pathDeriv e σ t y (unit k)⟫)) • φ l t y) := by
  set I := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap
  have h1 (l : Fin 4) := (hS l).apply he h
  have h2 (l : Fin 4) := ((hφ l).inner he h).const_mul he (-(1 / 2))
  have h3 (l : Fin 4) := hA.apply he (h1 l)
  have h4 (l : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he (h1 l) (hφ l) innerSMul
  -- the derivatives of the factors
  have d1 (l : Fin 4) (X : ℍ[ℝ]) : pathDeriv e (fun t y => S l t y (σ t y)) t y X =
      S l t y (pathDeriv e σ t y X) :=
    (hS l).pathDeriv_bilin_of_eq_zero h.1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h0 X
  have d2 (l : Fin 4) (X : ℍ[ℝ]) : pathDeriv e (fun t y => -(1 / 2) * ⟪φ l t y, σ t y⟫) t y X =
      -(1 / 2) * ⟪φ l t y, pathDeriv e σ t y X⟫ :=
    (hφ l).pathDeriv_bilin_of_eq_zero h.1 (-(1 / 2 : ℝ) • I) h0 X
  have d3 (l : Fin 4) (X : ℍ[ℝ]) : pathDeriv e (fun t y => A t y (S l t y (σ t y))) t y X =
      A t y (S l t y (pathDeriv e σ t y X)) :=
    (hA.pathDeriv_bilin_of_eq_zero (h1 l).1 (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      (by rw [h0, map_zero]) X).trans (by rw [d1]; rfl)
  have d4 (l : Fin 4) (X : ℍ[ℝ]) :
      pathDeriv e (fun t y => innerSMul (S l t y (σ t y)) (φ l t y)) t y X =
        innerSMul (S l t y (pathDeriv e σ t y X)) (φ l t y) := by
    have h5 := (h1 l).pathDeriv_bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (hφ l).1 innerSMul (t := t) (y := y) X
    rw [d1, h0, map_zero, map_zero] at h5
    refine h5.trans ?_
    simp
  -- the products
  have t1 (l : Fin 4) := (h2 l).smul he (h3 l)
  have t2 (l : Fin 4) := ((h4 l).apply he h).clm he ((1 / 4 : ℝ) • .id ℝ ℍ[ℝ])
  have t3 (l : Fin 4) := (h2 l).pathDeriv_pathDeriv_bilin he (h3 l).1 (.lsmul ℝ ℝ) (t := t) (y := y)
    (by rw [h0, inner_zero_right, mul_zero]) (by rw [h0, map_zero, map_zero]) k X
  have t4 (l : Fin 4) := (h4 l).pathDeriv_pathDeriv_bilin he h.1
    ((1 / 4 : ℝ) • .id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) (by simp [h0]) h0 k X
  have t5 (l : Fin 4) (t : ℝ) (y : Y) := (t1 l).pathDeriv_add (t2 l).1 (t := t) (y := y) (unit k)
  have t6 (l : Fin 4) := ((t1 l).pathDeriv he k).pathDeriv_add ((t2 l).pathDeriv he k).1
    (t := t) (y := y) X
  have t7 (t : ℝ) (y : Y) := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ
    (fun l => ((t1 l).add he (t2 l)).1) (unit k)
  have t8 := HasBoundedDerivs.pathDeriv_sum (t := t) (y := y) Finset.univ
    (fun l => (((t1 l).pathDeriv he k).add he ((t2 l).pathDeriv he k)).1) X
  have t9 (t : ℝ) (y : Y) : pathDeriv e (quadraticSection A S φ σ) t y (unit k) = _ :=
    (congrArg (fun f => pathDeriv e f t y (unit k)) (quadraticSection_eq A S φ σ)).trans (t7 t y)
  simp only [t9, t5]
  refine t8.trans (Finset.sum_congr rfl fun l _ => (t6 l).trans
    ((congrArg₂ (· + ·) (t3 l) (t4 l)).trans ?_))
  rw [d2, d2, d3, d3, d4, d4]
  simp only [innerSMul_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    ContinuousLinearMap.lsmul_apply, mul_add, add_smul]

include hn hn1 hv hv1 in
/-- **The corrected section** defines the given metric up to terms of second order. -/
theorem pathDeriv_metricDefect_metricCorrection
    (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (n y)) (h : IsSteady e σ) (h0 : σ t y = 0)
    (hS : metricDefect e v n σ t y = 0) {s : ℍ[ℝ]} (hs : imQ (v t y) * s = s * imQ (n y)) :
    metricDefect e v n (fun t y => σ t y + metricCorrection e v n σ t y) t y = 0 ∧
    pathDeriv e (metricDefect e v n fun t y => σ t y + metricCorrection e v n σ t y) t y
      (normalVector e σ t y s) = 0 := by
  set ρ := metricCorrection e v n σ
  set X := normalVector e σ t y s
  have hρ : IsSteady e ρ := hv.metricCorrection he hn h
  have hS' := hv.metricDefect he hn h
  have h1 (X : ℍ[ℝ]) : pathDeriv e ρ t y X = 0 :=
    pathDeriv_quadraticSection_eq_zero he (isSteady_alphaCLM he hn hv) (fun l => hS'.pathDeriv he l)
      (hv.alphaDeriv he hn h) h h0 X
  have hφ := alphaDeriv_eq he hn hn1 hv hσ h h0
  have hsX : pathDeriv e σ t y X = s := by
    rw [pathDeriv_normalVector hn1 σ hs]
    simp only [← hφ]
    exact sum_inner_smul_alphaDeriv hn1 hS hs
  have h2 (k : Fin 4) : alphaDeriv e v n (fun t y => σ t y + ρ t y) k t y =
      alphaDeriv e v n σ k t y := by
    rw [alphaDeriv, h.pathDeriv_add hρ.1, h1, add_zero, alphaDeriv]
  have h3 : metricDefect e v n (fun t y => σ t y + ρ t y) t y = 0 := by
    simp only [metricDefect, h2]
    exact hS
  refine ⟨h3, pathDeriv_metricDefect_eq_zero he hn hn1 hv hv1 (h.add he hρ) h3 fun a' b' => ?_⟩
  set a := alphaCLM (v t y) (n y) a'
  set b := alphaCLM (v t y) (n y) b'
  have ha : imQ (v t y) * a = a * imQ (n y) := imQ_mul_alphaCLM (hv1 t y) (hn1 y) a'
  have hb : imQ (v t y) * b = b * imQ (n y) := imQ_mul_alphaCLM (hv1 t y) (hn1 y) b'
  set G := metricVariation (alphaCLM (v t y) (n y))
    (fun l => pathDeriv e (metricDefect e v n σ) t y (unit l)) (fun l => alphaDeriv e v n σ l t y) s
  have h4 (k : Fin 4) : pathDeriv e (fun t y => pathDeriv e ρ t y (unit k)) t y X =
      G (alphaDeriv e v n σ k t y) := by
    refine (pathDeriv_pathDeriv_quadraticSection he (isSteady_alphaCLM he hn hv)
      (fun l => hS'.pathDeriv he l) (hv.alphaDeriv he hn h) h h0 k X).trans ?_
    rw [hsX, ← hφ]
    simp only [G, metricVariation, sum_apply, add_apply, smul_apply, innerSMul_apply,
      ContinuousLinearMap.comp_apply, smul_smul, smul_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← add_smul, real_inner_comm s]
    congr 1
    ring
  have h5 (a b : ℍ[ℝ]) (ha : imQ (v t y) * a = a * imQ (n y))
      (hb : imQ (v t y) * b = b * imQ (n y)) :
      ∑ k, ⟪alphaDeriv e v n σ k t y, a⟫ *
        ⟪alphaCLM (v t y) (n y) (G (alphaDeriv e v n σ k t y)), b⟫ = ⟪G a, b⟫ := by
    have h6 := congrArg (fun c => ⟪G c, b⟫) (sum_inner_smul_alphaDeriv hn1 hS ha)
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at h6
    rw [← h6]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_alphaCLM, alphaCLM_eq_self (hn1 y) hb]
  have h6 := pathDeriv_metricDefect_add he hn hv h hρ h1 X
  have h7 := inner_metricVariation (A := alphaCLM (v t y) (n y))
    (S := fun l => pathDeriv e (metricDefect e v n σ) t y (unit l))
    (φ := fun l => alphaDeriv e v n σ l t y) (s := s) (inner_alphaCLM _ _)
    (fun l => inner_pathDeriv_metricDefect_comm he hn hv h (unit l))
    (alphaCLM_eq_self (hn1 y) ha) (alphaCLM_eq_self (hn1 y) hb)
  have h8 : ⟪pathDeriv e (metricDefect e v n σ) t y X a, b⟫ = ∑ l, ⟪alphaDeriv e v n σ l t y, s⟫ *
      ⟪pathDeriv e (metricDefect e v n σ) t y (unit l) a, b⟫ := by
    rw [pathDeriv_normalVector hn1 _ hs]
    simp only [sum_apply, smul_apply, sum_inner, real_inner_smul_left]
  rw [h6, add_apply, inner_add_left, h8, ← neg_eq_iff_eq_neg.2 h7, neg_add_eq_zero]
  simp only [h4, sum_apply, add_apply, innerSMul_apply, sum_inner, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib]
  rw [h5 a b ha hb, ← h5 b a hb ha]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end SeibergWitten.VortexSurface
