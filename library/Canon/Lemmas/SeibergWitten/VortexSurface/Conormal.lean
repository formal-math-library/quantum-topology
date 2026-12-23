/-
The values of the linearised equation of a holomorphic curve are conormal.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalAlgebra
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# Values of the linearised equation of a curve

The zeros of a normal section `σ` are a holomorphic curve. At the zeros the derivative of `σ` is
complex linear, and along normal vectors it changes by rotations only. Hence the values of the
linearised equation of the curve on normal fields are conormal.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.derivMap_imQ_mul`: the derivative at the zeros.
* `SeibergWitten.VortexSurface.contMDiff_curveOperator`: the linearised equation is smooth.
* `SeibergWitten.VortexSurface.isConormal_curveOperator`: its values on normal fields are conormal.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section General

variable {E W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {H M : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A function that is quadratically small at a zero of another one has no derivative there. -/
theorem hasMFDerivAt_zero_of_norm_le {f : M → W} {g : M → W'} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (h0 : f x = 0) {C : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ C * ‖f y‖ ^ 2) :
    HasMFDerivAt I 𝓘(ℝ, W') g x (0 : TangentSpace I x →L[ℝ] W') := by
  let L (y : M) : W →L[ℝ] W' := (innerSL ℝ (f y)).smulRight ((‖f y‖ ^ 2)⁻¹ • g y)
  have hL0 : L x = 0 := by simp [L, h0]
  have hL : ContinuousAt L x := by
    rw [ContinuousAt, hL0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun y => C * ‖f y‖) (𝓝 x) (𝓝 0) := by
      have := (hf.continuousAt.norm.const_mul C).tendsto
      simpa [h0] using this
    refine squeeze_zero' (.of_forall fun y => norm_nonneg _) ?_ h1
    filter_upwards [h] with y hy
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul, norm_inv, norm_pow,
      norm_norm]
    rcases eq_or_ne (‖f y‖) 0 with h2 | h2
    · simp [h2]
    · calc ‖f y‖ * ((‖f y‖ ^ 2)⁻¹ * ‖g y‖) ≤ ‖f y‖ * ((‖f y‖ ^ 2)⁻¹ * (C * ‖f y‖ ^ 2)) := by gcongr
        _ = C * ‖f y‖ := by field_simp
  have h1 (D : E →L[ℝ] W) : (L x).comp D = 0 := by rw [hL0, ContinuousLinearMap.zero_comp]
  have h2 := Eq.subst (motive := fun D : E →L[ℝ] W' => HasMFDerivAt I 𝓘(ℝ, W')
    (fun y => L y (f y)) x D) (h1 _) (hasMFDerivAt_clm_apply_of_eq_zero hf.hasMFDerivAt h0 hL)
  refine h2.congr_of_eventuallyEq (h.mono fun y hy => ?_)
  change g y = ⟪f y, f y⟫ • (‖f y‖ ^ 2)⁻¹ • g y
  rw [real_inner_self_eq_norm_sq]
  rcases eq_or_ne (‖f y‖) 0 with h3 | h3
  · rw [h3] at hy ⊢
    simpa using hy
  · rw [smul_inv_smul₀ (pow_ne_zero 2 h3)]

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B η : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {p : ℝ × Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The rule of Leibniz for products of quaternions. -/
theorem pathDeriv_quaternion_mul {f g : ℝ → Y → ℍ[ℝ]}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => f p.1 p.2) p)
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => g p.1 p.2) p)
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => f s z * g s z) p.1 p.2 h =
      pathDeriv e f p.1 p.2 h * g p.1 p.2 + f p.1 p.2 * pathDeriv e g p.1 p.2 h :=
  pathDeriv_bilin (.mul ℝ ℍ[ℝ]) hf hg h

/-- The terms of order zero in the Dirac operator are its value on a constant spinor. -/
theorem pathDirac_eq_add (P φ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : pathDirac he u P φ p.1 p.2 =
    ∑ k, star (unit k) * derivMap e φ p (unit k) +
      pathDirac he u P (fun _ _ => φ p.1 p.2) p.1 p.2 := by
  have h1 (k : Fin 4) : pathDeriv e (fun _ _ => φ p.1 p.2) p.1 p.2 (unit k) = 0 := by
    simp [pathDeriv, frameDeriv_fun_const]
  simp only [pathDirac_eq_sum, VortexSurface.spinorDeriv, derivMap_apply, mul_sub, h1, zero_sub,
    Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  abel

/-- The Dirac operator vanishes on the spinor zero. -/
theorem pathDirac_zero (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    pathDirac he u P (fun _ _ => (0 : ℍ[ℝ])) t y = 0 := by
  simpa using pathDirac_smul (he := he) (u := u) (P := P) (c := fun _ _ => (0 : ℝ))
    (φ := fun _ _ => (0 : ℍ[ℝ])) (t := t) (y := y) mdifferentiableAt_const mdifferentiableAt_const

include hn hv in
/-- The derivatives of a section of the line bundle. -/
theorem pathDeriv_line {τ : ℝ → Y → ℍ[ℝ]}
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => τ p.1 p.2)
    (hτv : ∀ t y, imQ (v t y) * τ t y = τ t y * imQ (direction he u y)) (p : ℝ × Y) (h : ℍ[ℝ]) :
    pathDeriv e (fun s z => imQ (v s z)) p.1 p.2 h * τ p.1 p.2 +
        imQ (v p.1 p.2) * pathDeriv e τ p.1 p.2 h =
      pathDeriv e τ p.1 p.2 h * imQ (direction he u p.2) +
        τ p.1 p.2 * pathDeriv e (fun _ z => imQ (direction he u z)) p.1 p.2 h := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  have hτ1 := hτ.mdifferentiableAt (x := p) (by simp)
  rw [← pathDeriv_quaternion_mul (h1.mdifferentiableAt (by simp)) hτ1,
    ← pathDeriv_quaternion_mul (g := fun _ z => imQ (direction he u z)) hτ1
      (h2.mdifferentiableAt (by simp))]
  simp only [hτv]

namespace IsNormalSection

variable (hσ : IsNormalSection he u v Ω σ P B) (h0 : σ p.1 p.2 = 0)

include hσ h0

include hn hv in
/-- At the zeros the derivative has values in the line bundle. -/
theorem imQ_mul_derivMap (h : ℍ[ℝ]) : imQ (v p.1 p.2) * derivMap e σ p h =
    derivMap e σ p h * imQ (direction he u p.2) := by
  have h1 := pathDeriv_line hn hv hσ.contMDiff hσ.imQ_mul p h
  rwa [h0, mul_zero, zero_mul, zero_add, add_zero, ← derivMap_apply] at h1

variable (hp : p ∈ Ω)
include hp

/-- The normal vectors at a zero have the length of the spinors. -/
theorem norm_normalVector {w : ℍ[ℝ]} (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
    ‖normalVector e σ p.1 p.2 w‖ = ‖w‖ := by
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  have h1 := hC p.1 p.2 hp w hw
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 (abs_nonpos_iff.1 h1))

include hn hv in
/-- The derivative along a normal vector. -/
theorem derivMap_normalVector {w : ℍ[ℝ]}
    (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
    derivMap e σ p (normalVector e σ p.1 p.2 w) = w := by
  have hN (x : ℍ[ℝ]) : normalVector e σ p.1 p.2 x = (derivMap e σ p).adjoint x :=
    ext_inner_right ℝ fun h => by rw [inner_normalVector, ContinuousLinearMap.adjoint_inner_left]
  set x := derivMap e σ p (normalVector e σ p.1 p.2 w) with hx
  have h1 {a : ℍ[ℝ]} (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2)) :
      ⟪x, a⟫ = ⟪w, a⟫ := by
    have h2 := hσ.norm_normalVector h0 hp hw
    have h3 := hσ.norm_normalVector h0 hp ha
    have h4 := hσ.norm_normalVector h0 hp (w := w + a) (by rw [mul_add, hw, ha, add_mul])
    rw [hx, hN, ← ContinuousLinearMap.adjoint_inner_right]
    rw [hN] at h2 h3 h4
    rw [map_add] at h4
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h2, h3, h4,
      ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h2 := h1 (a := x - w)
    (by rw [mul_sub, hσ.imQ_mul_derivMap hn hv h0, hw, sub_mul])
  rw [← sub_eq_zero, ← inner_sub_left, inner_self_eq_zero, sub_eq_zero] at h2
  exact h2

include hn hn1 hv hv1 in
/-- At the zeros the derivative is complex linear. -/
theorem derivMap_imQ_mul (h : ℍ[ℝ]) :
    derivMap e σ p (imQ (v p.1 p.2) * h) = -(imQ (v p.1 p.2) * derivMap e σ p h) := by
  refine apply_imQ_mul (hv1 _ _) (hn1 _) (hσ.imQ_mul_derivMap hn hv h0) ?_ h
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  have h1 := hC p.1 p.2 hp
  have h2 : pathGradient e (fun s z => ‖σ s z‖ ^ 2) p.1 p.2 = 0 := by
    simp [pathGradient, pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (x := p) (by simp)), h0]
  rw [pathDirac_eq_add, h0, pathDirac_zero, h2] at h1
  simpa using h1

end IsNormalSection

/-- The adjoint as a linear map. -/
def adjointMap : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := fun c L => by simp }

theorem adjointMap_apply (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : adjointMap L = L.adjoint := rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The normal vectors are the values of the adjoint of the derivative. -/
theorem normalVector_eq_adjoint (p : ℝ × Y) (w : ℍ[ℝ]) :
    normalVector e σ p.1 p.2 w = (derivMap e σ p).adjoint w :=
  ext_inner_right ℝ fun h => by rw [inner_normalVector, ContinuousLinearMap.adjoint_inner_left]

/-- Normal vectors are smooth. -/
theorem contMDiff_normalVector {N : ℝ → Y → ℍ[ℝ]}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => normalVector e σ p.1 p.2 (N p.1 p.2) := by
  simp only [normalVector_eq_adjoint]
  exact (adjointMap.contMDiff.comp (contMDiff_derivMap (he := he) hσ)).clm_apply hN

section Second

variable (hσ : IsNormalSection he u v Ω σ P B) (h0 : σ p.1 p.2 = 0) (hp : p ∈ interior Ω)
  {N : ℝ → Y → ℍ[ℝ]}
  (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2)
  (hNv : ∀ t y, imQ (v t y) * N t y = N t y * imQ (direction he u y))

include hn hn1 hv hv1 hσ h0 hp

/-- Along normal vectors the derivative of `σ` changes by a rotation. -/
theorem inner_pathDeriv_derivMap_eq_zero (ξ : ℍ[ℝ]) {a : ℍ[ℝ]}
    (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2)) :
    ⟪pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 ξ (normalVector e σ p.1 p.2 a), a⟫ =
      0 := by
  have hp' := interior_subset hp
  have hA := (contMDiff_derivMap (he := he) hσ.contMDiff).mdifferentiableAt (x := p) (by simp)
  set y : ℝ → Y → ℍ[ℝ] := fun s z => alphaMap (v s z) (direction he u z) a
  have hyS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => y q.1 q.2 :=
    (contMDiff_alphaMap (he := he) hn hv).clm_apply contMDiff_const
  have hy := hyS.mdifferentiableAt (x := p) (by simp)
  have hy0 : y p.1 p.2 = a := (isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_id a ha
  set x : ℝ → Y → ℍ[ℝ] := fun s z => adjointMap (derivMap e σ (s, z)) (y s z)
  have hx : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => x q.1 q.2) p :=
    ((adjointMap.contMDiff.comp (contMDiff_derivMap (he := he) hσ.contMDiff)).clm_apply
      hyS).mdifferentiableAt (by simp)
  have hx0 : x p.1 p.2 = normalVector e σ p.1 p.2 a := by
    rw [normalVector_eq_adjoint]
    exact congrArg (derivMap e σ p).adjoint hy0
  -- the difference of the lengths is quadratically small
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  have h1 : ∀ᶠ q : ℝ × Y in 𝓝 p, ‖‖x q.1 q.2‖ ^ 2 - ‖y q.1 q.2‖ ^ 2‖ ≤
      |C| * ‖a‖ ^ 2 * ‖σ q.1 q.2‖ ^ 2 := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq
    have h2 := hC q.1 q.2 hq (y q.1 q.2) (imQ_mul_alphaPart (hv1 _ _) (hn1 _))
    rw [normalVector_eq_adjoint] at h2
    have h3 : ‖y q.1 q.2‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [LargeField.norm_sq_eq (φ := a) (hv1 q.1 q.2) (hn1 q.2)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc _ ≤ C * ‖σ q.1 q.2‖ ^ 2 * ‖y q.1 q.2‖ ^ 2 := h2
      _ ≤ |C| * ‖σ q.1 q.2‖ ^ 2 * ‖a‖ ^ 2 := by gcongr; exact le_abs_self C
      _ = _ := by ring
  have h2 := hasMFDerivAt_zero_of_norm_le (hσ.contMDiff.mdifferentiableAt (x := p) (by simp)) h0 h1
  have h3 := pathDeriv_add (e := e) (f := fun s z => ‖x s z‖ ^ 2 - ‖y s z‖ ^ 2)
    (g := fun s z => ‖y s z‖ ^ 2) h2.mdifferentiableAt
    ((isSmoothFunctionFamily_norm_sq hyS).mdifferentiableAt (by simp)) ξ
  simp only [sub_add_cancel] at h3
  rw [pathDeriv_norm_sq hx, pathDeriv_norm_sq hy,
    pathDeriv_eq_mfderiv (f := fun s z => ‖x s z‖ ^ 2 - ‖y s z‖ ^ 2) h2,
    pathDeriv_bilin adjointMap (f := fun s z => derivMap e σ (s, z)) hA hy, hx0, hy0] at h3
  have h4 : derivMap e σ (p.1, p.2) (normalVector e σ p.1 p.2 a) = a :=
    hσ.derivMap_normalVector hn hv h0 hp' ha
  rw [inner_add_left, adjointMap_apply, adjointMap_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, h4, mul_add] at h3
  have h5 : 2 * ⟪a, pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 ξ
      (normalVector e σ p.1 p.2 a)⟫ = 0 := add_right_cancel h3
  rw [real_inner_comm]
  linarith

include hN hNv

omit hn1 hv1 hN in
/-- The linearised equation of the curve in terms of the first derivatives. -/
theorem curveOperator_eq_sum : curveOperator he u P B σ N p.1 p.2 =
    ∑ k, star (unit k) * (derivMap e N p - pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2
      (normalVector e σ p.1 p.2 (N p.1 p.2))) (unit k) := by
  have hp' := interior_subset hp
  have hσ1 := hσ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hA := (contMDiff_derivMap (he := he) hσ.contMDiff).mdifferentiableAt (x := p) (by simp)
  set ξ := normalVector e σ p.1 p.2 (N p.1 p.2)
  let Φ : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := ∑ k, (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (unit k))).comp
    (ContinuousLinearMap.apply ℝ ℍ[ℝ] (unit k))
  have hΦ (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Φ L = ∑ k, star (unit k) * L (unit k) := by simp [Φ]
  -- the terms of order zero
  let Z (q : ℝ × Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ∑ j, (innerSL ℝ (unit j)).smulRight
    (pathDirac he u P (fun _ _ => unit j) q.1 q.2)
  have hZ (q : ℝ × Y) (w : ℍ[ℝ]) : Z q w = pathDirac he u P (fun _ _ => w) q.1 q.2 := by
    let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
      { toFun := fun w => pathDirac he u P (fun _ _ => w) q.1 q.2
        map_add' := fun a b => pathDirac_add mdifferentiableAt_const mdifferentiableAt_const
        map_smul' := fun c a => by
          have h := pathDirac_smul (he := he) (u := u) (P := P) (c := fun _ _ => c)
            (φ := fun _ _ => a) (t := q.1) (y := q.2) mdifferentiableAt_const
            mdifferentiableAt_const
          have h0 : pathGradient e (fun _ _ => c) q.1 q.2 = 0 := by
            simp [pathGradient, pathDeriv, frameDeriv_fun_const]
          rwa [h0, star_zero, zero_mul, zero_add] at h }
    change _ = L w
    conv_rhs => rw [← sum_inner_unit_smul w, map_sum]
    simp [Z, L]
  let K (q : ℝ × Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := Z q -
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (B q.1 q.2)).comp
      (starQuaternionCLM.comp (adjointMap (derivMap e σ q)))
  have hK : ContinuousAt K p := by
    have h1 : Continuous Z := continuous_finsetSum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ] (innerSL ℝ (unit j))).continuous.comp
        (contMDiff_pathDirac hn hσ.contMDiff_form contMDiff_const).continuous
    have h2 : Continuous fun q : ℝ × Y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (B q.1 q.2) :=
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp hσ.contMDiff_spinor.continuous
    have h3 : Continuous fun q : ℝ × Y => adjointMap (derivMap e σ q) :=
      adjointMap.continuous.comp (contMDiff_derivMap (he := he) hσ.contMDiff).continuous
    exact (h1.sub (h2.clm_comp (continuous_const.clm_comp h3))).continuousAt
  have h1 (q : ℝ × Y) : pathDirac he u P σ q.1 q.2 - (1 / 2 : ℝ) •
      (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) q.1 q.2) * B q.1 q.2) =
        Φ (derivMap e σ q) + K q (σ q.1 q.2) := by
    have h2 : pathGradient e (fun s z => ‖σ s z‖ ^ 2) q.1 q.2 =
        (2 : ℝ) • (derivMap e σ q).adjoint (σ q.1 q.2) := by
      simp only [pathGradient,
        pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (x := q) (by simp)),
        ← normalVector_eq_adjoint, normalVector, Finset.smul_sum, smul_smul]
    have h3 : K q (σ q.1 q.2) = pathDirac he u P (fun _ _ => σ q.1 q.2) q.1 q.2 -
        star ((derivMap e σ q).adjoint (σ q.1 q.2)) * B q.1 q.2 := by
      rw [← hZ]
      rfl
    rw [pathDirac_eq_add, hΦ, h3, h2, Quaternion.star_smul, smul_mul_assoc, smul_smul]
    norm_num
    abel
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  have h2 := hasMFDerivAt_zero_of_norm_le (C := C)
    (g := fun q => Φ (derivMap e σ q) + K q (σ q.1 q.2)) hσ1 h0 (by
      filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq
      rw [← h1]
      exact hC q.1 q.2 hq)
  have h3 := hasMFDerivAt_clm_apply_of_eq_zero hσ1.hasMFDerivAt h0 hK
  have h4 := pathDeriv_add (e := e) (f := fun s z => Φ (derivMap e σ (s, z)))
    (g := fun s z => K (s, z) (σ s z)) (t := p.1) (y := p.2)
    (Φ.differentiableAt.mdifferentiableAt.comp p hA) h3.mdifferentiableAt ξ
  have h5 := pathDeriv_eq_mfderiv (e := e) (f := fun s z => K (s, z) (σ s z)) h3 ξ
  have h6 := pathDeriv_eq_mfderiv (e := e)
    (f := fun s z => Φ (derivMap e σ (s, z)) + K (s, z) (σ s z)) h2 ξ
  have h7 := pathDeriv_comp (e := e) (f := fun s z => derivMap e σ (s, z)) (g := Φ) (t := p.1)
    (y := p.2) hA Φ.differentiableAt ξ
  rw [h6, h7, Φ.fderiv, h5] at h4
  have h8 : derivMap e σ p ξ = N p.1 p.2 := hσ.derivMap_normalVector hn hv h0 hp' (hNv _ _)
  rw [derivMap_apply, pathDeriv_eq_mfderiv hσ1.hasMFDerivAt] at h8
  have h9 : 0 = Φ (pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 ξ) + K p (N p.1 p.2) := by
    rw [← h8]
    exact h4
  have h10 : K p (N p.1 p.2) = pathDirac he u P (fun _ _ => N p.1 p.2) p.1 p.2 -
      star ξ * B p.1 p.2 := by
    rw [← hZ, show ξ = (derivMap e σ p).adjoint (N p.1 p.2) from normalVector_eq_adjoint _ _]
    rfl
  rw [← hΦ, map_sub, curveOperator, pathDirac_eq_add, ← hΦ, add_sub_assoc, ← h10,
    eq_neg_of_add_eq_zero_right h9.symm, ← sub_eq_add_neg]

omit hn1 hv1 in
/-- Along the curve these derivatives have values in the line bundle. -/
theorem imQ_mul_second {h : ℍ[ℝ]} (hh : derivMap e σ p h = 0) :
    imQ (v p.1 p.2) * (derivMap e N p - pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2
      (normalVector e σ p.1 p.2 (N p.1 p.2))) h =
    (derivMap e N p - pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2
      (normalVector e σ p.1 p.2 (N p.1 p.2))) h * imQ (direction he u p.2) := by
  have hp' := interior_subset hp
  have hσ1 := hσ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hAS := contMDiff_derivMap (he := he) hσ.contMDiff
  set ξ := normalVector e σ p.1 p.2 (N p.1 p.2)
  have hξ : pathDeriv e σ p.1 p.2 ξ = N p.1 p.2 := by
    rw [← derivMap_apply]
    exact hσ.derivMap_normalVector hn hv h0 hp' (hNv _ _)
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (v p.1 p.2) :=
    imQCLM.contMDiff.comp hv
  have hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  have hD {f g f' g' : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2)
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => g p.1 p.2)
      (hf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f' p.1 p.2)
      (hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => g' p.1 p.2) :
      pathDeriv e (fun s z => f s z * g s z + f' s z * g' s z) p.1 p.2 ξ =
        pathDeriv e f p.1 p.2 ξ * g p.1 p.2 + f p.1 p.2 * pathDeriv e g p.1 p.2 ξ +
          (pathDeriv e f' p.1 p.2 ξ * g' p.1 p.2 + f' p.1 p.2 * pathDeriv e g' p.1 p.2 ξ) := by
    have h1 := (hf.mdifferentiableAt (x := p) (by simp)).mul
      (hg.mdifferentiableAt (x := p) (by simp))
    have h2 := (hf'.mdifferentiableAt (x := p) (by simp)).mul
      (hg'.mdifferentiableAt (x := p) (by simp))
    rw [← pathDeriv_quaternion_mul (hf.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)),
      ← pathDeriv_quaternion_mul (hf'.mdifferentiableAt (by simp))
        (hg'.mdifferentiableAt (by simp))]
    exact pathDeriv_add (f := fun s z => f s z * g s z) (g := fun s z => f' s z * g' s z) h1 h2 ξ
  have hV1 := contMDiff_pathDeriv (f := fun s z => imQ (v s z)) he hV h
  have hM1 := contMDiff_pathDeriv (f := fun _ z => imQ (direction he u z)) he hM h
  have hA1 := contMDiff_pathDeriv he hσ.contMDiff h
  have h1 : (fun s z => pathDeriv e (fun s z => imQ (v s z)) s z h * σ s z +
      imQ (v s z) * pathDeriv e σ s z h) = fun s z => pathDeriv e σ s z h * imQ (direction he u z) +
        σ s z * pathDeriv e (fun _ z => imQ (direction he u z)) s z h :=
    funext fun s => funext fun z => pathDeriv_line hn hv hσ.contMDiff hσ.imQ_mul (s, z) h
  have h2 := congrArg (fun f => pathDeriv e f p.1 p.2 ξ) h1
  have h3 : pathDeriv e (fun s z => pathDeriv e σ s z h) p.1 p.2 ξ =
      pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 ξ h := by
    have h4 := pathDeriv_comp (e := e) (f := fun s z => derivMap e σ (s, z))
      (g := ContinuousLinearMap.apply ℝ ℍ[ℝ] h) (t := p.1) (y := p.2)
      (hAS.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) ξ
    rw [ContinuousLinearMap.fderiv] at h4
    simpa [derivMap_apply] using h4
  have h4 := pathDeriv_line hn hv hN hNv p h
  rw [derivMap_apply] at hh
  rw [hD hV1 hσ.contMDiff hV hA1] at h2
  rw [hD hA1 hM hσ.contMDiff hM1, h0, hh, hξ, h3] at h2
  simp only [mul_zero, zero_mul, zero_add, add_zero] at h2
  rw [_root_.sub_apply, derivMap_apply, mul_sub, sub_mul]
  have h5 := congrArg₂ (· - ·) h4 h2
  simpa only [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub] using h5

/-- The values of the linearised equation are conormal for sections that change along normal vectors
by rotations only. -/
theorem inner_curveOperator_eq_zero
    (hN0 : ∀ a, imQ (v p.1 p.2) * a = a * imQ (direction he u p.2) →
      ⟪derivMap e N p (normalVector e σ p.1 p.2 a), a⟫ = 0) {a b : ℍ[ℝ]}
    (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2))
    (hb : imQ (v p.1 p.2) * b = b * imQ (direction he u p.2)) :
    ⟪curveOperator he u P B σ N p.1 p.2, star (normalVector e σ p.1 p.2 a) * b⟫ = 0 := by
  have hp' := interior_subset hp
  have h1 := curveOperator_eq_sum hn hv hσ h0 hp hNv
  have h2 := fun h hh => imQ_mul_second hn hv hσ h0 hp hN hNv (h := h) hh
  have h3 := fun a ha => inner_pathDeriv_derivMap_eq_zero hn hn1 hv hv1 hσ h0 hp
    (normalVector e σ p.1 p.2 (N p.1 p.2)) (a := a) ha
  generalize pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2
    (normalVector e σ p.1 p.2 (N p.1 p.2)) = S at h1 h2 h3
  rw [h1, normalVector_eq_adjoint]
  refine inner_sum_star_unit_mul_eq_zero (A := derivMap e σ p) (L := derivMap e N p - S) (hv1 _ _)
    (hn1 _) (hσ.imQ_mul_derivMap hn hv h0) (hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 hp')
    (fun a h => ContinuousLinearMap.adjoint_inner_left _ _ _) (fun a ha => ?_) h2 (fun a ha => ?_)
    ha hb
  · rw [← normalVector_eq_adjoint]
    exact hσ.norm_normalVector h0 hp' ha
  · rw [← normalVector_eq_adjoint, _root_.sub_apply, inner_sub_left, hN0 a ha,
      h3 a ha, sub_zero]

end Second

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The rule of Leibniz for the values of linear maps. -/
theorem pathDeriv_clm_apply {A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {f : ℝ → Y → ℍ[ℝ]}
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun p : ℝ × Y => A p.1 p.2) p)
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => f p.1 p.2) p)
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => A s z (f s z)) p.1 p.2 h =
      pathDeriv e A p.1 p.2 h (f p.1 p.2) + A p.1 p.2 (pathDeriv e f p.1 p.2 h) := by
  simpa only [ContinuousLinearMap.id_apply] using pathDeriv_bilin (V := ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (f := A) (g := f) hA hf h

/-- The linearised equation of the curve is smooth. -/
theorem contMDiff_curveOperator
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {N : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2)
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => curveOperator he u P B σ N p.1 p.2 := by
  have h1 := (contMDiff_pathDirac hn hP hN).sub
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp (starQuaternionCLM.contMDiff.comp
      (contMDiff_normalVector (he := he) hσ hN)) |>.clm_apply hB)
  exact h1

include hn hn1 hv hv1 in
/-- Normal fields are constant along the normal vectors, up to rotations. -/
theorem inner_derivMap_normalField (hd : IsRetraction e σ d foot R)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) (h0 : σ p.1 p.2 = 0)
    {a : ℍ[ℝ]} (ha : imQ (v p.1 p.2) * a = a * imQ (direction he u p.2)) :
    ⟪derivMap e (normalField he u v σ d foot η) p (normalVector e σ p.1 p.2 a), a⟫ = 0 := by
  set ξ := normalVector e σ p.1 p.2 a
  have hU : {p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∈ 𝓝 p :=
    (isOpen_lt hσ.continuous.norm continuous_const).mem_nhds (by simp [h0, hd.pos])
  have hf := (hd.contMDiffOn.contMDiffAt hU).mdifferentiableAt (by simp)
  have hfp := hd.eq_self p h0
  -- the function that is constant on the normal discs
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun q : ℝ × Y => η (foot q).1 (foot q).2) p _ :=
    ((hη.mdifferentiableAt (x := foot p) (by simp)).hasMFDerivAt).comp p hf.hasMFDerivAt
  have h2 : (fun q : ℝ × Y => normalField he u v σ d foot η q.1 q.2) =ᶠ[𝓝 p]
      fun q => alphaMap (v q.1 q.2) (direction he u q.2) (η (foot q).1 (foot q).2) := by
    have h3 : {p : ℝ × Y | ‖σ p.1 p.2‖ < d / 3} ∈ 𝓝 p :=
      (isOpen_lt hσ.continuous.norm continuous_const).mem_nhds (by simp [h0, hd.pos])
    filter_upwards [h3] with q hq
    have h4 : tubeCutoff σ d q.1 q.2 = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h5 : 3 * ‖σ q.1 q.2‖ / d ≤ 1 := by
        rw [div_le_one hd.pos]
        have : ‖σ q.1 q.2‖ < d / 3 := hq
        linarith
      linarith
    rw [normalField, spread, h4, one_smul, alphaMap_apply]
  have hA := (contMDiff_alphaMap (he := he) hn hv).mdifferentiableAt (x := p) (by simp)
  have h3 : pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) p.1 p.2 ξ = 0 := by
    rw [pathDeriv_eq_mfderiv (f := fun s z => η (foot (s, z)).1 (foot (s, z)).2) h1]
    refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => η p.1 p.2) (foot p))
      ((hd.mfderiv_apply p (by simp [h0, hd.pos]) ξ).trans ?_)).trans (map_zero _)
    rw [hd.apply_normalVector p.1 p.2 a h0, tangentVector_eq_sum]
    simp
  -- the derivative of the projections
  obtain ⟨A, hAe⟩ : ∃ A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ],
      ∀ s z, A s z = alphaMap (v s z) (direction he u z) := ⟨_, fun _ _ => rfl⟩
  have hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun q : ℝ × Y => A q.1 q.2) p := by
    simp only [hAe]
    exact (contMDiff_alphaMap (he := he) hn hv).mdifferentiableAt (x := p) (by simp)
  have hA1 (s : ℝ) (z : Y) (w : ℍ[ℝ]) (hw : imQ (v s z) * w = w * imQ (direction he u z)) :
      A s z w = w := by
    rw [hAe]
    exact (isProj_alphaMap (hv1 s z) (hn1 z)).map_id w hw
  have hA2 (s : ℝ) (z : Y) (w : ℍ[ℝ]) : A s z (A s z w) = A s z w := by
    refine hA1 s z _ ?_
    rw [hAe]
    exact imQ_mul_alphaPart (hv1 s z) (hn1 z)
  set x := η p.1 p.2
  have hx : A p.1 p.2 x = x := hA1 _ _ _ (hηv _ _)
  have h4 : derivMap e (normalField he u v σ d foot η) p ξ = pathDeriv e A p.1 p.2 ξ x := by
    rw [derivMap_apply, pathDeriv_congr (t := p.1) (y := p.2)
      (g := fun s z => A s z (η (foot (s, z)).1 (foot (s, z)).2))
      (h2.mono fun q hq => hq.trans (by rw [hAe])),
      pathDeriv_clm_apply hA h1.mdifferentiableAt, h3, map_zero, add_zero, Prod.mk.eta, hfp]
  have h5 : A p.1 p.2 (pathDeriv e A p.1 p.2 ξ x) = 0 := by
    have h6 := pathDeriv_clm_apply (e := e) (f := fun _ _ => x) hA mdifferentiableAt_const ξ
    have h7 := pathDeriv_clm_apply (e := e) (f := fun s z => A s z x) hA
      (hA.clm_apply mdifferentiableAt_const) ξ
    simp only [hA2] at h7
    rw [h6] at h7
    have h8 : pathDeriv e (fun _ _ => x) p.1 p.2 ξ = 0 := by
      simp [pathDeriv, frameDeriv_fun_const]
    rw [h8, map_zero, add_zero, hx] at h7
    exact left_eq_add.1 h7
  rw [h4, ← hA1 _ _ a ha, hAe, ← inner_alphaMap, ← hAe, h5, inner_zero_left]

include hn hn1 hv hv1 in
/-- The values of the linearised equation of the curve are conormal. -/
theorem isConormal_curveOperator (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηΩ : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) :
    IsConormal he u v σ (curveOperator he u P B σ (normalField he u v σ d foot η)) := by
  set N := normalField he u v σ d foot η
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2 :=
    (contMDiff_alphaMap (he := he) hn hv).clm_apply hηΩ.1
  have hNv (t : ℝ) (y : Y) : imQ (v t y) * N t y = N t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  have hs (q : ℝ × Y) (hq : σ q.1 q.2 = 0) : spread σ d foot η q.1 q.2 = η q.1 q.2 := by
    have h1 : tubeCutoff σ d q.1 q.2 = 1 := by
      rw [tubeCutoff, hq]
      simp [Real.smoothTransition.one_of_one_le one_le_two]
    rw [spread, h1, one_smul, Prod.mk.eta, hd.eq_self q hq]
  intro t y h0 a b ha hb
  -- the values at the zeros where `η` does not vanish
  let F (q : ℝ × Y) : ℝ := ⟪curveOperator he u P B σ N q.1 q.2,
    star (normalVector e σ q.1 q.2 (alphaPart (v q.1 q.2) (direction he u q.2) a)) *
      alphaPart (v q.1 q.2) (direction he u q.2) b⟫
  have hF : Continuous F := by
    have h1 (c : ℍ[ℝ]) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun q : ℝ × Y => alphaPart (v q.1 q.2) (direction he u q.2) c :=
      (contMDiff_alphaMap (he := he) hn hv).clm_apply contMDiff_const
    exact (contMDiff_curveOperator hn hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
      hN).continuous.inner ((continuous_star.comp (contMDiff_normalVector he hσ.contMDiff
        (N := fun s z => alphaPart (v s z) (direction he u z) a) (h1 a)).continuous).mul
          (h1 b).continuous)
  have hF0 (q : ℝ × Y) (hq : σ q.1 q.2 = 0) (hq' : η q.1 q.2 ≠ 0) : F q = 0 := by
    refine inner_curveOperator_eq_zero hn hn1 hv hv1 hσ hq ?_ hN hNv (fun c hc =>
      inner_derivMap_normalField hn hn1 hv hv1 hd hσ.contMDiff hη hηv hq hc)
        (imQ_mul_alphaPart (hv1 _ _) (hn1 _)) (imQ_mul_alphaPart (hv1 _ _) (hn1 _))
    refine interior_mono ((subset_tsupport _).trans hηΩ.2.2) ?_
    refine (hηΩ.1.continuous.isOpen_support).interior_eq.symm ▸ ?_
    show spread σ d foot η q.1 q.2 ≠ 0
    rwa [hs q hq]
  have hp : F (t, y) = ⟪curveOperator he u P B σ N t y, star (normalVector e σ t y a) * b⟫ := by
    have h1 (c : ℍ[ℝ]) (hc : imQ (v t y) * c = c * imQ (direction he u y)) :
        alphaPart (v t y) (direction he u y) c = c :=
      (isProj_alphaMap (hv1 t y) (hn1 y)).map_id c hc
    simp only [F, h1 a ha, h1 b hb]
  rw [← hp]
  by_cases hc : (t, y) ∈ closure {q : ℝ × Y | σ q.1 q.2 = 0 ∧ η q.1 q.2 ≠ 0}
  · exact closure_minimal (t := F ⁻¹' {0}) (fun q hq => hF0 q hq.1 hq.2)
      (isClosed_singleton.preimage hF) hc
  -- near the other zeros the normal field vanishes
  have hU : {p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∈ 𝓝 (t, y) :=
    (isOpen_lt hσ.contMDiff.continuous.norm continuous_const).mem_nhds (by simp [h0, hd.pos])
  have h1 : ∀ᶠ q in 𝓝 (t, y), N q.1 q.2 = 0 := by
    have h2 : Tendsto foot (𝓝 (t, y)) (𝓝 (t, y)) := by
      have := (hd.contMDiffOn.contMDiffAt hU).continuousAt.tendsto
      rwa [hd.eq_self (t, y) h0] at this
    filter_upwards [hU, h2 (isClosed_closure.isOpen_compl.mem_nhds hc)] with q hq hq'
    have h3 : η (foot q).1 (foot q).2 = 0 := by
      by_contra h
      exact hq' (subset_closure ⟨hd.eq_zero q hq, h⟩)
    have h4 : N q.1 q.2 = alphaMap (v q.1 q.2) (direction he u q.2)
      (tubeCutoff σ d q.1 q.2 • η (foot q).1 (foot q).2) := rfl
    rw [h4, h3, smul_zero, map_zero]
  have h2 : curveOperator he u P B σ N t y = 0 := by
    have h3 : derivMap e N (t, y) = 0 := ContinuousLinearMap.ext fun h => by
      rw [derivMap_apply, pathDeriv_congr (g := fun _ _ => 0) h1]
      simp [pathDeriv, frameDeriv_fun_const]
    have h4 : N t y = 0 := h1.self_of_nhds
    have h5 := pathDirac_eq_add (he := he) (u := u) P N (t, y)
    simp only [h3, h4] at h5
    rw [curveOperator, h4, h5, normalVector_eq_adjoint (t, y), map_zero]
    simp [pathDirac_zero]
  simp only [F, h2, inner_zero_left]

end SeibergWitten.VortexSurface
