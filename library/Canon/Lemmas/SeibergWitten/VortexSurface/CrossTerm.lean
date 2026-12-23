/-
The part of the linearised Seiberg-Witten equations on the product that is not complex linear.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.RightMultiples

/-!
# The linearised equations that are not complex linear

Multiplication from the right by the unit fields `v` and `n` is a complex structure on variations of
a connection and a spinor. The Dirac operator is complex linear. The other part of the linearised
Seiberg-Witten equations on the product is complex linear up to terms of order zero: one from the
geometry of the three-manifold and the field `v`, which vanishes near orbits without shear, and one
from the part of the spinor that anticommutes. Both are symmetric, so the deformed linearised
equations have the expected formal adjoint.

## Main definition

* `SeibergWitten.VortexSurface.geometryTerm`: the term of the geometry, for fields that move.

## Main results

* `SeibergWitten.VortexSurface.antilinearTerm_eq`: the terms that are not complex linear.
* `SeibergWitten.VortexSurface.exists_antilinearTerm_eq`: their properties for static fields.
* `SeibergWitten.VortexSurface.integral_inner_deformedHessian`: the adjoint of the deformed
  equations.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (he) in
/-- The term of order zero that is not complex linear for the unit field `v`. It acts on
one-forms. -/
def geometryTerm (s : ℝ) (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : SpinorPair →L[ℝ] SpinorPair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ] ∘L
      ((1 / 2 : ℝ) • rightMul (imQ (v t y)) ∘L formDefect he s (fun t y => imQ (v t y)) t y) ∘L
        WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]

section Moving

variable {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hv hv1

/-- **The terms that are not complex linear**: one from the geometry, and one from the part of the
spinor that anticommutes. -/
theorem antilinearTerm_eq
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (s : ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) {V : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) :
    antilinearTerm he u v s A φ V t y = geometryTerm he s v t y (V t y) + massTerm
      (betaPart (v t y) (direction he u y) (φ t y) * imQ (direction he u y)) (V t y) := by
  have hn := contMDiff_direction he u hu hu0
  have hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => imQ (v p.1 p.2))
      (t, y) := (imQCLM.contMDiff.comp hv).mdifferentiable (by simp) _
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (direction he u p.2)) (t, y) :=
    ((imQCLM.contMDiff.comp hn).comp contMDiff_snd).mdifferentiable (by simp) _
  have hV1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).fst)
      (t, y) := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hV2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).snd)
      (t, y) := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hJ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y =>
      turnPair (v p.1 p.2) (direction he u p.2) (V p.1 p.2)) (t, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt
      ((hV1.mul hW).prodMk_space (hV2.mul hN))
  have d2 := pathDeriv_quaternion_mul (e := e) (f := fun s z => (V s z).snd)
    (g := fun _ z => imQ (direction he u z)) (p := (t, y)) hV2 hN
  have w1 := imQ_mul_self_of_dotProduct_self (hv1 t y)
  have w2 : imQ (direction he u y) * imQ (direction he u y) = -1 :=
    imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu0 y))
  refine pair_ext ?_ ?_
  · change (1 / 2 : ℝ) • ((pathHessian he u s A φ V t y).fst +
      (pathHessian he u s A φ (fun s' z => WithLp.toLp 2 ((V s' z).fst * imQ (v s' z),
        (V s' z).snd * imQ (direction he u z))) t y).fst * imQ (v t y)) =
      (1 / 2 : ℝ) • (formDefect he s (fun t y => imQ (v t y)) t y (V t y).fst * imQ (v t y)) +
        (V t y).snd * star (betaPart (v t y) (direction he u y) (φ t y) * imQ (direction he u y))
    rw [fst_pathHessian_mul hV hW (hV2.mul hN)]
    have h6 : star (betaPart (v t y) (direction he u y) (φ t y) * imQ (direction he u y)) =
        (1 / 2 : ℝ) • (star (φ t y * imQ (direction he u y)) + imQ (direction he u y) *
          star (φ t y * imQ (direction he u y)) * imQ (v t y)) := by
      have h7 : imQ (direction he u y) * star (φ t y * imQ (direction he u y)) = star (φ t y) := by
        rw [star_mul, star_imQ, neg_mul, mul_neg, ← mul_assoc, w2, neg_one_mul, neg_neg]
      rw [h7, betaPart, smul_mul_assoc, add_mul, mul_assoc (_ * _), w2, Quaternion.star_smul,
        star_add, mul_neg_one, star_neg, star_mul (imQ _), star_imQ, mul_neg, neg_neg]
    rw [h6, mul_smul_comm, ← smul_add, add_mul, add_mul, mul_assoc (_ - _), w1]
    congr 1
    noncomm_ring
  · change (1 / 2 : ℝ) • ((pathHessian he u s A φ V t y).snd +
      (pathHessian he u s A φ (fun s' z => turnPair (v s' z) (direction he u z) (V s' z)) t y).snd *
        imQ (direction he u y)) = _
    have h1 (k : Fin 4) : pathDeriv e (fun s' z =>
        (turnPair (v s' z) (direction he u z) (V s' z)).snd) t y (unit k) =
          pathDeriv e (fun s' z => (V s' z).snd) t y (unit k) * imQ (direction he u y) +
          (V t y).snd * pathDeriv e (fun _ z => imQ (direction he u z)) t y (unit k) := d2 _
    have h4 : pathDeriv e (fun _ z => imQ (direction he u z)) t y (unit 0) = 0 := by
      rw [pathDeriv_unit_zero, deriv_const]
    have h5 : dirac he u y 0 ((V t y).snd * imQ (direction he u y)) (fun k =>
        frameDeriv e k (fun z => (V t z).snd) y * imQ (direction he u y) +
          (V t y).snd * frameDeriv e k (fun z => imQ (direction he u z)) y) =
        dirac he u y 0 (V t y).snd (fun k => frameDeriv e k (fun z => (V t z).snd) y) *
          imQ (direction he u y) := by
      simpa [spinorSMul] using dirac_gaugeJet he u hu0 y (-Complex.I) 0 (V t y).snd 0
        fun k => frameDeriv e k (fun z => (V t z).snd) y
    have h6 : (turnPair (v t y) (direction he u y) (V t y)).fst = (V t y).fst * imQ (v t y) ∧
      (turnPair (v t y) (direction he u y) (V t y)).snd = (V t y).snd * imQ (direction he u y) :=
      ⟨rfl, rfl⟩
    have h7 (q : ℍ[ℝ]) : q * imQ (direction he u y) * imQ (direction he u y) = -q := by
      rw [mul_assoc, w2, mul_neg_one]
    rw [pathHessian_snd hV, pathHessian_snd hJ]
    simp only [h1, h4, pathDeriv_unit_succ, h5, h6, mul_zero, add_zero, add_mul, sub_mul,
      smul_mul_assoc, h7, ← mul_assoc]
    change _ = 0 + (V t y).fst * _
    rw [betaPart]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h7, neg_mul, mul_neg, ← mul_assoc]
    module

end Moving

/-- The term of order zero on one-forms is symmetric up to a multiplication from the left. -/
private theorem inner_formTerm (y : Y) (p q : ℍ[ℝ]) : ⟪formTerm he y p, q⟫ =
    ⟪p, formTerm he y q⟫ + ⟪imQ (fun i => frameDivergence he i y) * p, q⟫ := by
  have h (i j k : Fin 3) := structureFunction_swap he i j k y
  have h0 (i k : Fin 3) : structureFunction he i i k y = 0 := by linarith [h i i k]
  simp only [Quaternion.inner_def]
  simp [formTerm, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three, frameDivergence,
    h0, h 1 0, h 2 0, h 2 1]
  ring

/-- In a tube without shear the term is complex linear. -/
private theorem formTerm_mul {T : LinearTube e} (hT : ∀ t, T.shear t = 0) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < T.radius) (q : ℍ[ℝ]) :
    formTerm he (T p) (q * imQ ![1, 0, 0]) = formTerm he (T p) q * imQ ![1, 0, 0] := by
  ext <;> simp [formTerm, LinearTube.structureFunction_apply hp, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
    frameDivergence, Fin.sum_univ_three, flow, hT]

private theorem inner_mul_mul (a b p q : ℍ[ℝ]) : ⟪a * p * b, q⟫ = ⟪p, star a * q * star b⟫ := by
  simp only [Quaternion.inner_def]
  simp
  ring

private theorem fst_geometryTerm (v : ℝ → Y → Fin 3 → ℝ) (s t : ℝ) (y : Y) (V : SpinorPair) :
    (geometryTerm he s v t y V).fst =
      (1 / 2 : ℝ) • ((formTerm he y (V.fst * imQ (v t y)) - formTerm he y V.fst * imQ (v t y) +
        ∑ k, ((unit k).im + (s * (unit k).re : ℝ)) * (V.fst *
          pathDeriv e (fun t y => imQ (v t y)) t y (unit k))) * imQ (v t y)) := by
  change (1 / 2 : ℝ) • (formDefect he s (fun t y => imQ (v t y)) t y V.fst * imQ (v t y)) = _
  simp only [formDefect, rightMul, add_apply, sub_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']

private theorem inner_formTerm_mul {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (y : Y) (p q : ℍ[ℝ]) :
    ⟪(formTerm he y (p * imQ a) - formTerm he y p * imQ a) * imQ a, q⟫ =
      ⟪p, (formTerm he y (q * imQ a) - formTerm he y q * imQ a) * imQ a⟫ := by
  have h4 (p : ℍ[ℝ]) : p * imQ a * imQ a = -p := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self ha, mul_neg_one]
  have h5 : ⟪imQ (fun i => frameDivergence he i y) * (p * imQ a), q * imQ a⟫ =
      ⟪imQ (fun i => frameDivergence he i y) * p, q⟫ := by
    rw [← mul_assoc, inner_mul_imQ, h4, inner_neg_right, neg_neg]
  rw [sub_mul, sub_mul, h4, h4, sub_neg_eq_add, sub_neg_eq_add, inner_add_left, inner_add_right,
    inner_mul_imQ, inner_formTerm, inner_formTerm, h5, inner_mul_imQ]
  ring

section Moving

variable {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hv hv1

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of the unit field are orthogonal to it. -/
private theorem star_pathDeriv_mul (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    star (pathDeriv e (fun t y => imQ (v t y)) t y h * imQ (v t y)) =
      -(pathDeriv e (fun t y => imQ (v t y)) t y h * imQ (v t y)) := by
  have hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => imQ (v p.1 p.2)) (t, y) :=
    (imQCLM.contMDiff.comp hv).mdifferentiableAt (by simp)
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, pathDeriv e (fun t y => imQ (v t y)) t y h = imQ m := ⟨_, by
    refine (pathDeriv_comp (f := v) (hv.mdifferentiableAt (by simp)) imQCLM.differentiableAt
      h).trans ?_
    rw [imQCLM.fderiv]
    rfl⟩
  have h3 := pathDeriv_quaternion_mul (e := e) (f := fun t y => imQ (v t y))
    (g := fun t y => imQ (v t y)) (p := (t, y)) hq hq h
  have h4 : (fun t y => imQ (v t y) * imQ (v t y)) = fun _ _ => (-1 : ℍ[ℝ]) :=
    funext₂ fun t y => imQ_mul_self_of_dotProduct_self (hv1 t y)
  have h5 : pathDeriv e (fun _ _ => (-1 : ℍ[ℝ])) t y h = 0 := by
    simp [pathDeriv, frameDeriv_fun_const]
  rw [h4, h5, hm] at h3
  rw [hm, star_mul, star_imQ, star_imQ, neg_mul_neg]
  exact eq_neg_of_add_eq_zero_right h3.symm

/-- The formal adjoint of the term. -/
theorem inner_geometryTerm (s t : ℝ) (y : Y) (V W : SpinorPair) :
    ⟪geometryTerm he s v t y V, W⟫ = ⟪V, geometryTerm he (-s) v t y W⟫ := by
  have h2 (k : Fin 4) (p q : ℍ[ℝ]) : ⟪((unit k).im + (s * (unit k).re : ℝ)) *
      (p * pathDeriv e (fun t y => imQ (v t y)) t y (unit k)) * imQ (v t y), q⟫ =
        ⟪p, ((unit k).im + (-s * (unit k).re : ℝ)) *
          (q * pathDeriv e (fun t y => imQ (v t y)) t y (unit k)) * imQ (v t y)⟫ := by
    have h4 : star ((unit k).im + (s * (unit k).re : ℝ)) =
        -((unit k).im + (-s * (unit k).re : ℝ)) := by
      ext <;> simp [mul_comm]
    rw [← mul_assoc _ p, mul_assoc (_ * p), inner_mul_mul, star_pathDeriv_mul hv hv1, h4, neg_mul,
      neg_mul_neg, ← mul_assoc _ q, mul_assoc (_ * q)]
  change ⟪(geometryTerm he s v t y V).fst, W.fst⟫ + ⟪0, W.snd⟫ =
    ⟪V.fst, (geometryTerm he (-s) v t y W).fst⟫ + ⟪V.snd, 0⟫
  rw [inner_zero_left, inner_zero_right, fst_geometryTerm, fst_geometryTerm, real_inner_smul_left,
    real_inner_smul_right, add_mul, add_mul, inner_add_left, inner_add_right,
    inner_formTerm_mul (hv1 t y), Finset.sum_mul, Finset.sum_mul, sum_inner, inner_sum]
  exact congrArg (fun x => 1 / 2 * (_ + x) + 0) (Finset.sum_congr rfl fun k _ => h2 k _ _)

end Moving

section Static

variable {v : Y → Fin 3 → ℝ}

/-- For static fields the term is static, and the same for both signs. -/
private theorem geometryTerm_static (s t : ℝ) (y : Y) :
    geometryTerm he s (fun _ => v) t y = geometryTerm he 0 (fun _ => v) 0 y := by
  refine ContinuousLinearMap.ext fun V => pair_ext ?_ rfl
  have h (k : Fin 3) : (unit k.succ).re = 0 := by fin_cases k <;> rfl
  simp only [fst_geometryTerm, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, pathDeriv_unit_succ,
    deriv_const, h, mul_zero]

end Static

section Tube

variable {v : ℝ → Y → Fin 3 → ℝ} {b : Y → Fin 3 → ℝ} {T : LinearTube e}

/-- In a tube without shear the term of the geometry is zero. -/
theorem geometryTerm_eq_zero
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hT : ∀ t, T.IsAdapted he u (v t) b) (hT0 : ∀ t, T.shear t = 0) (s t : ℝ) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < T.radius) : geometryTerm he s v t (T p) = 0 := by
  refine ContinuousLinearMap.ext fun V => pair_ext ?_ rfl
  have h1 (k : Fin 3) : frameDeriv e k (fun z => imQ (v t z)) (T p) = 0 :=
    LinearTube.frameDeriv_eq_zero ((imQCLM.contMDiff.comp (hv.comp
      (contMDiff_const.prodMk contMDiff_id))).mdifferentiableAt (by simp))
      (fun p hp => congrArg imQ ((hT t).field_eq p hp)) hp k
  rw [fst_geometryTerm, (hT t).field_eq p hp, formTerm_mul hT0 hp]
  simp [Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, pathDeriv_unit_succ, h1,
    fun t => (hT t).field_eq p hp]

end Tube

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The term comes to rest if the unit field does. -/
theorem isSteady_geometryTerm [CompactSpace Y] [T2Space Y] {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSteady e v) (s : ℝ) : IsSteady e (geometryTerm he s v) := by
  have h1 : IsSteady e fun t y => imQ (v t y) := hv.clm he imQCLM
  have h2 : IsSteady e fun t y => rightMul (imQ (v t y)) :=
    IsSteady.clm (G := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he h1 rightMul
  have h3 := (h2.bilin he (isSteady_formDefect (he := he) hu hu0 h1 s)
    (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ])).clm he ((1 / 2 : ℝ) • .id ℝ _)
  exact (h3.clm he ((ContinuousLinearMap.compL ℝ SpinorPair ℍ[ℝ] ℍ[ℝ]).flip
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]))).clm he (.compL ℝ SpinorPair ℍ[ℝ] SpinorPair
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]))

variable {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hv

private theorem contMDiff_geometryTerm :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (geometryTerm he 0 (fun _ => v) 0) := by
  have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  have h2 := (contMDiff_formDefect (he := he) hu hu0 (g := fun _ y => imQ (v y))
    (h1.comp contMDiff_snd) 0).comp h0
  refine contMDiff_clm_of_apply fun V => ?_
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ ℍ[ℝ] ℍ[ℝ]
  have h3 := contMDiff_bilin (.mul ℝ ℍ[ℝ]) (h2.clm_apply (contMDiff_const (c := V.fst))) h1
  exact (L.contMDiff.comp (contMDiff_bilin (.lsmul ℝ ℝ) (contMDiff_const (c := (1 / 2 : ℝ)))
    h3)).congr fun y => rfl

include hv1

/-- **The terms that are not complex linear** for static fields: a symmetric one of order zero that
vanishes near orbits without shear, and one from the part of the spinor that anticommutes. -/
theorem exists_antilinearTerm_eq : ∃ Z : Y → SpinorPair →L[ℝ] SpinorPair,
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z ∧
    (∀ y V W, ⟪Z y V, W⟫ = ⟪V, Z y W⟫) ∧
    (∀ (T : LinearTube e) (b : Y → Fin 3 → ℝ), T.IsAdapted he u v b → (∀ t, T.shear t = 0) →
      ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → Z (T p) = 0) ∧
    ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (p : ℝ × Y),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2) p →
      antilinearTerm he u (fun _ => v) s A φ V p.1 p.2 = Z p.2 (V p.1 p.2) +
        massTerm (betaPart (v p.2) (direction he u p.2) (φ p.1 p.2) * imQ (direction he u p.2))
          (V p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  refine ⟨geometryTerm he 0 (fun _ => v) 0, contMDiff_geometryTerm hu hu0 hv, fun y V W => ?_,
    fun _ _ hT hT0 _ hp => geometryTerm_eq_zero h1 (fun _ => hT) hT0 0 0 hp, fun s A φ V p hV => ?_⟩
  · rw [inner_geometryTerm (v := fun _ => v) h1 fun _ => hv1, neg_zero]
  · rw [antilinearTerm_eq (v := fun _ => v) h1 (fun _ => hv1) hu hu0 s A φ hV, geometryTerm_static]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The formal adjoint** of the deformed linearised equations. -/
theorem integral_inner_deformedHessian {A φ : ℝ → Y → ℍ[ℝ]} {V U : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (δ : ℝ) (hV : IsTestField Set.univ V)
    (hU : IsTestField Set.univ U) (s : ℝ) :
    ∫ p : ℝ × Y, ⟪deformedHessian he u (fun _ => v) s A φ θ δ V p.1 p.2, U p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, deformedHessian he u (fun _ => v) (-s) A φ θ δ U p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨Z, hZ, hZs, -, h⟩ := exists_antilinearTerm_eq (he := he) hu hu0 hv hv1
  set χ : ℝ × Y → ℍ[ℝ] := fun p =>
    betaPart (v p.2) (direction he u p.2) (φ p.1 p.2) * imQ (direction he u p.2) with hχ
  set g : ℝ × Y → ℝ := fun p => θ p.1 * ⟪Z p.2 (V p.1 p.2) + massTerm (χ p) (V p.1 p.2) +
    WithLp.toLp 2 (0, δ • (V p.1 p.2).snd), U p.1 p.2⟫ with hg
  have hN : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp ((contMDiff_direction he u hu hu0).continuous.comp continuous_snd)
  have hW : Continuous fun p : ℝ × Y => imQ (v p.2) :=
    imQCLM.continuous.comp (hv.continuous.comp continuous_snd)
  have hχc : Continuous χ :=
    ((hφ.continuous.add ((hW.mul hφ.continuous).mul hN)).const_smul (1 / 2 : ℝ)).mul hN
  have hI {f : ℝ × Y → SpinorPair} (hf : Continuous f) :
      Integrable (fun p => ⟪f p, U p.1 p.2⟫) (volume.prod (frameVolume e)) :=
    (hf.inner hU.1.continuous).integrable_of_hasCompactSupport
      (hU.2.1.mono fun p hp h0 => hp (by simp [h0]))
  have hgI : Integrable g (volume.prod (frameVolume e)) := by
    have h1 : Continuous fun p : ℝ × Y => θ p.1 • (Z p.2 (V p.1 p.2) + massTerm (χ p) (V p.1 p.2) +
        (WithLp.toLp 2 (0, δ • (V p.1 p.2).snd) : SpinorPair)) :=
      (hθ.continuous.comp continuous_fst).smul
        ((((hZ.continuous.comp continuous_snd).clm_apply hV.1.continuous).add
          ((massTerm.continuous.comp hχc).clm_apply hV.1.continuous)).add
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
              (continuous_const.prodMk (((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp
                hV.1.continuous).const_smul δ))))
    exact (hI h1).congr (ae_of_all _ fun p => real_inner_smul_left _ _ _)
  have h1 (p : ℝ × Y) : ⟪deformedHessian he u (fun _ => v) s A φ θ δ V p.1 p.2, U p.1 p.2⟫ =
      ⟪pathHessian he u s A φ V p.1 p.2, U p.1 p.2⟫ - g p := by
    rw [deformedHessian, h s A φ V p (hV.1.mdifferentiableAt (by simp)), inner_sub_left,
      real_inner_smul_left]
  have h2 (p : ℝ × Y) : ⟪V p.1 p.2, deformedHessian he u (fun _ => v) (-s) A φ θ δ U p.1 p.2⟫ =
      ⟪V p.1 p.2, pathHessian he u (-s) A φ U p.1 p.2⟫ - g p := by
    rw [deformedHessian, h (-s) A φ U p (hU.1.mdifferentiableAt (by simp)), inner_sub_right,
      real_inner_smul_right, hg]
    simp only [inner_add_left, inner_add_right, hZs, inner_massTerm]
    simp [WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right, hχ]
  have h3 := contMDiff_pathHessian (he := he) hu hu0 hA hφ hV.1 s
  have h4 := contMDiff_pathHessian (he := he) hu hu0 hA hφ hU.1 (-s)
  have h5 : Integrable (fun p : ℝ × Y => ⟪V p.1 p.2, pathHessian he u (-s) A φ U p.1 p.2⟫)
      (volume.prod (frameVolume e)) :=
    (hV.1.continuous.inner h4.continuous).integrable_of_hasCompactSupport
      (hV.2.1.mono fun p hp h0 => hp (by simp [h0]))
  simp only [h1, h2]
  rw [integral_sub (hI h3.continuous) hgI, integral_sub h5 hgI,
    integral_inner_pathHessian (he := he) hu hu0 hA hφ hV hU s]

end SeibergWitten.VortexSurface
