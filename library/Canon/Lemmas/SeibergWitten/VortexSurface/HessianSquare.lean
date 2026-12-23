/-
The square of the linearised Seiberg-Witten equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# The square of the linearised equations

The linearised Seiberg-Witten equations on the product and their formal adjoint are equations of
first order with a common symbol, up to signs. We compute their product up to terms of lower order:
it consists of a Laplacian and of products with the one-form of the connection, the spinor and their
derivatives.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_pathHessian`: derivatives of the linearised equations.
* `SeibergWitten.VortexSurface.exists_norm_pathHessian_pathHessian_sub_le`: their square.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

/-- The terms that are linear in the field are additive in all variables. -/
theorem fieldTerm_add_smul (s τ : ℝ) (n n' : Fin 3 → ℝ) (a a' φ φ' : ℍ[ℝ]) (V V' : SpinorPair) :
    fieldTerm s (n + τ • n') (a + τ • a') (φ + τ • φ') (V + τ • V') = fieldTerm s n a φ V +
      τ • (fieldTerm s n' a φ V + fieldTerm s n a' φ' V + fieldTerm s n a φ V') +
      τ ^ 2 • (fieldTerm s n' a' φ' V + fieldTerm s n' a φ V' + fieldTerm s n a' φ' V') +
      τ ^ 3 • fieldTerm s n' a' φ' V' := by
  have h1 : imQ (n + τ • n') = imQ n + τ • imQ n' := by
    rw [← imQCLM_apply, map_add, map_smul]
    rfl
  have h2 : (a + τ • a').im - ((s * (a + τ • a').re : ℝ) : ℍ[ℝ]) =
      (a.im - ((s * a.re : ℝ) : ℍ[ℝ])) + τ • (a'.im - ((s * a'.re : ℝ) : ℍ[ℝ])) := by
    ext <;> simp
    ring
  simp only [fieldTerm_eq_add, h1, h2, massTerm_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.mk_add_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, mul_add, add_mul,
      star_add, star_mul, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
      add_zero, smul_zero]
    module
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.mk_add_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module

/-- **The rule of Leibniz** for the terms that are linear in the field. -/
theorem fderiv_fieldTerm (s : ℝ) (p q : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair) :
    fderiv ℝ (fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair =>
      fieldTerm s p.1 p.2.1 p.2.2.1 p.2.2.2) p q =
        fieldTerm s q.1 p.2.1 p.2.2.1 p.2.2.2 + fieldTerm s p.1 q.2.1 q.2.2.1 p.2.2.2 +
          fieldTerm s p.1 p.2.1 p.2.2.1 q.2.2.2 := by
  have h1 := ((contDiff_fieldTerm s).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt q
  have h2 (c₀ c₁ c₂ c₃ : SpinorPair) :
      HasDerivAt (fun τ : ℝ => c₀ + τ • c₁ + τ ^ 2 • c₂ + τ ^ 3 • c₃) c₁ 0 := by
    have h3 := ((((hasDerivAt_id (0 : ℝ)).smul_const c₁).const_add c₀).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const c₂)).add ((hasDerivAt_pow 3 (0 : ℝ)).smul_const c₃)
    simpa using! h3
  exact HasDerivAt.unique h1 ((h2 _ _ _ _).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun τ => fieldTerm_add_smul s τ p.1 q.1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2))

/-- The terms that are linear in the field, as a linear map. -/
def fieldMap (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) : SpinorPair →ₗ[ℝ] SpinorPair where
  toFun := fieldTerm s n a φ
  map_add' V W := by
    rw [fieldTerm_eq_add, fieldTerm_eq_add, fieldTerm_eq_add, map_add, add_add_add_comm]
    congr 1
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp [mul_add, add_mul]))
  map_smul' c V := by
    rw [fieldTerm_eq_add, fieldTerm_eq_add, map_smul, RingHom.id_apply, smul_add]
    congr 1
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp [smul_comm c]))

theorem fieldMap_apply (s : ℝ) (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) :
    fieldMap s n a φ V = fieldTerm s n a φ V := rfl

variable {s : ℝ} (hs : s = 1 ∨ s = -1)

include hs

/-- The size of the terms that are linear in the field, for any direction. -/
theorem norm_fieldTerm_le_mul (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) :
    ‖fieldTerm s n a φ V‖ ≤ ‖imQ n‖ * (‖a‖ + ‖φ‖) * ‖V‖ := by
  obtain ⟨-, -, h3, -, -⟩ := sideValue_eq hs a
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [fieldTerm_eq_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_massTerm, WithLp.norm_toLp_snd, h3, norm_smul, norm_mul, norm_mul, norm_mul, norm_smul,
    norm_neg, hs1, norm_star, norm_sideValue hs, Real.norm_of_nonneg one_half_pos.le]
  have h2 := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ V)
    (by positivity : 0 ≤ ‖a‖ * ‖imQ n‖)
  have h5 : 0 ≤ ‖a‖ * ‖imQ n‖ * ‖V.snd‖ := by positivity
  linarith

/-- The second derivatives in the square. -/
theorem sum_pathSymbol_pathSymbol (V : Fin 4 → Fin 4 → SpinorPair) :
    ∑ j, pathSymbol (-s) (unit j) (∑ k, pathSymbol s (unit k) (V j k)) = -∑ k, V k k +
      (1 / 2 : ℝ) • ∑ j, ∑ k, pathSymbol (-s) (unit j) (pathSymbol s (unit k) (V j k - V k j)) := by
  have h1 (j k : Fin 4) (x : SpinorPair) : pathSymbol (-s) (unit k) (pathSymbol s (unit j) x) =
      -pathSymbol (-s) (unit j) (pathSymbol s (unit k) x) -
        (2 * if j = k then 1 else 0 : ℝ) • x := by
    have h2 := pathSymbol_pathSymbol_add hs (unit j) (unit k) x
    rw [inner_unit] at h2
    linear_combination (norm := module) h2
  simp only [← symbolBilin_apply] at h1 ⊢
  simp only [map_sum, map_sub]
  have h4 : ∑ j, ∑ k, symbolBilin (-s) (unit j) (symbolBilin s (unit k) (V k j)) =
      -(∑ j, ∑ k, symbolBilin (-s) (unit j) (symbolBilin s (unit k) (V j k))) -
        (2 : ℝ) • ∑ k, V k k := by
    rw [Finset.sum_comm]
    have h5 : ∑ j, ∑ k, (2 * if j = k then 1 else 0 : ℝ) • V j k = (2 : ℝ) • ∑ k, V k k := by
      simp [Finset.smul_sum]
    rw [← h5, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => h1 j k _
  simp only [Finset.sum_sub_distrib, h4]
  module

/-- The terms of the square. -/
private theorem square_eq (Z : SpinorPair →L[ℝ] SpinorPair) (F F' : SpinorPair →ₗ[ℝ] SpinorPair)
    (G : Fin 4 → SpinorPair) (H V₁ : Fin 4 → SpinorPair) (V L : SpinorPair)
    (V₂ : Fin 4 → Fin 4 → SpinorPair) :
    ∑ j, pathSymbol (-s) (unit j) (∑ k, pathSymbol s (unit k) (V₂ j k) + H j +
        (G j + F (V₁ j))) + L +
        F' (∑ k, pathSymbol s (unit k) (V₁ k) + Z V + F V) -
      ((∑ k, (pathSymbol (-s) (unit k) (F (V₁ k)) + F' (pathSymbol s (unit k) (V₁ k)))) +
        (∑ k, pathSymbol (-s) (unit k) (G k)) + F' (F V) - ∑ k, V₂ k k) =
      (1 / 2 : ℝ) • ∑ j, ∑ k, pathSymbol (-s) (unit j) (pathSymbol s (unit k) (V₂ j k - V₂ k j)) +
        ∑ j, pathSymbol (-s) (unit j) (H j) + L + F' (Z V) := by
  have h1 := sum_pathSymbol_pathSymbol hs V₂
  simp only [← symbolBilin_apply, map_add, Finset.sum_add_distrib, map_sum] at h1 ⊢
  rw [h1]
  abel

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The derivatives of the linearised equations.** -/
theorem pathDeriv_pathHessian {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} (s : ℝ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (t : ℝ) (y : Y) (j : Fin 4) :
    pathDeriv e (pathHessian he u s A φ V) t y (unit j) =
      ∑ k, pathSymbol s (unit k) (pathDerivs e V [j, k] t y) +
        (pathDeriv e (fun _ => sliceTerm u 0 he) t y (unit j) (V t y) +
          sliceTerm u 0 he y (pathDeriv e V t y (unit j))) +
        (fieldTerm s (pathDeriv e (fun _ => direction he u) t y (unit j)) (A t y) (φ t y) (V t y) +
          fieldTerm s (direction he u y) (pathDeriv e A t y (unit j)) (pathDeriv e φ t y (unit j))
            (V t y) +
          fieldTerm s (direction he u y) (A t y) (φ t y) (pathDeriv e V t y (unit j))) := by
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u 0 he) :=
    contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩
  have hV1 := hV.mdifferentiableAt (by simp) (x := (t, y))
  have hA1 := hA.mdifferentiableAt (by simp) (x := (t, y))
  have hφ1 := hφ.mdifferentiableAt (by simp) (x := (t, y))
  have hn1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ)
      (fun p : ℝ × Y => direction he u p.2) (t, y) :=
    ((contMDiff_direction he u hu hu0).comp contMDiff_snd).mdifferentiableAt (by simp)
  have hZ1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => sliceTerm u 0 he p.2) (t, y) :=
    (hZ.comp contMDiff_snd).mdifferentiableAt (by simp)
  have h1 : pathDeriv e (fun t y => ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k))) t y
      (unit j) = ∑ k, pathSymbol s (unit k) (pathDerivs e V [j, k] t y) :=
    pathDeriv_sum_clm (fun k => symbolBilin s (unit k))
      (fun k => contMDiff_pathDeriv he hV (unit k)) t y (unit j)
  have h2 := pathDeriv_bilin (e := e) (ContinuousLinearMap.id ℝ (SpinorPair →L[ℝ] SpinorPair))
    (f := fun _ => sliceTerm u 0 he) hZ1 hV1 (unit j)
  have h3 := pathDeriv_comp (e := e) (f := fun t y => (direction he u y, A t y, φ t y, V t y))
    (g := fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × SpinorPair => fieldTerm s p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hn1.prodMk_space (hA1.prodMk_space (hφ1.prodMk_space hV1)))
    ((contDiff_fieldTerm s).differentiable (by simp) _) (unit j)
  rw [fderiv_fieldTerm, pathDeriv_prodMk hn1 (hA1.prodMk_space (hφ1.prodMk_space hV1)),
    pathDeriv_prodMk hA1 (hφ1.prodMk_space hV1), pathDeriv_prodMk hφ1 hV1] at h3
  have h4 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => ∑ k, pathSymbol s (unit k) (pathDeriv e V p.1 p.2 (unit k))) (t, y) :=
    ContMDiff.mdifferentiableAt (ContMDiff.sum fun k _ => (symbolBilin s (unit k)).contMDiff.comp
      (contMDiff_pathDeriv he hV (unit k))) (by simp)
  have h5 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
      (fun p : ℝ × Y => sliceTerm u 0 he p.2 (V p.1 p.2)) (t, y) :=
    ((hZ.comp contMDiff_snd).clm_apply hV).mdifferentiableAt (by simp)
  have h6 := pathDeriv_add (e := e)
    (f := fun t y => ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k)))
    (g := fun t y => sliceTerm u 0 he y (V t y)) h4 h5 (unit j)
  have h7 := pathDeriv_add (e := e) (f := fun t y =>
      ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k)) + sliceTerm u 0 he y (V t y))
    (g := fun t y => fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)) (h4.add h5)
    ((contMDiff_fieldTerm (he := he) hu hu0 hA hφ hV s).mdifferentiableAt (by simp)) (unit j)
  refine h7.trans (congrArg₂ (· + ·) (h6.trans (congrArg₂ (· + ·) h1 h2)) h3)

/-- The terms of lower order in the square of the linearised equations. -/
private theorem pathHessian_pathHessian_sub {s : ℝ} (hs : s = 1 ∨ s = -1) {A φ : ℝ → Y → ℍ[ℝ]}
    {V : ℝ → Y → SpinorPair}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (t : ℝ) (y : Y) :
    pathHessian he u (-s) A φ (pathHessian he u s A φ V) t y -
      ((∑ k, (pathSymbol (-s) (unit k) (fieldTerm s (direction he u y) (A t y) (φ t y)
          (pathDeriv e V t y (unit k))) + fieldTerm (-s) (direction he u y) (A t y) (φ t y)
            (pathSymbol s (unit k) (pathDeriv e V t y (unit k))))) +
        (∑ k, pathSymbol (-s) (unit k) (fieldTerm s (direction he u y)
          (pathDeriv e A t y (unit k)) (pathDeriv e φ t y (unit k)) (V t y))) +
        fieldTerm (-s) (direction he u y) (A t y) (φ t y)
          (fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)) -
        ∑ k, pathDerivs e V [k, k] t y) =
      (1 / 2 : ℝ) • ∑ j, ∑ k, pathSymbol (-s) (unit j) (pathSymbol s (unit k)
          (pathDerivs e V [j, k] t y - pathDerivs e V [k, j] t y)) +
        ∑ j, pathSymbol (-s) (unit j) (pathDeriv e (fun _ => sliceTerm u 0 he) t y (unit j)
          (V t y) + sliceTerm u 0 he y (pathDeriv e V t y (unit j)) + fieldTerm s
            (pathDeriv e (fun _ => direction he u) t y (unit j)) (A t y) (φ t y) (V t y)) +
        sliceTerm u 0 he y (pathHessian he u s A φ V t y) +
        fieldTerm (-s) (direction he u y) (A t y) (φ t y) (sliceTerm u 0 he y (V t y)) := by
  have h7 := square_eq hs (sliceTerm u 0 he y) (fieldMap s (direction he u y) (A t y) (φ t y))
    (fieldMap (-s) (direction he u y) (A t y) (φ t y))
    (fun k => fieldTerm s (direction he u y) (pathDeriv e A t y (unit k))
      (pathDeriv e φ t y (unit k)) (V t y))
    (fun j => pathDeriv e (fun _ => sliceTerm u 0 he) t y (unit j) (V t y) +
      sliceTerm u 0 he y (pathDeriv e V t y (unit j)) + fieldTerm s
        (pathDeriv e (fun _ => direction he u) t y (unit j)) (A t y) (φ t y) (V t y))
    (fun k => pathDeriv e V t y (unit k)) (V t y)
    (sliceTerm u 0 he y (pathHessian he u s A φ V t y)) (fun j k => pathDerivs e V [j, k] t y)
  refine Eq.trans (congrArg (· - _) ?_) h7
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ =>
    congrArg (pathSymbol (-s) (unit j)) ?_) rfl) rfl
  rw [pathDeriv_pathHessian hu hu0 s hA hφ hV, fieldMap_apply]
  abel

omit hu hu0 in
/-- The sum of the bounds of the terms of lower order. -/
private theorem bound_le {C₁ C₂ C₅ C₆ a x S : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h5 : 0 ≤ C₅)
    (h6 : 0 ≤ C₆) (ha : 0 ≤ a) (hx : 0 ≤ x) (hS : 0 ≤ S) :
    8 * C₁ * S + (4 * C₆ * x + C₂ * S + 4 * C₅ * a * x) + C₂ * (S + C₂ * x + a * x) +
      a * (C₂ * x) ≤ (8 * C₁ + 4 * C₆ + 4 * C₅ + 4 * C₂ + C₂ ^ 2) * ((1 + a) * x + S) := by
  have h7 : 0 ≤ 8 * C₁ * ((1 + a) * x) + 4 * C₆ * (a * x + S) + 4 * C₅ * (x + S) +
      C₂ * (4 * x + 2 * (a * x) + 2 * S) + C₂ ^ 2 * (a * x + S) := by positivity
  linarith

/-- **The square of the linearised equations**, up to terms of lower order. -/
theorem exists_norm_pathHessian_pathHessian_sub_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧
    ∀ (s : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → ∀ t y,
        ‖pathHessian he u (-s) A φ (pathHessian he u s A φ V) t y -
          ((∑ k, (pathSymbol (-s) (unit k) (fieldTerm s (direction he u y) (A t y) (φ t y)
              (pathDeriv e V t y (unit k))) + fieldTerm (-s) (direction he u y) (A t y) (φ t y)
                (pathSymbol s (unit k) (pathDeriv e V t y (unit k))))) +
            (∑ k, pathSymbol (-s) (unit k) (fieldTerm s (direction he u y)
              (pathDeriv e A t y (unit k)) (pathDeriv e φ t y (unit k)) (V t y))) +
            fieldTerm (-s) (direction he u y) (A t y) (φ t y)
              (fieldTerm s (direction he u y) (A t y) (φ t y) (V t y)) -
            ∑ k, pathDerivs e V [k, k] t y)‖ ≤
          C * ((1 + (‖A t y‖ + ‖φ t y‖)) * ‖V t y‖ + ∑ k, ‖pathDeriv e V t y (unit k)‖) := by
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u 0 he) :=
    contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pathDerivs_sub_le he SpinorPair
  obtain ⟨C₂, h2⟩ := isCompact_univ.exists_bound_of_continuousOn
    (E := SpinorPair →L[ℝ] SpinorPair) hZ.continuous.continuousOn
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_pathDeriv_le he hZ
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_pathDeriv_le he hN
  have h5 (k : Fin 4) (t : ℝ) (y : Y) :
      ‖imQ (pathDeriv e (fun _ => direction he u) t y (unit k))‖ ≤ ‖imQCLM‖ * C₄ :=
    (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h4 k t y) (norm_nonneg _))
  refine ⟨8 * C₁ + 4 * C₃ + 4 * (‖imQCLM‖ * C₄) + 4 * |C₂| + |C₂| ^ 2, by positivity,
    fun s A φ V hs hA hφ hV t y => ?_⟩
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  rw [pathHessian_pathHessian_sub hu hu0 hs hA hφ hV]
  have hn1 : ‖imQ (direction he u y)‖ = 1 := norm_imQ (dotProduct_direction_self he u (hu0 y))
  have h2' (V : SpinorPair) : ‖sliceTerm u 0 he y V‖ ≤ |C₂| * ‖V‖ :=
    (sliceTerm u 0 he y).le_of_opNorm_le ((h2 y trivial).trans (le_abs_self _)) V
  have h9 (j : Fin 4) (W : SpinorPair) : ‖pathSymbol s (unit j) W‖ = ‖W‖ := by
    rw [norm_pathSymbol hs, norm_unit, one_mul]
  have h9' (j : Fin 4) (W : SpinorPair) : ‖pathSymbol (-s) (unit j) W‖ = ‖W‖ := by
    rw [norm_pathSymbol hs', norm_unit, one_mul]
  set S := ∑ k, ‖pathDeriv e V t y (unit k)‖
  set a := ‖A t y‖ + ‖φ t y‖
  set x := ‖V t y‖
  have ha : 0 ≤ a := by positivity
  have i1 : ‖(1 / 2 : ℝ) • ∑ j, ∑ k, pathSymbol (-s) (unit j) (pathSymbol s (unit k)
      (pathDerivs e V [j, k] t y - pathDerivs e V [k, j] t y))‖ ≤ 8 * C₁ * S := by
    have i2 : ‖∑ j, ∑ k, pathSymbol (-s) (unit j) (pathSymbol s (unit k)
        (pathDerivs e V [j, k] t y - pathDerivs e V [k, j] t y))‖ ≤
          ∑ _j : Fin 4, ∑ _k : Fin 4, C₁ * S := by
      refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => ?_
      rw [h9', h9]
      exact h1 V j k hV t y
    rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at i2
    push_cast at i2
    linarith
  have i2 : ‖∑ j, pathSymbol (-s) (unit j) (pathDeriv e (fun _ => sliceTerm u 0 he) t y (unit j)
      (V t y) + sliceTerm u 0 he y (pathDeriv e V t y (unit j)) + fieldTerm s
        (pathDeriv e (fun _ => direction he u) t y (unit j)) (A t y) (φ t y) (V t y))‖ ≤
          4 * C₃ * x + |C₂| * S + 4 * (‖imQCLM‖ * C₄) * a * x := by
    have i3 : 4 * C₃ * x + |C₂| * S + 4 * (‖imQCLM‖ * C₄) * a * x =
        ∑ j, (C₃ * x + |C₂| * ‖pathDeriv e V t y (unit j)‖ + ‖imQCLM‖ * C₄ * a * x) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [i3]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [h9']
    refine norm_add_le_of_le (norm_add_le_of_le ?_ (h2' _)) ?_
    · exact ContinuousLinearMap.le_of_opNorm_le _ (h3 j t y) _
    · refine (norm_fieldTerm_le_mul hs _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h5 j t y) ha) (norm_nonneg _)
  have i3 : ‖pathHessian he u s A φ V t y‖ ≤ S + |C₂| * x + a * x := by
    refine norm_add_le_of_le (norm_add_le_of_le (norm_sum_le_of_le _ fun k _ => (h9 k _).le)
      (h2' _)) ((norm_fieldTerm_le_mul hs _ _ _ _).trans ?_)
    rw [hn1, one_mul]
  have i4 : ‖fieldTerm (-s) (direction he u y) (A t y) (φ t y) (sliceTerm u 0 he y (V t y))‖ ≤
      a * (|C₂| * x) := by
    refine (norm_fieldTerm_le_mul hs' _ _ _ _).trans ?_
    rw [hn1, one_mul]
    exact mul_le_mul_of_nonneg_left (h2' _) ha
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le i1 i2) ((h2' _).trans
    (mul_le_mul_of_nonneg_left i3 (abs_nonneg _)))) i4).trans ?_
  exact bound_le hC₁ (abs_nonneg _) (by positivity) hC₃ ha (norm_nonneg _) (by positivity)

end SeibergWitten.VortexSurface
