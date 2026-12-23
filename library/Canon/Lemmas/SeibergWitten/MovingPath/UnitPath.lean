/-
Derivatives of Clifford elements that change in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# Derivatives of moving Clifford elements

The connection on the spinors over the product of the line with a three-manifold gives one on the
Clifford elements. Its derivatives are bounded by the ordinary ones.

## Main definitions

* `SeibergWitten.MovingPath.unitPath he i q`: the covariant derivative of moving Clifford elements.

## Main results

* `SeibergWitten.MovingPath.covariantPath_mul`: the rule of Leibniz for Clifford multiplication.
* `SeibergWitten.MovingPath.covariantLaplacian_mul_mul`: the Laplacian of a product.
* `SeibergWitten.MovingPath.exists_derivSize_unitPath_le`: the bounds.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The covariant derivative of a path of fields of Clifford elements. -/
def unitPath (i : Option (Fin 3)) (q : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  pathDeriv e i q t y + (leftForm he i y * q t y - q t y * leftForm he i y)

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y} {a : ℝ → Y → Fin 3 → ℝ} {f p q : ℝ → Y → ℍ[ℝ]}

theorem unitPath_const (i : Option (Fin 3)) (q : Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    unitPath he i (fun _ => q) t y = unitDeriv he i q y := by
  cases i with
  | none => simp [unitPath, unitDeriv, pathDeriv, leftForm]
  | some i => rfl

theorem isSmoothFunctionFamily_unitPath (hq : IsSmoothFunctionFamily q) (i : Option (Fin 3)) :
    IsSmoothFunctionFamily (unitPath he i q) :=
  (hq.pathDeriv he i).add ((isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (LargeField.isSmoothFunctionFamily_const (contMDiff_leftForm i)) hq).sub
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq
        (LargeField.isSmoothFunctionFamily_const (contMDiff_leftForm i))))

theorem unitPath_congr {t : ℝ} {y : Y} (h : ∀ᶠ x in 𝓝 (t, y), p x.1 x.2 = q x.1 x.2)
    (i : Option (Fin 3)) : unitPath he i p t y = unitPath he i q t y := by
  rw [unitPath, unitPath, pathDeriv_congr h, h.self_of_nhds]

/-- The rule of Leibniz for Clifford elements. -/
theorem unitPath_mul (hp : IsSmoothFunctionFamily p) (hq : IsSmoothFunctionFamily q)
    (i : Option (Fin 3)) : unitPath he i (fun t y => p t y * q t y) =
      fun t y => unitPath he i p t y * q t y + p t y * unitPath he i q t y := by
  funext t y
  have h := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq i)
    t) y
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp only [unitPath, h]
  noncomm_ring

/-- **The rule of Leibniz for Clifford multiplication.** -/
theorem covariantPath_mul (hq : IsSmoothFunctionFamily q) (hf : IsSmoothFunctionFamily f)
    (i : Option (Fin 3)) : covariantPath he u a i (fun t y => q t y * f t y) =
      fun t y => unitPath he i q t y * f t y + q t y * covariantPath he u a i f t y := by
  funext t y
  have h := congrFun (congrFun (pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hf i)
    t) y
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp only [covariantPath, unitPath, h]
  noncomm_ring

/-- The derivative of a field of units anticommutes with it. -/
theorem unitPath_mul_of_mul_self (hq : IsSmoothFunctionFamily q) {t : ℝ} {y : Y}
    (h : ∀ᶠ x in 𝓝 (t, y), q x.1 x.2 * q x.1 x.2 = -1) (i : Option (Fin 3)) :
    unitPath he i q t y * q t y = -(q t y * unitPath he i q t y) := by
  have h1 := congrFun (congrFun (unitPath_mul (he := he) hq hq i) t) y
  have h2 : unitPath he i (fun _ _ => (-1 : ℍ[ℝ])) t y = 0 := by
    rw [unitPath, pathDeriv_const]
    simp
  rw [unitPath_congr (q := fun _ _ => -1) h, h2] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- The Laplacian of `q f n` for moving Clifford elements `q`. -/
theorem covariantLaplacian_mul_mul (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (ha : IsSmoothFunctionFamily a)
    (hq : IsSmoothFunctionFamily q) (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    covariantLaplacian he u a (fun t y => q t y * f t y * imQ (direction he u y)) t y =
      q t y * covariantLaplacian he u a f t y * imQ (direction he u y) +
        ∑ i, (unitPath he i (unitPath he i q) t y * f t y +
          (2 : ℝ) • (unitPath he i q t y * covariantPath he u a i f t y)) *
            imQ (direction he u y) := by
  have hm {q f : ℝ → Y → ℍ[ℝ]} (hq : IsSmoothFunctionFamily q) (hf : IsSmoothFunctionFamily f) :
      IsSmoothFunctionFamily fun t y => q t y * f t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hf
  have hd (i : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath hdir ha i hf
  have h1 (i : Option (Fin 3)) := isSmoothFunctionFamily_unitPath (he := he) hq i
  simp only [covariantLaplacian, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantPath_mul_direction hdir hn i (hm hq hf), covariantPath_mul hq hf,
    covariantPath_mul_direction hdir hn i ((hm (h1 i) hf).add (hm hq (hd i))),
    covariantPath_add i (hm (h1 i) hf) (hm hq (hd i)), covariantPath_mul (h1 i) hf,
    covariantPath_mul hq (hd i), two_smul]
  noncomm_ring

/-- **The bounds**, uniform over all moving Clifford elements. -/
theorem exists_derivSize_unitPath_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ q : ℝ → Y → ℍ[ℝ], IsSmoothFunctionFamily q → ∀ (i : Option (Fin 3)) t y,
      derivSize e k (unitPath he i q) t y ≤ C * derivSize e (k + 1) q t y := by
  choose K hK h using fun i => exists_derivSize_const_le he (contMDiff_leftForm (he := he) i) k
  let B := ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  have hB : 0 ≤ (2 ^ (k + 1) - 1) * ‖B‖ :=
    mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) B.opNorm_nonneg
  refine ⟨1 + (2 ^ (k + 1) - 1) * ‖B‖ * ∑ i, K i, add_nonneg zero_le_one (mul_nonneg hB
    (Finset.sum_nonneg fun i _ => hK i)), fun q hq i t y => ?_⟩
  have hl : IsSmoothFunctionFamily fun _ : ℝ => leftForm he i :=
    LargeField.isSmoothFunctionFamily_const (contMDiff_leftForm i)
  have h1 := derivSize_add_le he k (hq.pathDeriv he i) (isSmoothFunctionFamily_bilin B hl hq) t y
  refine h1.trans ?_
  rw [add_mul, one_mul, mul_assoc]
  refine add_le_add (derivSize_pathDeriv_le k q i t y)
    ((derivSize_bilin_le he B k hl hq t y).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      ((h i t y).trans (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i)))
      (derivSize_mono k.le_succ q t y) (derivSize_nonneg _ _ _ _)
      (Finset.sum_nonneg fun i _ => hK i)) hB))

end SeibergWitten.MovingPath
