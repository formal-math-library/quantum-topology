/-
Commutators of vector fields on a line times a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.VectorDerivative

/-!
# Commutators of vector fields

Vector fields on the product of a line with a framed three-manifold are functions with values in
the quaternions. We show that the commutator of the derivatives along two of them is the derivative
along a third one, with bounded derivatives if the two fields have bounded derivatives.

## Main definitions

* `SeibergWitten.VortexSurface.unitCommutator`: commutators of the frame.
* `SeibergWitten.VortexSurface.fieldCommutator`: commutators of vector fields.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_fieldCommutator`: the commutator of the derivatives.
* `SeibergWitten.VortexSurface.HasBoundedDerivs.fieldCommutator`: its derivatives are bounded.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

/-- The commutators of the vector fields of the frame of the product. -/
def unitCommutator (j k : Fin 4) (y : Y) : ℍ[ℝ] :=
  Fin.cases 0 (fun j => Fin.cases 0 (fun k => ∑ l, structureFunction he j k l y • unit l.succ) k) j

/-- They are the commutators of the derivatives. -/
theorem pathDerivs_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) (j k : Fin 4)
    (t : ℝ) (y : Y) : pathDerivs e f [j, k] t y - pathDerivs e f [k, j] t y =
      pathDeriv e f t y (unitCommutator he j k y) := by
  have h1 (j : Fin 3) : pathDerivs e f [0, j.succ] t y = pathDerivs e f [j.succ, 0] t y := by
    simp only [pathDerivs, pathDeriv_unit_zero, pathDeriv_unit_succ]
    exact deriv_frameDeriv hf j t y
  rw [← pathDerivHom_apply]
  cases j using Fin.cases with
  | zero => cases k using Fin.cases <;> simp [unitCommutator, h1]
  | succ j =>
    cases k using Fin.cases with
    | zero => simp [unitCommutator, h1]
    | succ k =>
      have h2 : pathDerivs e f [j.succ, k.succ] t y - pathDerivs e f [k.succ, j.succ] t y =
          ∑ l, structureFunction he j k l y • frameDeriv e l (f t) y := by
        simp only [pathDerivs, pathDeriv_unit_succ]
        exact frameDeriv_frameDeriv_sub he j k (IsSmoothFunctionFamily.contMDiff hf t) y
      simp [h2, unitCommutator, pathDerivHom_apply, pathDeriv_unit_succ]

/-- The commutators are smooth. -/
theorem contMDiff_unitCommutator (j k : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (unitCommutator he j k) := by
  have h0 (q : ℍ[ℝ]) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun _ : Y => q := contMDiff_const
  cases j using Fin.cases with
  | zero => exact h0 0
  | succ j =>
    cases k using Fin.cases with
    | zero => exact h0 0
    | succ k =>
      change ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ l, structureFunction he j k l y • unit l.succ
      exact contMDiff_finsetSum fun l _ =>
        (contMDiff_structureFunction he j k l).smul (h0 (unit l.succ))

section Bilinear

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

include he

/-- Products of functions with bounded derivatives. -/
theorem HasBoundedDerivs.bilin [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {f : ℝ → Y → V}
    {g : ℝ → Y → V'} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g)
    (B : V →L[ℝ] V' →L[ℝ] W) : HasBoundedDerivs e fun t y => B (f t y) (g t y) :=
  (hf.prodMk he hg).comp he (Φ := fun p : V × V' => B p.1 p.2) (by fun_prop)

/-- Finite sums of functions with bounded derivatives. -/
theorem HasBoundedDerivs.sum [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → W}
    (hf : ∀ i, HasBoundedDerivs e (f i)) : HasBoundedDerivs e fun t y => ∑ i, f i t y :=
  (HasBoundedDerivs.pi he hf).comp he (Φ := fun x => ∑ i, x i) (by fun_prop)

/-- The derivative along a field with bounded derivatives. -/
theorem HasBoundedDerivs.pathDeriv_field [FiniteDimensional ℝ W] {f : ℝ → Y → W} {b : ℝ → Y → ℍ[ℝ]}
    (hf : HasBoundedDerivs e f) (hb : HasBoundedDerivs e b) :
    HasBoundedDerivs e fun t y => VortexSurface.pathDeriv e f t y (b t y) := by
  have h1 (t : ℝ) (y : Y) := pathDeriv_eq_sum (e := e) f t y (b t y)
  simp only [h1]
  exact .sum he fun k => ((hb.comp he (innerSL ℝ (unit k)).contDiff).bilin he (hf.pathDeriv he k)
    (ContinuousLinearMap.lsmul ℝ ℝ))

/-- The derivative of the derivative along a field. -/
theorem pathDeriv_pathDeriv_field {f : ℝ → Y → W} {b : ℝ → Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => b p.1 p.2) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : pathDeriv e (fun t y => pathDeriv e f t y (b t y)) t y h =
      pathDeriv e f t y (pathDeriv e b t y h) +
        ∑ l, ∑ i, (⟪unit l, b t y⟫ * ⟪unit i, h⟫) • pathDerivs e f [i, l] t y := by
  set B : ℍ[ℝ] →L[ℝ] (Fin 4 → W) →L[ℝ] W := ∑ l, (ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp
    (innerSL ℝ (unit l)) (ContinuousLinearMap.proj l) with hB
  have hB' (q : ℍ[ℝ]) (x : Fin 4 → W) : B q x = ∑ l, ⟪unit l, q⟫ • x l := by
    simp [hB]
  have h1 : (fun t y => pathDeriv e f t y (b t y)) =
      fun t y => B (b t y) fun l => pathDeriv e f t y (unit l) := by
    funext t y
    rw [pathDeriv_eq_sum, hB']
  have h2 (l : Fin 4) := contMDiff_pathDeriv he hf (unit l)
  rw [h1, pathDeriv_bilin B (hb.mdifferentiableAt (by simp))
    ((contMDiff_pi_space.2 h2).mdifferentiableAt (by simp)), hB', hB', ← pathDeriv_eq_sum,
    pathDeriv_pi h2]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
  beta_reduce
  rw [pathDeriv_eq_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

end Bilinear

/-- The commutator of two vector fields on the product. -/
def fieldCommutator (b c : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  pathDeriv e c t y (b t y) - pathDeriv e b t y (c t y) +
    ∑ l, ∑ i, (⟪unit l, c t y⟫ * ⟪unit i, b t y⟫) • unitCommutator he i l y

/-- It is the commutator of the derivatives. -/
theorem pathDeriv_fieldCommutator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {b c : ℝ → Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => c p.1 p.2) (t : ℝ) (y : Y) :
    pathDeriv e f t y (fieldCommutator he b c t y) =
      pathDeriv e (fun t y => pathDeriv e f t y (c t y)) t y (b t y) -
        pathDeriv e (fun t y => pathDeriv e f t y (b t y)) t y (c t y) := by
  rw [pathDeriv_pathDeriv_field he hf hc, pathDeriv_pathDeriv_field he hf hb, fieldCommutator]
  simp only [← pathDerivHom_apply, map_add, map_sub, map_sum, map_smul]
  simp only [pathDerivHom_apply, ← pathDerivs_sub he hf, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm
    (f := fun l i => (⟪unit l, b t y⟫ * ⟪unit i, c t y⟫) • pathDerivs e f [i, l] t y)]
  simp only [mul_comm ⟪unit _, b t y⟫]
  abel

/-- Commutators of fields with bounded derivatives. -/
theorem HasBoundedDerivs.fieldCommutator [CompactSpace Y] {b c : ℝ → Y → ℍ[ℝ]}
    (hb : HasBoundedDerivs e b) (hc : HasBoundedDerivs e c) :
    HasBoundedDerivs e (fieldCommutator he b c) := by
  have h1 (q : ℍ[ℝ]) {b : ℝ → Y → ℍ[ℝ]} (hb : HasBoundedDerivs e b) :=
    hb.comp he (innerSL ℝ q).contDiff
  have h2 : HasBoundedDerivs e fun t y =>
      VortexSurface.pathDeriv e c t y (b t y) - VortexSurface.pathDeriv e b t y (c t y) :=
    ((hc.pathDeriv_field he hb).prodMk he (hb.pathDeriv_field he hc)).comp he
      (Φ := fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 - p.2) (by fun_prop)
  refine (h2.prodMk he (.sum he fun l => .sum he fun i => ((h1 (unit l) hc).bilin he
    (h1 (unit i) hb) (.mul ℝ ℝ)).bilin he (hasBoundedDerivs_const he
      (contMDiff_unitCommutator he i l)) (ContinuousLinearMap.lsmul ℝ ℝ))).comp he
        (Φ := fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 + p.2) (by fun_prop)

end SeibergWitten.VortexSurface
