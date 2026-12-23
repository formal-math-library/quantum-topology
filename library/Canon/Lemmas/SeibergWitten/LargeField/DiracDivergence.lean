/-
The symmetry of the Dirac operator at a point, and its values along a path of spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm

/-!
# The Dirac operator at a point

The products of two spinors with their images under the Dirac operator differ by the divergence of
the field of their products with the Clifford elements of the frame.

## Main results

* `SeibergWitten.LargeField.sum_frameDeriv_inner_add`: the symmetry of the Dirac operator.
* `SeibergWitten.LargeField.hasDerivAt_dirac`: the Dirac operator along a path of spinors.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The divergence of the frame in terms of the derivatives of its Clifford elements. -/
theorem sum_unitDeriv_units (y : Y) :
    ∑ k : Fin 3, unitDeriv he (some k) (fun _ => imQ (Pi.single k 1)) y =
      -∑ k : Fin 3, frameDivergence he k y • imQ (Pi.single k 1) := by
  have h1 := Manifold.structureFunction_swap he 1 0 (x := y)
  have h2 := Manifold.structureFunction_swap he 2 0 (x := y)
  have h3 := Manifold.structureFunction_swap he 2 1 (x := y)
  have h4 (i k : Fin 3) : structureFunction he i i k y = 0 :=
    self_eq_neg.1 (Manifold.structureFunction_swap he i i k y)
  have hI (i : Fin 3) : (spinCoeff he i y).imI = frameLeviCivitaCoeff he i 1 2 y := rfl
  have hJ (i : Fin 3) : (spinCoeff he i y).imJ = frameLeviCivitaCoeff he i 2 0 y := rfl
  have hK (i : Fin 3) : (spinCoeff he i y).imK = frameLeviCivitaCoeff he i 0 1 y := rfl
  have hR (i : Fin 3) : (spinCoeff he i y).re = 0 := rfl
  ext <;>
  simp [Fin.sum_univ_three, unitDeriv, leftForm, frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, hI, hJ, hK, hR, frameLeviCivitaCoeff, frameDivergence, h1, h2, h3, h4] <;>
  ring

/-- **The Dirac operator is symmetric** up to a divergence. -/
theorem sum_frameDeriv_inner_add
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (a : Y → Fin 3 → ℝ) {φ ψ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (y : Y) :
    ∑ k : Fin 3, (frameDeriv e k (fun y => ⟪φ y, imQ (Pi.single k 1) * ψ y⟫) y +
      frameDivergence he k y * ⟪φ y, imQ (Pi.single k 1) * ψ y⟫) =
        ⟪φ y, dirac he u y (a y) (ψ y) fun i => frameDeriv e i ψ y⟫ -
          ⟪dirac he u y (a y) (φ y) (fun i => frameDeriv e i φ y), ψ y⟫ := by
  have h1 (k : Fin 3) : frameDeriv e k (fun y => ⟪φ y, imQ (Pi.single k 1) * ψ y⟫) y =
      ⟪covariantPath he u (fun _ => a) (some k) (fun _ => φ) 0 y, imQ (Pi.single k 1) * ψ y⟫ +
        ⟪φ y, unitDeriv he (some k) (fun _ => imQ (Pi.single k 1)) y * ψ y + imQ (Pi.single k 1) *
          covariantPath he u (fun _ => a) (some k) (fun _ => ψ) 0 y⟫ := by
    have h2 := isSmoothFunctionFamily_const (P := ℝ) hψ
    have h3 := isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const (contMDiff_const (c := imQ (Pi.single k 1)))) h2
    have h4 := congrFun (congrFun (pathDeriv_inner (a := fun _ => a) hdir hn (some k)
      (isSmoothFunctionFamily_const (P := ℝ) hφ) h3) 0) y
    have h5 := congrFun (congrFun (covariantPath_mul_left (he := he) (u := u) (a := fun _ => a)
      (some k) (contMDiff_const (c := imQ (Pi.single k 1))) h2) 0) y
    rw [← h5]
    exact h4
  have h2 := dirac_eq_sum_covariantPath (he := he) (u := u) (a, φ) y
  have h3 := dirac_eq_sum_covariantPath (he := he) (u := u) (a, ψ) y
  dsimp only at h2 h3
  have h4 := congrArg (fun q => ⟪φ y, q * ψ y⟫) (sum_unitDeriv_units (he := he) y)
  simp only [Finset.sum_mul, neg_mul, smul_mul_assoc, inner_neg_right, inner_sum,
    real_inner_smul_right] at h4
  rw [h2, h3]
  simp only [h1, inner_add_right, Finset.sum_add_distrib, inner_sum, sum_inner, inner_imQ_mul,
    Finset.sum_neg_distrib, h4]
  ring

/-- The derivative in the time of the Dirac operator on a path of spinors. -/
theorem hasDerivAt_dirac (a : Fin 3 → ℝ) {ψ : ℝ → Y → ℍ[ℝ]} (hψ : IsSmoothFunctionFamily ψ) (t : ℝ)
    (y : Y) : HasDerivAt (fun s => dirac he u y a (ψ s y) fun i => frameDeriv e i (ψ s) y)
      (dirac he u y a (deriv (fun s => ψ s y) t)
        fun i => frameDeriv e i (fun y => deriv (fun s => ψ s y) t) y) t := by
  obtain ⟨L, hL⟩ : ∃ L : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ], ∀ q d, L (q, d) = dirac he u y a q d :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun p := dirac he u y a p.1 p.2
        map_add' p q := dirac_add he u y a p.1 q.1 p.2 q.2
        map_smul' c p := dirac_smul he u y a c p.1 p.2 }, fun _ _ => rfl⟩
  have h1 (i : Fin 3) : HasDerivAt (fun s => frameDeriv e i (ψ s) y)
      (frameDeriv e i (fun y => deriv (fun s => ψ s y) t) y) t := by
    have h2 := ((hψ.frameDeriv he i).differentiableAt y t).hasDerivAt
    rwa [deriv_frameDeriv hψ] at h2
  simp only [← hL]
  exact L.hasFDerivAt.comp_hasDerivAt t
    ((hψ.differentiableAt y t).hasDerivAt.prodMk (hasDerivAt_pi.2 h1))

end SeibergWitten.LargeField
