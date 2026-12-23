/-
The values of the generating operators on high powers of a function vanishing at a point.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.Generators
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Symbols of the generating operators

The composite of the derivations along a list `L` of coordinates sends `f ^ |L| • u` at a zero of
`f` to `|L|!` times the product of the derivatives of `f` along the list times the value of `u`.
The derivatives are the values of `df` at the coordinate vectors of the patch, which span the
tangent space.

## Main results

* `Manifold.patchDerivList_apply_pow`: the symbol of the composites of derivations.
* `Manifold.patchDerivFun_eq_mvfderiv`: the derivations through the differential.
* `Manifold.eq_zero_of_apply_patchVec`: the coordinate vectors span.
-/

open Bundle Set EllipticPatch
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (P : Patch n M)

/-- The coordinate vector `i` of a patch at a point. -/
def patchVec (i : Fin n) (x : M) : TangentSpace (𝓡 n) x :=
  mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) (Pi.single i 1)

/-- The derivation along a coordinate through the differential. -/
theorem patchDerivFun_eq_mvfderiv (i : Fin n) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) {x : M}
    (hx : x ∈ P.chart.source) :
    patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x =
      θ x * mvfderiv (𝓡 n) f x (patchVec P i x) := by
  have hs : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) :=
    (P.contMDiffOn_symm.contMDiffAt
      (P.chart.open_target.mem_nhds (P.chart.map_source hx))).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (P.chart.symm (P.chart x)) :=
    f.contMDiff.mdifferentiable (by simp) _
  have h := mfderiv_comp_apply (P.chart x) hf hs (Pi.single i 1)
  rw [mfderiv_eq_fderiv] at h
  rw [patchDerivFun, smul_eq_mul]
  refine congrArg (θ x * ·) (h.trans ?_)
  rw [P.chart.left_inv hx]
  rfl

/-- A cotangent vector vanishing at the coordinate vectors of a patch is zero. -/
theorem eq_zero_of_apply_patchVec {x : M} (hx : x ∈ P.chart.source)
    (ξ : TangentSpace (𝓡 n) x →L[ℝ] ℝ) (h : ∀ i, ξ (patchVec P i x) = 0) : ξ = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  set dc : TangentSpace (𝓡 n) x →L[ℝ] (Fin n → ℝ) :=
    mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x
  set ds : (Fin n → ℝ) →L[ℝ] TangentSpace (𝓡 n) x :=
    mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x)
  have hs : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) :=
    (P.contMDiffOn_symm.contMDiffAt
      (P.chart.open_target.mem_nhds (P.chart.map_source hx))).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x :=
    (P.contMDiffOn_chart.contMDiffAt (P.chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid : mfderiv (𝓡 n) (𝓡 n) (P.chart.symm ∘ P.chart) x = mfderiv (𝓡 n) (𝓡 n) id x := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [P.chart.open_source.mem_nhds hx] with z hz using P.chart.left_inv hz
  have hv : ds (dc v) = v := by
    have h1 := mfderiv_comp_apply x hs hc v
    rw [hid, mfderiv_id] at h1
    exact h1.symm
  have hsum : dc v = ∑ i, dc v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [← hv, hsum, map_sum, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, map_smul]
  exact smul_eq_zero_of_right _ (h i)

variable (hθ : tsupport θ ⊆ P.chart.source)

include hθ in
/-- The derivative of a power of a function. -/
theorem patchDerivFun_pow (v : Fin n → ℝ) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ∀ j : ℕ, patchDerivFun (G := ℝ) θ P v (fun y => f y ^ (j + 1)) x =
      (j + 1 : ℝ) * f x ^ j * patchDerivFun (G := ℝ) θ P v f x
  | 0 => by simp
  | j + 1 => by
    have h := patchDerivFun_smul (G := ℝ) θ P hθ v (f := f) f.contMDiff
      (u := fun y => f y ^ (j + 1)) (f.contMDiff.pow _) x
    rw [show (fun y => f y ^ (j + 1 + 1)) = fun y => f y • f y ^ (j + 1) from
      funext fun y => pow_succ' (f y) (j + 1), h, patchDerivFun_pow v f x j]
    simp only [smul_eq_mul]
    push_cast
    ring

/-- Composites of derivations along a list on a high power of a function, factored. -/
theorem exists_patchDerivList_pow (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    ∀ (L : List (Fin n)) (j : ℕ), ∃ h : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      (∀ x, (patchDerivList θ P hθ L (contMDiffSections.smulFun (f ^ (j + L.length)) u)).1 x =
        ((f x ^ j : ℝ) : 𝕜) * h.1 x) ∧
      ∀ x, f x = 0 → h.1 x = ((((j + L.length).descFactorial L.length : ℕ) : ℝ) *
        (L.map fun i => patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x).prod : ℝ) * u.1 x
  | [], j => ⟨u, fun x => by simp [patchDerivList], fun x _ => by simp⟩
  | i :: L, j => by
    obtain ⟨h, h1, h2⟩ := exists_patchDerivList_pow f u L (j + 1)
    set N : ℕ := j + 1 + L.length
    have e : patchDerivList θ P hθ L (contMDiffSections.smulFun (f ^ (j + (i :: L).length)) u) =
        contMDiffSections.smulFun (f ^ (j + 1)) h := by
      refine Subtype.ext (funext fun x => ?_)
      rw [List.length_cons, show j + (L.length + 1) = N by omega, h1 x]
      simp
    let X : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨patchDerivFun (G := ℝ) θ P (Pi.single i 1) f,
      contMDiff_patchDerivFun θ P hθ _ f.contMDiff⟩
    refine ⟨contMDiffSections.smulFun f (patchDeriv θ P hθ (Pi.single i 1) h) +
      ((j + 1 : ℕ) : 𝕜) • contMDiffSections.smulFun X h, fun x => ?_, fun x hx => ?_⟩
    · show (patchDeriv θ P hθ (Pi.single i 1) (patchDerivList θ P hθ L _)).1 x =
        ((f x ^ j : ℝ) : 𝕜) * ((f x : 𝕜) * (patchDeriv θ P hθ (Pi.single i 1) h).1 x +
          ((j + 1 : ℕ) : 𝕜) * (((patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x : ℝ) : 𝕜) * h.1 x))
      rw [e, patchDeriv_smulFun]
      have hp : patchDerivFun (G := ℝ) θ P (Pi.single i 1) (f ^ (j + 1) : C^∞⟮𝓡 n, M;
          𝓘(ℝ, ℝ), ℝ⟯) x = (j + 1 : ℝ) * f x ^ j * patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x :=
        patchDerivFun_pow θ P hθ _ f x j
      rw [hp, show (f ^ (j + 1) : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) x = f x ^ (j + 1) from rfl]
      push_cast
      ring
    · show (f x : 𝕜) * (patchDeriv θ P hθ (Pi.single i 1) h).1 x +
        ((j + 1 : ℕ) : 𝕜) * (((patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x : ℝ) : 𝕜) * h.1 x) = _
      rw [List.length_cons, show j + (L.length + 1) = N by omega, Nat.descFactorial_succ,
        show N - L.length = j + 1 by omega, h2 x hx, List.map_cons, List.prod_cons, hx]
      push_cast
      ring

/-- **The symbol of the composites.** At a zero of `f` the composite along `L` sends
`f ^ |L| • u` to `|L|!` times the product of the derivatives of `f` along `L` times `u`. -/
theorem patchDerivList_apply_pow (L : List (Fin n)) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) {x : M} (hx : f x = 0) :
    (patchDerivList θ P hθ L (contMDiffSections.smulFun (f ^ L.length) u)).1 x =
      ((L.length.factorial : ℝ) *
        (L.map fun i => patchDerivFun (G := ℝ) θ P (Pi.single i 1) f x).prod : ℝ) * u.1 x := by
  obtain ⟨h, h1, h2⟩ := exists_patchDerivList_pow θ P hθ f u L 0
  simp only [Nat.zero_add] at h1 h2
  rw [h1 x, h2 x hx, pow_zero, RCLike.ofReal_one, one_mul, Nat.descFactorial_self]

end Manifold
