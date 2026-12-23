/-
The skein algebra at the quantum parameter, reduced modulo `h`.
-/
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.CompletionQuantization
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Lemmas.Skein.CoeffKernel
import Canon.Lemmas.Skein.SurfaceFree
import Canon.Lemmas.Skein.CharacterRing.SurfaceAssembly
import Canon.Lemmas.Surface.FundamentalGroupReduced
import Canon.Skein.Cores
import Canon.Skein.QuantumParameter

/-!
# The reduction of the quantum skein algebra

At `A = -e^(h/4)` the skein algebra of an oriented compact surface over `ℂ⟦h⟧` reduces modulo `h`
to the skein algebra at `A = -1`, which is the ring of invariant functions on the representations
of the fundamental group.  It has no `h`-torsion, so its completion is a deformation quantization
of that ring and induces a Poisson bracket on it.

## Main results

* `Skein.exists_quantumParameter_sub_inv`: `A - A⁻¹ = h d` with `d ≡ -1/2`.
* `Skein.exists_quantumReduction`: the reduction.
* `Skein.exists_quantization_completion`: the quantization and the bracket of two link classes.
-/

open scoped Manifold ContDiff
open PowerSeries

noncomputable section

namespace Skein

/-- At `h = 0` the quantum parameter is `-1`. -/
theorem constantCoeff_quantumParameter :
    constantCoeff (quantumParameter : ℂ⟦X⟧) = ((-1 : ℂˣ) : ℂ) := by
  show constantCoeff (-rescale (1 / 4 : ℂ) (exp ℂ)) = _
  rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
  simp

/-- The difference `A - A⁻¹` is `h` times a series with constant coefficient `-1/2`. -/
theorem exists_quantumParameter_sub_inv :
    ∃ d : ℂ⟦X⟧, (quantumParameter : ℂ⟦X⟧) - ((quantumParameter⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = X * d ∧
      constantCoeff d = -(1 / 2) := by
  have h : (quantumParameter : ℂ⟦X⟧) - ((quantumParameter⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      -rescale (1 / 4 : ℂ) (exp ℂ) - -rescale (-(1 / 4) : ℂ) (exp ℂ) := rfl
  obtain ⟨d, hd⟩ := (X_dvd_iff (φ := (quantumParameter : ℂ⟦X⟧) -
      ((quantumParameter⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))).2 (by
    rw [h, map_sub, map_neg, map_neg, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_rescale]
    simp)
  refine ⟨d, hd, ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul, ← hd, h, map_sub, map_neg, map_neg,
    coeff_rescale, coeff_rescale, coeff_exp]
  simp
  norm_num

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace H F] [IsManifold J ∞ F] (o : Manifold.Orientation J F) (x : F)

/-- The quantum skein algebra of a surface has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero_quantum {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace H F] [IsManifold J ∞ F] (o : Manifold.Orientation J F)
    {s : SkeinAlgebra o ℂ⟦X⟧ quantumParameter} (hs : (X : ℂ⟦X⟧) • s = 0) : s = 0 := by
  have := SkeinAlgebra.free finrank_euclideanSpace_fin o ℂ⟦X⟧ quantumParameter
  let b := Module.Free.chooseBasis ℂ⟦X⟧ (SkeinAlgebra o ℂ⟦X⟧ quantumParameter)
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  have h := congrArg (fun y => b.repr y i) hs
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
  rw [map_zero, Finsupp.zero_apply]
  exact (mul_eq_zero.1 h).resolve_left X_ne_zero

/-- **The reduction of the quantum skein algebra.**  It is a surjection onto the invariant ring
with kernel the multiples of `h`, which sends a link to `(-1) ^ k` times the product of the trace
functions of its `k` components. -/
theorem exists_quantumReduction :
    ∃ π : SkeinAlgebra o ℂ⟦X⟧ quantumParameter →+*
        CharacterVariety.invariantRing (FundamentalGroup F x),
      (∀ f, π (algebraMap ℂ⟦X⟧ _ f) = algebraMap ℂ _ (constantCoeff f)) ∧
      Function.Surjective π ∧ (∀ s, π s = 0 ↔ ∃ t, (X : ℂ⟦X⟧) • t = s) ∧
      ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          (π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L) :
              (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
            (-1) ^ k * ∏ i, CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom
              (γ i) := by
  obtain ⟨-, ψ, hψ⟩ :=
    exists_algEquiv_invariantRing_of_isReduced finrank_euclideanSpace_fin o x
      (Surface.isReduced_groupSkeinAlgebra_fundamentalGroup finrank_euclideanSpace_fin o x)
  have hA := constantCoeff_quantumParameter
  let cc := SkeinModule.coeffChange (thickenedOrientation o) (R := ℂ⟦X⟧) (R' := ℂ)
    (A := quantumParameter) (A' := -1) constantCoeff hA
  have hsurj : Function.Surjective (constantCoeff : ℂ⟦X⟧ →+* ℂ) :=
    fun c => ⟨C c, constantCoeff_C c⟩
  have h1 := SkeinAlgebra.coeffChange_one o (A := quantumParameter) (A' := (-1 : ℂˣ))
    constantCoeff hA
  have hmk := SkeinModule.coeffChange_mk (thickenedOrientation o) (A := quantumParameter)
    (A' := (-1 : ℂˣ)) constantCoeff hA
  have hm := SkeinAlgebra.coeffChange_mul o (A := quantumParameter) (A' := (-1 : ℂˣ))
    constantCoeff hA
  let π : SkeinAlgebra o ℂ⟦X⟧ quantumParameter →+*
      CharacterVariety.invariantRing (FundamentalGroup F x) :=
    { toFun := fun s => ψ (cc s)
      map_one' := (congrArg ψ h1).trans (map_one ψ)
      map_mul' := fun a b => (congrArg ψ (hm a b)).trans (map_mul ψ _ _)
      map_zero' := (congrArg ψ (map_zero cc)).trans (map_zero ψ)
      map_add' := fun a b => (congrArg ψ (map_add cc a b)).trans (map_add ψ _ _) }
  refine ⟨π, fun f => ?_, fun y => ?_, fun s => ?_, fun k L c hc γ hγ => ?_⟩
  · show ψ (cc (algebraMap ℂ⟦X⟧ _ f)) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, map_smul,
      show cc 1 = 1 from h1, map_one,
      ← Algebra.algebraMap_eq_smul_one]
  · obtain ⟨z, hz⟩ := SkeinModule.coeffChange_surjective (thickenedOrientation o)
      (A := quantumParameter) (A' := (-1 : ℂˣ)) constantCoeff hA hsurj (ψ.symm y)
    exact ⟨z, (congrArg ψ hz).trans (ψ.apply_symm_apply y)⟩
  · refine (map_eq_zero_iff ψ ψ.injective).trans ?_
    exact SkeinModule.coeffChange_eq_zero_iff (thickenedOrientation o) (A := quantumParameter)
      (A' := (-1 : ℂˣ)) constantCoeff hA hsurj (fun r => X_dvd_iff.symm) s
  · show (ψ (cc _) : (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) = _
    rw [show cc _ = SkeinModule.mk (thickenedOrientation o) ℂ (-1) L from hmk L]
    exact hψ k L c hc γ hγ

/-- **The quantization and its bracket.**  The completed skein algebra quantizes a Poisson
bracket, which is computed from the commutators of the skein algebra divided by `h`. -/
theorem exists_quantization_completion :
    ∃ (P : PoissonAlgebra ℂ (CharacterVariety.invariantRing (FundamentalGroup F x)))
      (Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ
        (SkeinModule (thickenedOrientation o) ℂ⟦X⟧ quantumParameter)))
      (π : SkeinAlgebra o ℂ⟦X⟧ quantumParameter →+*
        CharacterVariety.invariantRing (FundamentalGroup F x)),
      (∀ s, Q.reduction (Hadic.toCompletion ℂ _ s) = π s) ∧
      (∀ f, π (algebraMap ℂ⟦X⟧ _ f) = algebraMap ℂ _ (constantCoeff f)) ∧
      (∀ a b c, a * b - b * a = (X : ℂ⟦X⟧) • c → P.bracket (π a) (π b) = π c) ∧
      ∀ (k : ℕ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : Fin k → C(Circle, F × ℝ)),
        L.HasCores c → ∀ γ : Fin k → FundamentalGroup F x,
          (∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) →
          (π (SkeinModule.mk (thickenedOrientation o) ℂ⟦X⟧ quantumParameter L) :
              (FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) =
            (-1) ^ k * ∏ i, CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom
              (γ i) := by
  obtain ⟨π, halg, hsurj, hker, hval⟩ := exists_quantumReduction o x
  obtain ⟨P, Q, hQ, hP⟩ := Hadic.exists_quantization_completion (k := ℂ) π halg hsurj hker
    fun s => eq_zero_of_X_smul_eq_zero_quantum o
  exact ⟨P, Q, π, hQ, halg, hP, hval⟩

end Skein
