/-
The integrals of the extension of a residual field over the seam by the propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Supplements.BVBFV.DiagonalCurrent
import Canon.Lemmas.Supplements.BVBFV.SeamIntegrable
import Canon.Lemmas.Supplements.BVBFV.SeamStokes

/-!
# Extension over the seam by the propagator

Let `θ` be a closed form on one piece with the same restriction to the seam as a field `a` on the
other piece, and zero on the rest of that part of the boundary.  Against closed forms the extension
of `a` by the propagator is `θ` less the class that pairs with the representatives as `θ` does.

## Main results

* `Supplements.extensionIntegralA_eq`, `Supplements.extensionIntegralB_eq`: the integrals of the
  extension against closed forms.
-/

open scoped Manifold ContDiff Topology
open BVBFV BVBFV.BoundaryGluing Manifold Manifold.LocalCohomology Set Filter
open QuantisationTheory.BVBFV (cutoffForm isSmoothForm_cutoffForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n p q : ℕ}

/-- The differential of a propagator against a product, one factor of which pairs with the
representatives as a class does. -/
theorem pairing_crossForm_of_classA {P : PolarisedManifold n} (f : GaugeFixing P)
    {r : Fin (n + 2) → ℕ} {eA : ∀ p : Fin (n + 2), Module.Basis (Fin (r p)) ℝ (P.cohomologyA p)}
    {eB : ∀ p : Fin (n + 2), Module.Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))}
    (hdual : ∀ p i j, P.wedgeIntegral (f.repB _ (eB p i)).1.1 (f.repA _ (eA p j)).1.1 =
      if i = j then 1 else 0) (hqp : q + p = n + 1) (B : P.closedB q)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) {c : P.cohomologyA p} (hc : ∀ k (y : P.cohomologyB k),
      classPairing P p k y c = P.wedgeIntegral (f.repB k y).1.1 θ) :
    pairing (P.orientation.prod P.orientation)
        (crossForm (fun p i => f.repA _ (eA p i)) fun p i => f.repB _ (eB p i))
        (externalWedge B.1.1 θ) = -classPairing P p q (P.classB q B) c := by
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : Fin (n + 2), (p₀ : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
  rw [P.pairing_crossForm_eq_sum _ _ hqp B.1.2.1 hθ p₀ rfl,
    PolarisedManifold.apply_eq_sum_of_biorthogonal (eA p₀)
      (fun k => classPairing P p₀ _ (eB p₀ k)) (fun k l => ?_) _ c]
  · refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ (hc _ _).symm)
    rw [← classPairing_apply, f.classA_repA]
  · rw [← hdual p₀ k l, ← classPairing_apply, f.classA_repA, f.classB_repB]

/-- The differential of a propagator against a product, one factor of which pairs with the
representatives as a class does. -/
theorem pairing_crossForm_of_classB {P : PolarisedManifold n} (f : GaugeFixing P)
    {r : Fin (n + 2) → ℕ} {eA : ∀ p : Fin (n + 2), Module.Basis (Fin (r p)) ℝ (P.cohomologyA p)}
    {eB : ∀ p : Fin (n + 2), Module.Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))}
    (hdual : ∀ p i j, P.wedgeIntegral (f.repB _ (eB p i)).1.1 (f.repA _ (eA p j)).1.1 =
      if i = j then 1 else 0) (hqp : q + p = n + 1) (A : P.closedA p)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) {c : P.cohomologyB q} (hc : ∀ k (x : P.cohomologyA k),
      classPairing P k q c x = P.wedgeIntegral θ (f.repA k x).1.1) :
    pairing (P.orientation.prod P.orientation)
        (crossForm (fun p i => f.repA _ (eA p i)) fun p i => f.repB _ (eB p i))
        (externalWedge θ A.1.1) = -classPairing P p q c (P.classA p A) := by
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : Fin (n + 2), (p₀ : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
  rw [P.pairing_crossForm_eq_sum _ _ hqp hθ A.1.2.1 p₀ rfl,
    PolarisedManifold.apply_eq_sum_of_biorthogonal (eA p₀)
      (fun k => classPairing P p₀ _ (eB p₀ k)) (fun k l => ?_) _ (P.classA p₀ A)]
  · refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) (hc _ _).symm ?_)
    rw [← classPairing_apply, f.classB_repB]
  · rw [← hdual p₀ k l, ← classPairing_apply, f.classA_repA, f.classB_repB]

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- **The extension over the seam from the first piece** against a closed form on the second. -/
theorem extensionIntegralA_eq (f : GaugeFixing P₂) (B : P₂.closedB q)
    {a : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0)
    (h0 : ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ z = 0)
    (hs : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) θ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a)
    {c : P₂.cohomologyA p} (hc : ∀ k (y : P₂.cohomologyB k),
      classPairing P₂ p k y c = P₂.wedgeIntegral (f.repB k y).1.1 θ) :
    extensionIntegralA G f.propagator B.1.1 a =
      P₂.wedgeIntegral B.1.1 θ - classPairing P₂ p q (P₂.classB q B) c := by
  by_cases hqp : q + p = n + 1
  swap
  · rw [extensionIntegralA, Manifold.integral, dif_neg (by simp; omega), mul_zero,
      P₂.wedgeIntegral_eq_zero_of_ne (by omega), classPairing_eq_zero _ (by omega),
      LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]
  obtain ⟨r, eA, eB, hdual, hχ⟩ := f.isPropagator.exists_bases
  obtain ⟨A, _, e, -, he, -, hinj, -⟩ := exists_chartFunctions P₂
  have hsm : IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a) :=
    hs ▸ hθ.pullback (P₂.smooth_incl.comp G.seam₂_spec.1)
  have h1 := tendsto_extensionIntegralA G f.isPropagator.1 he hinj B.1.2.1 hsm
  have h2 := tendsto_pairing_extDeriv_cutoffForm f.isPropagator he hinj
    (crossForm_smooth_closed _ _).1 hχ B.1.2.1 hθ hqp
  rw [tendsto_nhds_unique h1 (h2.congr fun ε => (extensionIntegralA_eq_pairing G
    (isSmoothForm_cutoffForm e he ε f.isPropagator.1)
    (fun _ hz x => pullback_cutoffForm_eq_zero he ε (f.isPropagator.pullback_fst_eq_zero hz x))
    (fun x _ hz => pullback_cutoffForm_eq_zero he ε (f.isPropagator.pullback_snd_eq_zero x hz))
    B hθ hd h0 hs hqp).symm),
    pairing_crossForm_of_classA f hdual hqp B hθ hc]
  ring

/-- **The extension over the seam from the second piece** against a closed form on the first. -/
theorem extensionIntegralB_eq (f : GaugeFixing P₁) (A : P₁.closedA p)
    {b : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0)
    (h0 : ∀ z ∈ P₁.bPart, z ∉ range G.seam₁ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ z = 0)
    (hs : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) θ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b)
    {c : P₁.cohomologyB q} (hc : ∀ k (x : P₁.cohomologyA k),
      classPairing P₁ k q c x = P₁.wedgeIntegral θ (f.repA k x).1.1) :
    extensionIntegralB G f.propagator b A.1.1 =
      P₁.wedgeIntegral θ A.1.1 - classPairing P₁ p q c (P₁.classA p A) := by
  by_cases hqp : q + p = n + 1
  swap
  · rw [extensionIntegralB, Manifold.integral, dif_neg (by simp; omega), mul_zero,
      P₁.wedgeIntegral_eq_zero_of_ne (by omega), classPairing_eq_zero _ (by omega),
      LinearMap.zero_apply, LinearMap.zero_apply, sub_zero]
  obtain ⟨r, eA, eB, hdual, hχ⟩ := f.isPropagator.exists_bases
  obtain ⟨ι, _, e, -, he, -, hinj, -⟩ := exists_chartFunctions P₁
  have hsm : IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b) :=
    hs ▸ hθ.pullback (P₁.smooth_incl.comp G.seam₁_spec.1)
  have h1 := tendsto_extensionIntegralB G f.isPropagator.1 he hinj hsm A.1.2.1
  have h2 := tendsto_pairing_extDeriv_cutoffForm f.isPropagator he hinj
    (crossForm_smooth_closed _ _).1 hχ hθ A.1.2.1 hqp
  rw [tendsto_nhds_unique h1 (h2.congr fun ε => (extensionIntegralB_eq_pairing G
    (isSmoothForm_cutoffForm e he ε f.isPropagator.1)
    (fun _ hz x => pullback_cutoffForm_eq_zero he ε (f.isPropagator.pullback_fst_eq_zero hz x))
    (fun x _ hz => pullback_cutoffForm_eq_zero he ε (f.isPropagator.pullback_snd_eq_zero x hz))
    A hθ hd h0 hs hqp).symm),
    pairing_crossForm_of_classB f hdual hqp A hθ hc]
  ring

end Supplements
