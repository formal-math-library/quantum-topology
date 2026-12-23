/-
Corrections of closed antisymmetric tame two-forms by exterior derivatives.
-/
import Canon.Lemmas.Manifold.Propagator.Cech
import Canon.Lemmas.Manifold3.KKT.Primitive.Tame

/-!
# Correction steps

A closed antisymmetric tame two-form on the pairs of distinct finite points is corrected by the
exterior derivative of the antisymmetric part of a tame one-form whose derivative is tame.  Such
one-forms come from local primitives cut off by functions.

## Main definitions and results

* `Manifold3.KKT.IsReducible`: closed antisymmetric tame forms.
* `Manifold3.KKT.IsCorrection`: a one-form and the corrected form.
* `Manifold3.KKT.IsFlatAt.cutoff`: flatness of a cut off primitive and of its derivative.
* `Manifold3.KKT.IsReducible.isCorrection_antisymmetrisation`: the step.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The two-form is tame, closed and antisymmetric at the pairs of distinct finite points. -/
structure IsReducible (e : E₃ → M) (r : ℝ)
    (δ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- It is tame. -/
  tame : IsTame e r δ
  /-- It is closed. -/
  closed : ∀ p ∈ finitePairs e, Manifold.extDeriv I₂ δ p = 0
  /-- It is antisymmetric. -/
  antisymm : ∀ p ∈ finitePairs e, pullback I₂ I₂ Prod.swap δ p = -δ p

/-- The one-form `μ` is tame and antisymmetric and its derivative is the difference of `δ` and
the reducible form `δ'`. -/
structure IsCorrection (e : E₃ → M) (r : ℝ)
    (δ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ)
    (μ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ)
    (δ' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The one-form is tame. -/
  tame : IsTame e r μ
  /-- It is antisymmetric. -/
  antisymm : ∀ p ∈ finitePairs e, pullback I₂ I₂ Prod.swap μ p = -μ p
  /-- The corrected form is reducible. -/
  reducible : IsReducible e r δ'
  /-- Its derivative is the difference. -/
  deriv : ∀ p ∈ finitePairs e, Manifold.extDeriv I₂ μ p = δ p - δ' p

variable {e : E₃ → M} {r : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
  {Q : P → M × M} {dom : Set P} {depth : Fin m → P →L[ℝ] ℝ} {q : P}

/-- **A cut off primitive.** Where the cut-off is not zero near the image of the point, flatness
of the primitive and of the form gives flatness of the product and of its derivative. -/
theorem IsFlatAt.cutoff {μ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ}
    {γ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {χ : M × M → ℝ}
    (hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ) {W : Set (M × M)} (hμ : IsSmoothFormOn I₂ W μ)
    (hd : ∀ p ∈ W, Manifold.extDeriv I₂ μ p = γ p)
    (hQ : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q x)
    (h : Q q ∈ tsupport χ → IsFlatAt I₂ μ Q dom depth q ∧ IsFlatAt I₂ γ Q dom depth q ∧
      ∀ᶠ x in 𝓝 q, x ∈ dom → (∀ i, 0 < depth i x) → Q x ∈ W) :
    IsFlatAt I₂ (fun p => χ p • μ p) Q dom depth q ∧
      IsFlatAt I₂ (Manifold.extDeriv I₂ fun p => χ p • μ p) Q dom depth q := by
  by_cases hq : Q q ∈ tsupport χ
  · obtain ⟨h1, h2, h3⟩ := h hq
    exact ⟨h1.fun_smul hQ hχ, h1.extDeriv_fun_smul h2 hQ hχ hμ hd h3⟩
  · have hev : ∀ᶠ x in 𝓝 q, Q x ∈ (tsupport χ)ᶜ :=
      hQ.self_of_nhds.continuousAt.eventually
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem hq)
    have hz : ∀ p ∈ (tsupport χ)ᶜ, χ p • μ p =
        ((0 : ℝ) • fun p => χ p • μ p : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ) p :=
      fun p hp => by rw [Pi.smul_apply, image_eq_zero_of_notMem_tsupport hp, zero_smul, smul_zero]
    refine ⟨IsFlatAt.of_eventually_eq_zero (hev.mono fun x hx _ _ => ?_),
      IsFlatAt.of_eventually_eq_zero (hev.mono fun x hx _ _ => ?_)⟩
    · show χ (Q x) • μ (Q x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · rw [extDeriv_congr_of_eqOn (isClosed_tsupport χ).isOpen_compl hz hx, Manifold.extDeriv_smul]
      simp

variable [T2Space M] {o : Orientation (𝓡 3) M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The exterior derivative commutes with the exchange at the pairs of distinct finite points. -/
theorem extDeriv_pullback_swap {k : ℕ} {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I₂ (finitePairs e) α) {p : M × M} (hp : p ∈ finitePairs e) :
    Manifold.extDeriv I₂ (pullback I₂ I₂ Prod.swap α) p =
      pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ α) p :=
  hα.extDeriv_pullback (isOpen_finitePairs e) (fun p _ => contMDiff_swap p)
    (fun _ hp => swap_mem_finitePairs hp) hp

/-- **The step**: the antisymmetric part of a tame one-form with tame derivative corrects. -/
theorem IsReducible.isCorrection_antisymmetrisation
    {δ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducible e r δ) (hs : IsStandardAtInfinity o e r τ)
    {γ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ} (hγ : IsTame e r γ)
    (hγd : IsTame e r (Manifold.extDeriv I₂ γ)) (c : ℝ) :
    IsCorrection e r δ (c • (γ - pullback I₂ I₂ Prod.swap γ))
      (δ - c • (Manifold.extDeriv I₂ γ - pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ γ))) := by
  have hW := isOpen_finitePairs e
  set A := c • (γ - pullback I₂ I₂ Prod.swap γ) with hA
  set D := c • (Manifold.extDeriv I₂ γ - pullback I₂ I₂ Prod.swap (Manifold.extDeriv I₂ γ)) with hD
  have hAt : IsTame e r A := (hγ.sub (hγ.swap hs)).smul c
  have hDt : IsTame e r D := (hγd.sub (hγd.swap hs)).smul c
  have hAd : ∀ p ∈ finitePairs e, Manifold.extDeriv I₂ A p = D p := fun p hp => by
    rw [hA, Manifold.extDeriv_smul, Pi.smul_apply,
      hγ.smooth.extDeriv_sub (hγ.swap hs).smooth hp, extDeriv_pullback_swap hγ.smooth hp]
    rfl
  have hDs : ∀ p, pullback I₂ I₂ Prod.swap D p = -D p := fun p => by
    rw [hD, pullback_smul, pullback_sub, pullback_swap_swap, Pi.smul_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.sub_apply, ← smul_neg, neg_sub]
  refine ⟨hAt, fun p _ => ?_, ⟨h.tame.sub hDt, fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [hA, pullback_smul, pullback_sub, pullback_swap_swap, Pi.smul_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.sub_apply, ← smul_neg, neg_sub]
  · rw [h.tame.smooth.extDeriv_sub hDt.smooth hp, h.closed p hp,
      ← extDeriv_congr_of_eqOn hW hAd hp, extDeriv_extDeriv_apply hW hAt.smooth hp, sub_zero]
  · rw [pullback_sub, Pi.sub_apply, Pi.sub_apply, h.antisymm p hp, hDs]
    abel
  · rw [hAd p hp, Pi.sub_apply, sub_sub_cancel]

end Manifold3.KKT

end
