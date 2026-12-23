/-
Composition of kernels on products of closed manifolds.
-/
import Canon.Lemmas.Manifold.Integral.ProductTransfer
import Canon.Lemmas.Manifold.ProductForm.FibreIntegral

/-!
# Composition of kernels

A form `A` on `X × S` and a form `B` on `S × Y`, for closed oriented manifolds, have the composite
`∫_S A ∧ B`, a form on `X × Y`.  Pairing `β` with `A` and the form `∫_Y B ∧ α` on `S` is pairing
`β` and `α` with the composite, up to a sign.

## Main definitions and results

* `Manifold.composeKernels`: the composite.
* `Manifold.integral_composeKernels`: its integrals against pairs of forms.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology BoundaryKernel WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [CompactSpace Y]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] {Q : Type*} [TopologicalSpace Q]
  {L : ModelWithCorners ℝ D Q} [L.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace Q S] [IsManifold L ∞ S] [T2Space S]
  [CompactSpace S] {a b c k p q r : ℕ}

omit [I.Boundaryless] in
/-- Bracketing three forms does not change the integral. -/
theorem integral_wedgeForms_assoc (o : Orientation I X)
    (α : (x : X) → TangentSpace I x [⋀^Fin a]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace I x [⋀^Fin b]→L[ℝ] ℝ)
    (γ : (x : X) → TangentSpace I x [⋀^Fin c]→L[ℝ] ℝ) :
    integral I o (wedgeForms (wedgeForms α β) γ) =
      integral I o (wedgeForms α (wedgeForms β γ)) := by
  rw [wedgeForms_assoc, integral_castForm]

omit [I.Boundaryless] in
/-- Exchanging the last two of three forms changes the integral by the sign of their degrees. -/
theorem integral_wedgeForms_comm_right (o : Orientation I X)
    (α : (x : X) → TangentSpace I x [⋀^Fin a]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace I x [⋀^Fin b]→L[ℝ] ℝ)
    (γ : (x : X) → TangentSpace I x [⋀^Fin c]→L[ℝ] ℝ) :
    integral I o (wedgeForms α (wedgeForms β γ)) =
      (-1 : ℝ) ^ (b * c) * integral I o (wedgeForms α (wedgeForms γ β)) := by
  rw [wedgeForms_comm β γ, wedgeForms_smul_right, wedgeForms_castForm_right]
  by_cases h : a + (b + c) = finrank ℝ E
  · rw [integral_smul_form _ _ _ h, integral_castForm]
  · simp [integral, h, show a + (c + b) ≠ finrank ℝ E by omega]

/-- **The composite of two kernels**: the integral over the middle factor of their product. -/
def composeKernels (oS : Orientation L S)
    (A : (z : X × S) → TangentSpace (I.prod L) z [⋀^Fin a]→L[ℝ] ℝ)
    (B : (z : S × Y) → TangentSpace (L.prod J) z [⋀^Fin b]→L[ℝ] ℝ) (h : k + finrank ℝ D = a + b) :
    (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin k]→L[ℝ] ℝ :=
  fibreIntegral oS
    (wedgeForms
      (pullback ((I.prod J).prod L) (I.prod L) (fun w : (X × Y) × S => (w.1.1, w.2)) A)
      (pullback ((I.prod J).prod L) (L.prod J) (fun w : (X × Y) × S => (w.2, w.1.2)) B)) h

variable {A : (z : X × S) → TangentSpace (I.prod L) z [⋀^Fin a]→L[ℝ] ℝ}
  {B : (z : S × Y) → TangentSpace (L.prod J) z [⋀^Fin b]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [FiniteDimensional ℝ D] [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X]
  [MeasurableSpace F] [BorelSpace F] [T2Space Y] [CompactSpace Y] [MeasurableSpace D]
  [BorelSpace D] [L.Boundaryless] [T2Space S] [CompactSpace S] in
/-- The product of the two kernels on the three factors is smooth. -/
theorem isSmoothForm_kernelProduct (hA : IsSmoothForm (I.prod L) A)
    (hB : IsSmoothForm (L.prod J) B) :
    IsSmoothForm ((I.prod J).prod L) (wedgeForms
      (pullback ((I.prod J).prod L) (I.prod L) (fun w : (X × Y) × S => (w.1.1, w.2)) A)
      (pullback ((I.prod J).prod L) (L.prod J) (fun w : (X × Y) × S => (w.2, w.1.2)) B)) :=
  isSmoothForm_wedgeForms
    (hA.pullback ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))
    (hB.pullback (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))

omit [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X] [MeasurableSpace F]
  [BorelSpace F] [T2Space Y] [CompactSpace Y] in
/-- The composite of smooth kernels is smooth. -/
theorem isSmoothForm_composeKernels (oS : Orientation L S) (hA : IsSmoothForm (I.prod L) A)
    (hB : IsSmoothForm (L.prod J) B) (h : k + finrank ℝ D = a + b) :
    IsSmoothForm (I.prod J) (composeKernels oS A B h) :=
  isSmoothForm_fibreIntegral (isSmoothForm_kernelProduct hA hB) oS h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X]
  [CompactSpace X] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [J.Boundaryless]
  [T2Space Y] [CompactSpace Y] [L.Boundaryless] [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- The composite vanishes at a pair over which at each middle point one of the kernels does. -/
theorem composeKernels_eq_zero (oS : Orientation L S) (h : k + finrank ℝ D = a + b) {z : X × Y}
    (h0 : ∀ s, A (z.1, s) = 0 ∨ B (s, z.2) = 0) : composeKernels oS A B h z = 0 :=
  fibreIntegral_eq_zero oS h fun s => (h0 s).elim
    (fun hA => wedgeForms_eq_zero_left (pullback_eq_zero_apply hA))
    fun hB => wedgeForms_eq_zero_right (pullback_eq_zero_apply hB)

/-- **The composite pairs as the two kernels in succession.** -/
theorem integral_composeKernels (oX : Orientation I X) (oY : Orientation J Y)
    (oS : Orientation L S) (hA : IsSmoothForm (I.prod L) A) (hB : IsSmoothForm (L.prod J) B)
    (h : k + finrank ℝ D = a + b) (hr : r + finrank ℝ F = b + q)
    (hp : p + k + q = finrank ℝ E + finrank ℝ F)
    {β : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    {α : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm J α) :
    integral (I.prod L) (oX.prod oS) (wedgeForms (pullback (I.prod L) I Prod.fst β)
        (wedgeForms A (pullback (I.prod L) L Prod.snd (fibreIntegral oY
          (wedgeForms B (pullback (L.prod J) J Prod.snd α)) hr)))) =
      (-1 : ℝ) ^ (finrank ℝ D * (finrank ℝ F + q)) * integral (I.prod J) (oX.prod oY)
        (wedgeForms (pullback (I.prod J) I Prod.fst β)
          (wedgeForms (composeKernels oS A B h) (pullback (I.prod J) J Prod.snd α))) := by
  have hΦ : IsSmoothForm (L.prod J) (wedgeForms B (pullback (L.prod J) J Prod.snd α)) :=
    isSmoothForm_wedgeForms hB (hα.pullback contMDiff_snd)
  have hs₁ : IsSmoothForm (I.prod L) (wedgeForms (pullback (I.prod L) I Prod.fst β) A) :=
    isSmoothForm_wedgeForms (hβ.pullback contMDiff_fst) hA
  have hs₂ : IsSmoothForm (I.prod J) (wedgeForms (pullback (I.prod J) I Prod.fst β)
      (pullback (I.prod J) J Prod.snd α)) :=
    isSmoothForm_wedgeForms (hβ.pullback contMDiff_fst) (hα.pullback contMDiff_snd)
  have hΦ' := hΦ.pullback (contMDiff_snd.prodMap contMDiff_id :
    ContMDiff ((I.prod L).prod J) (L.prod J) ∞ (Prod.map Prod.snd id : (X × S) × Y → S × Y))
  set σ : (X × Y) × S → (X × S) × Y := fun w => ((w.1.1, w.2), w.1.2)
  have hσ : MDifferentiable ((I.prod J).prod L) ((I.prod L).prod J) σ :=
    contMDiff_exchangeLast.mdifferentiable (by simp)
  have hfst : MDifferentiable ((I.prod L).prod J) (I.prod L)
      (Prod.fst : (X × S) × Y → X × S) := mdifferentiable_fst
  have hfst' : MDifferentiable ((I.prod J).prod L) (I.prod J)
      (Prod.fst : (X × Y) × S → X × Y) := mdifferentiable_fst
  have hmap : MDifferentiable ((I.prod L).prod J) (L.prod J)
      (Prod.map Prod.snd id : (X × S) × Y → S × Y) :=
    mdifferentiable_snd.prodMap mdifferentiable_id
  rw [← fibreIntegral_pullback_prodMap contMDiff_snd hΦ, ← integral_wedgeForms_assoc,
    ← integral_fst_wedge_eq_fibreIntegral (oX.prod oS) oY
      (by rw [finrank_prod]; omega) hr hΦ' hs₁,
    integral_exchangeLast oX oY oS (isSmoothForm_wedgeForms (hs₁.pullback contMDiff_fst) hΦ'),
    integral_wedgeForms_comm_right (oX.prod oY) (pullback (I.prod J) I Prod.fst β)
      (composeKernels oS A B h) (pullback (I.prod J) J Prod.snd α),
    ← integral_wedgeForms_assoc, composeKernels,
    ← integral_fst_wedge_eq_fibreIntegral (oX.prod oY) oS (by rw [finrank_prod]; omega) h
      (isSmoothForm_kernelProduct hA hB) hs₂]
  simp only [pullback_wedgeForms]
  set A' := pullback ((I.prod J).prod L) (I.prod L) (fun w : (X × Y) × S => (w.1.1, w.2)) A
  set B' := pullback ((I.prod J).prod L) (L.prod J) (fun w : (X × Y) × S => (w.2, w.1.2)) B
  set β' := pullback ((I.prod J).prod L) (I.prod J) (Prod.fst : (X × Y) × S → X × Y)
    (pullback (I.prod J) I Prod.fst β)
  set α' := pullback ((I.prod J).prod L) (I.prod J) (Prod.fst : (X × Y) × S → X × Y)
    (pullback (I.prod J) J Prod.snd α)
  have e₁ : pullback ((I.prod J).prod L) ((I.prod L).prod J) σ
      (pullback ((I.prod L).prod J) (I.prod L) Prod.fst (pullback (I.prod L) I Prod.fst β)) =
        β' := by
    rw [← pullback_comp mdifferentiable_fst hfst,
      ← pullback_comp ((mdifferentiable_fst : MDifferentiable (I.prod L) I _).comp hfst) hσ]
    exact pullback_comp mdifferentiable_fst hfst' β
  have e₂ : pullback ((I.prod J).prod L) ((I.prod L).prod J) σ
      (pullback ((I.prod L).prod J) (I.prod L) Prod.fst A) = A' :=
    (pullback_comp hfst hσ A).symm
  have e₃ : pullback ((I.prod J).prod L) ((I.prod L).prod J) σ
      (pullback ((I.prod L).prod J) (L.prod J) (Prod.map Prod.snd id) B) = B' :=
    (pullback_comp hmap hσ B).symm
  have e₄ : pullback ((I.prod J).prod L) ((I.prod L).prod J) σ
      (pullback ((I.prod L).prod J) (L.prod J) (Prod.map Prod.snd id)
        (pullback (L.prod J) J Prod.snd α)) = α' := by
    rw [← pullback_comp mdifferentiable_snd hmap,
      ← pullback_comp ((mdifferentiable_snd : MDifferentiable (L.prod J) J _).comp hmap) hσ]
    exact pullback_comp mdifferentiable_snd hfst' α
  rw [e₁, e₂, e₃, e₄, integral_wedgeForms_assoc ((oX.prod oY).prod oS) β',
    integral_wedgeForms_assoc ((oX.prod oY).prod oS) β',
    integral_wedgeForms_comm_right ((oX.prod oY).prod oS) β' α', wedgeForms_assoc A' B' α',
    wedgeForms_castForm_right, integral_castForm, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  rw [← h]
  simp only [Nat.even_add, Nat.even_mul]
  tauto

end Manifold
