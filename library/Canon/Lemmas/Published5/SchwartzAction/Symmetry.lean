import Canon.Lemmas.Published5.SchwartzAction.Chain
import Canon.Lemmas.Published5.SchwartzAction.Continuation

/-!
# Chains of flips and the action of functions

By analytic continuation in the parameter the operators of flips carry the actions of a function to
each other for every parameter, in the weak sense: as forms on the entire vectors.

## Main results

* `Published5.SchwartzAction.IsGlued.inner_eq`
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory FurtherTheory.WeylOrbit
open QuantumTeichmuller Skein Skein.QuantumTorus
open scoped BoundedContinuousFunction InnerProductSpace Real

noncomputable section

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}
  {A : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.ChekhovFock R q}

/-- **The operators of flips and the action of functions on entire vectors.** -/
theorem IsGlued.inner_eq (hA : IsGlued G p cusp ι q A) (hħ : 0 < ħ)
    {w : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G p cusp ι}
    {Z : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' Z) {χ : ℂ → R →+* ℂ}
    (hχ : ∀ s : ℝ, χ s q = cexp (π * (s ^ 2 * ħ : ℝ) * I))
    (hχd : ∀ a, Differentiable ℂ fun s => χ s a) {τ : R →+* R}
    (hτ : ∀ (s : ℝ) a, χ s (τ a) = (starRingEnd ℂ) (χ s a)) {B : T.1.ChekhovFock R q}
    (hB : ∀ m, (basis q _).repr B m = τ ((basis q _).repr (A T) m)) {x : V T} {F : (ι → ℂ) → V T}
    (hF : IsEntireOrbit (W T) x F) {y : V T'} {F' : (ι → ℂ) → V T'}
    (hF' : IsEntireOrbit (W T') y F') {s : ℝ} (hs : s = 1 ∨ s = ħ⁻¹) :
    ⟪torusValue (χ s) (fun v => F fun i => s * v i) B, Z y⟫_ℂ =
      ⟪x, Z (torusValue (χ s) (fun v => F' fun i => s * v i) (A T'))⟫_ℂ := by
  obtain ⟨Zs, hZs, hZ1, hZħ, hZ⟩ := hA.exists_family hħ h
  have hZs' : Zs s = Z := by
    rcases hs with rfl | rfl
    · simpa using hZ1
    · exact hZħ
  rw [← hZs']
  refine hZ.inner_eq hZs (fun v x y => ?_) hχ hχd hτ hB hF hF' ?_
  · have h1 := (((hW T).weylSystem T.2).group v).inner_apply_apply (-1) 0 x y
    simpa [(hW T).map_zero] using h1
  · rcases hs with rfl | rfl
    · exact one_pos
    · exact inv_pos.2 hħ

end Published5.SchwartzAction
