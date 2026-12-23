/-
Forms with a primitive on a subset of a manifold.
-/
import Canon.Lemmas.Manifold.Propagator.Retraction

/-!
# Forms with a primitive on a subset

A form has a primitive on a set if on the set it is the differential of a form smooth there.
Sums and pull-backs of such forms have primitives, and so does a closed form on an
open set that a homotopy moves onto a set where it has one.

## Main definitions and results

* `Manifold.HasPrimitiveOn I O ν`: the predicate.
* `Manifold.HasPrimitiveOn.pullback`, `Manifold.HasPrimitiveOn.of_homotopy`: stability.
* `Manifold.covectorWedge a b`: the two-form `a ∧ b` of two linear forms.
* `Manifold.isSmoothFormOn_self_iff`: smoothness of forms on a normed space.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {k : ℕ} {O O' : Set M}

variable (I) in
/-- On `O` the form is the differential of a form smooth there. -/
def HasPrimitiveOn (O : Set M) (ν : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ∃ ξ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
    IsSmoothFormOn I O ξ ∧ ∀ x ∈ O, extDeriv I ξ x = ν x

variable {ν ν' : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}

theorem HasPrimitiveOn.congr (h : HasPrimitiveOn I O ν) (he : ∀ x ∈ O, ν' x = ν x) :
    HasPrimitiveOn I O ν' :=
  h.imp fun _ hξ => ⟨hξ.1, fun x hx => (hξ.2 x hx).trans (he x hx).symm⟩

theorem HasPrimitiveOn.mono (h : HasPrimitiveOn I O ν) (hO : O' ⊆ O) : HasPrimitiveOn I O' ν :=
  h.imp fun _ hξ => ⟨hξ.1.mono hO, fun x hx => hξ.2 x (hO hx)⟩

theorem HasPrimitiveOn.add (h : HasPrimitiveOn I O ν) (h' : HasPrimitiveOn I O ν') :
    HasPrimitiveOn I O (ν + ν') := by
  obtain ⟨ξ, hξ, hξd⟩ := h
  obtain ⟨ξ', hξ', hξ'd⟩ := h'
  exact ⟨ξ + ξ', hξ.add hξ', fun x hx => by
    rw [hξ.extDeriv_add hξ' hx, hξd x hx, hξ'd x hx, Pi.add_apply]⟩

/-- A pull-back of a form with a primitive has one. -/
theorem HasPrimitiveOn.pullback {W : Set N}
    {θ : (y : N) → TangentSpace I' y [⋀^Fin (k + 1)]→L[ℝ] ℝ} (h : HasPrimitiveOn I' W θ)
    {f : M → N} (hO : IsOpen O) (hf : ∀ x ∈ O, ContMDiffAt I I' ∞ f x) (hOW : MapsTo f O W) :
    HasPrimitiveOn I O (Manifold.pullback I I' f θ) := by
  obtain ⟨ξ, hξ, hξd⟩ := h
  refine ⟨Manifold.pullback I I' f ξ, hξ.pullback hO hf hOW, fun x hx => ?_⟩
  rw [hξ.extDeriv_pullback hO hf hOW hx]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply, hξd _ (hOW hx)]

/-- A closed form on an open set moved inside itself by a homotopy ending with the identity has a
primitive if its pull-back by the start of the homotopy has one. -/
theorem HasPrimitiveOn.of_homotopy [FiniteDimensional ℝ E] [I.Boundaryless] {G : M × ℝ → M}
    (hO : IsOpen O)
    (hG : ∀ x ∈ O, ∀ t : ℝ, G (x, t) ∈ O ∧ ContMDiffAt (I.prod 𝓘(ℝ)) I ∞ G (x, t))
    (h1 : ∀ x ∈ O, G (x, 1) = x) (hν : IsSmoothFormOn I O ν)
    (hd : ∀ x ∈ O, extDeriv I ν x = 0)
    (h0 : HasPrimitiveOn I O (Manifold.pullback I I (fun y => G (y, 0)) ν)) :
    HasPrimitiveOn I O ν := by
  have h := HasPrimitiveOn.add (exists_extDeriv_eq_sub_pullback hO hG h1 hν hd :
    HasPrimitiveOn I O (ν - Manifold.pullback I I (fun y => G (y, 0)) ν)) h0
  exact h.congr fun x _ => (sub_add_cancel _ _).symm

section NormedSpace

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On a normed space a form is smooth on a set exactly when it is a map smooth at the points
of the set. -/
theorem isSmoothFormOn_self_iff {U : Set P} {η : P → P [⋀^Fin k]→L[ℝ] ℝ} :
    IsSmoothFormOn 𝓘(ℝ, P) (M := P) U η ↔ ∀ x ∈ U, ContDiffAt ℝ ∞ η x := by
  refine forall₂_congr fun x _ => ?_
  rw [show formInChartB 𝓘(ℝ, P) (M := P) x η = η from
    (formInChart_modelSpace 𝓘(ℝ, P) (V := ℝ) x η).trans rfl]
  simp [chartAt_self_eq, contDiffWithinAt_univ]

/-- The wedge of two linear forms, with value `a v * b w - a w * b v` on `(v, w)`. -/
def covectorWedge (a b : P →L[ℝ] ℝ) : P [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0 : Fin 1) a)
    (ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0 : Fin 1) b)

theorem covectorWedge_apply (a b : P →L[ℝ] ℝ) (v w : P) :
    covectorWedge a b ![v, w] = a v * b w - a w * b v := by
  rw [covectorWedge, wedgeOneAt_apply, Fin.sum_univ_two]
  simp [Fin.removeNth_apply, sub_eq_add_neg]

theorem covectorWedge_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (a b : P →L[ℝ] ℝ) (L : Q →L[ℝ] P) :
    (covectorWedge a b).compContinuousLinearMap L = covectorWedge (a.comp L) (b.comp L) :=
  ContinuousAlternatingMap.ext_fin_two fun v w => by
    rw [covectorWedge_apply]
    refine (congrArg (covectorWedge a b) (funext fun i => ?_)).trans
      (covectorWedge_apply a b (L v) (L w))
    fin_cases i <;> rfl

end NormedSpace

end Manifold

end
