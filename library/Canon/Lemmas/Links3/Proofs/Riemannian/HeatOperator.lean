import Canon.Lemmas.Links3.Proofs.Riemannian.DataLaplacian
import Canon.Lemmas.Riemannian.Tensor.Evolution
import Canon.Published3.Riemannian.HeatOperator

/-!
# The heat operator in components

The proofs about the Ricci flow compute with tensors over an algebra of functions of time and
space, and use the heat operator `TensorCalc.LeviCivita.heat` for a derivation in time. For data
realised by metrics in coordinates it is the official heat operator
`Published3.Riemannian.heatOperator`.

## Main results

* `Published3.Links.HeatOperator.heat_eq`: for a metric at one time.
* `Published3.Links.HeatOperator.heat_flow_eq`: for a Ricci flow in coordinates.
-/

open Riemannian.Coord TensorCalc
open Published3.Links.LeviCivitaData (IsRealised isRealised_flow)
open scoped Topology

namespace Published3.Links.HeatOperator

variable {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ Fin m)

/-- **The heat operator.** The data `C` are realised at the time `t` by the metric `g t`. If a
tensor `T`, with slots numbered by `e`, has the components `S t` and the derivation `D` gives their
derivatives in time, then its heat operator has the components of the official one. -/
theorem heat_eq {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
    {D : Derivation ℝ A A} {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {t : ℝ}
    {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ} (h : IsRealised C (g t) U φ) {T : (κ → Fin n) → A}
    {S : ℝ → Riemannian.CovariantTensor n m}
    (hS : ∀ (y : U) I, φ y (T I) = S t (I ∘ e.symm) y) (y : U) (I : κ → Fin n)
    (hD : φ y (D (T I)) = deriv (fun s => S s (I ∘ e.symm) y) t) :
    φ y (C.heat D T I) = Riemannian.heatOperator g S t (I ∘ e.symm) y := by
  have hI : (fun s => (I ∘ e.symm) (e s)) = I := funext fun s => congrArg I (e.symm_apply_apply s)
  have hJ (J : Fin m → Fin n) : (fun s => J (e s)) ∘ e.symm = J :=
    funext fun s => congrArg J (e.apply_symm_apply s)
  have hT : ∀ (z : U) J, φ z (reindex e T J) = S t J z := fun z J =>
    (hS z _).trans (congrArg (S t · z) (hJ J))
  have h1 : C.heat D T I = D (T I) - C.lap (reindex e T) (I ∘ e.symm) := by
    refine (congrArg (C.heat D T) hI).symm.trans ((congrFun (C.heat_reindex D e T) _).symm.trans ?_)
    exact congrArg (fun J => D (T J) - C.lap (reindex e T) (I ∘ e.symm)) hI
  rw [h1, map_sub, hD, DataLaplacian.lap_eq h hT]
  rfl

/-- **Ricci flows.** For a Ricci flow in coordinates and a tensor on space and time with the
components `S`, the two heat operators agree at all times inside the interval of the flow. -/
theorem heat_flow_eq (α : FlowData n) {T : (κ → Fin n) → smoothAlgebra α.dom}
    {S : ℝ → Riemannian.CovariantTensor n m}
    (hS : ∀ (p : α.dom) I, evalAt p (T I) = S p.1.1 (I ∘ e.symm) p.1.2) (p : α.dom)
    (hp : α.I ∈ 𝓝 p.1.1) (I : κ → Fin n) :
    evalAt p (α.leviCivita.heat α.timeDeriv T I) =
      Riemannian.heatOperator α.G S p.1.1 (I ∘ e.symm) p.1.2 :=
  heat_eq e (isRealised_flow α p.2.1) (fun y J => hS ⟨(p.1.1, y), p.2.1, y.2⟩ J) ⟨p.1.2, p.2.2⟩ I
    ((FlowData.hasDerivWithinAt_evalAt (F := fun s => S s (I ∘ e.symm))
      (fun q => hS q I) p).hasDerivAt hp).deriv.symm

end Published3.Links.HeatOperator
