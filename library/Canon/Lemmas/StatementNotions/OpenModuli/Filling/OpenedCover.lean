/-
The cover of a capped surface over the surface without half discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Push
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covers of a capped surface without its half discs

In a connected cover of a capped surface without the free boundary, the points over the surface
without the half discs form a connected set: the push of the surface off the half discs lifts to the
cover.

## Main results

* `StatementNotions.OpenModuli.isPathConnected_preimage_of_push`.
* `StatementNotions.OpenModuli.CappedSurface.isPathConnected_cover_opened`.
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- If a homotopy that starts at the identity keeps a set and carries the whole space into it, the
points of a path connected cover over this set form a path connected set. -/
theorem isPathConnected_preimage_of_push {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [PathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p) {U : Set X} (F : C(I × X, X))
    (h0 : ∀ x, F (0, x) = x) (hU : ∀ t, ∀ x ∈ U, F (t, x) ∈ U) (h1 : ∀ x, F (1, x) ∈ U) :
    IsPathConnected (p ⁻¹' U) := by
  let H : C(I × E, X) := F.comp ((ContinuousMap.id I).prodMap ⟨p, hp.continuous⟩)
  let L : C(I × E, E) := hp.liftHomotopy H (.id E) fun e => h0 (p e)
  have hL0 : ∀ e, L (0, e) = e := fun e => hp.liftHomotopy_zero _ _ _ _
  have hL : ∀ t e, F (t, p e) ∈ U → L (t, e) ∈ p ⁻¹' U := fun t e =>
    (congrFun (hp.liftHomotopy_lifts H (.id E) fun e => h0 (p e)) (t, e)).symm ▸ id
  obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E)
  have hrange : IsPathConnected (range fun e => L (1, e)) :=
    isPathConnected_range (L.continuous.comp (Continuous.prodMk_right 1))
  have hsub : range (fun e => L (1, e)) ⊆ p ⁻¹' U := by
    rintro _ ⟨e, rfl⟩
    exact hL 1 e (h1 (p e))
  refine ⟨L (1, e₀), hsub ⟨e₀, rfl⟩, fun {e} he => ?_⟩
  refine ((hrange.joinedIn _ ⟨e₀, rfl⟩ _ ⟨e, rfl⟩).mono hsub).trans (JoinedIn.symm ⟨
    { toFun := fun t => L (t, e)
      continuous_toFun := L.continuous.comp (Continuous.prodMk_left e)
      source' := hL0 e
      target' := rfl }, fun t => ?_⟩)
  exact hL t e (hU t _ he)

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι)

/-- Pushing keeps the surface without the free boundary. -/
theorem pushMap_notMem_free (t : I) {x : M.carrier} (hx : x ∉ M.free) : M.pushMap t x ∉ M.free := by
  obtain ⟨i, y, rfl⟩ | hx' := M.exists_cap_eq_or x
  · intro h
    have h1 : (𝓡∂ 2).IsBoundaryPoint (push t y) :=
      ((M.isLocalDiffeomorph_cap i _).isBoundaryPoint_iff (by simp)).2 (M.pushMap_cap t i y ▸ h.1)
    have h2 : (push t y).1 0 = 0 := Manifold.isBoundaryPoint_halfSpace_iff.1 h1
    have h3 : y.1 0 + pushLength t y = 0 := h2
    have h4 : pushLength t y = 0 := le_antisymm (by linarith [y.2]) (pushLength_nonneg t y)
    have h5 : push t y = y := by
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp [push, h4]
    rw [pushMap_cap, h5] at h
    exact hx h
  · rwa [M.pushMap_of_notMem t hx']

/-- **The points of a cover over the surface without the half discs** form a connected set. -/
theorem isPathConnected_cover_opened [Finite ι] {E : Type*} [TopologicalSpace E]
    [PathConnectedSpace E] {p : E → {x : M.carrier // x ∉ M.free}} (hp : IsCoveringMap p) :
    IsPathConnected {v | (p v).1 ∈ M.opened} :=
  isPathConnected_preimage_of_push hp (U := {x | x.1 ∈ M.opened})
    ⟨fun q => ⟨M.pushMap q.1 q.2, M.pushMap_notMem_free q.1 q.2.2⟩,
      (M.continuous_pushMap.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    (fun x => Subtype.ext (M.pushMap_zero x)) (fun t _ hx => M.pushMap_mem_opened t hx)
    fun x => M.pushMap_one_mem_opened x

end CappedSurface

end StatementNotions.OpenModuli

end
