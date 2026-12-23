/-
Coverings with a transitive deck transformation.
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings with a transitive deck transformation

If the powers of a deck transformation are transitive on the fibres, the preimage of a path
connected set over which some point is joined to its translate is path connected.

## Main results

* `FarTopology.CG.apply_zpow_of_comp_eq`: the powers lie over the identity.
* `FarTopology.CG.isPathConnected_preimage_of_joinedIn`: connected preimages.
-/

open Set Topology

namespace FarTopology.CG

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X} {T : E ≃ₜ E}

omit [TopologicalSpace X] in
/-- The powers of a deck transformation lie over the identity. -/
theorem apply_zpow_of_comp_eq (hT : ∀ a, p (T a) = p a) (k : ℤ) (a : E) :
    p ((T ^ k) a) = p a := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_one_add, Homeomorph.mul_apply, hT, ih]
  | pred k ih =>
    have h1 := hT ((T ^ (-(k : ℤ) - 1)) a)
    rw [← Homeomorph.mul_apply, ← zpow_one_add,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring] at h1
    rw [← h1, ih]

/-- **Connected preimages.**  A path connected set of the base over which some point is joined to
its translate has path connected preimage. -/
theorem isPathConnected_preimage_of_joinedIn (hp : IsCoveringMap p) (hT : ∀ a, p (T a) = p a)
    (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) {B : Set X} (hB : IsPathConnected B)
    {e : E} (he : JoinedIn (p ⁻¹' B) e (T e)) : IsPathConnected (p ⁻¹' B) := by
  have hmem : ∀ k : ℤ, MapsTo (⇑(T ^ k)) (p ⁻¹' B) (p ⁻¹' B) := fun k a ha => by
    rwa [mem_preimage, apply_zpow_of_comp_eq hT]
  have hstep : ∀ k : ℤ, JoinedIn (p ⁻¹' B) ((T ^ k) e) ((T ^ (k + 1)) e) := fun k => by
    rw [zpow_add_one, Homeomorph.mul_apply]
    exact (he.map_continuousOn (T ^ k).continuous.continuousOn).mono (hmem k).image_subset
  have hall : ∀ k : ℤ, JoinedIn (p ⁻¹' B) e ((T ^ k) e) := fun k => by
    induction k with
    | zero => simpa using JoinedIn.refl he.source_mem
    | succ k ih => exact ih.trans (hstep k)
    | pred k ih =>
      have h1 := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h1
      exact ih.trans h1.symm
  refine ⟨e, he.source_mem, fun {a} ha => ?_⟩
  obtain ⟨γ, hγ⟩ := hB.joinedIn (p a) ha (p e) he.source_mem
  let γ' := hp.liftPath γ a γ.source
  have hlift : ∀ t, p (γ' t) = γ t := congrFun (hp.liftPath_lifts γ a γ.source)
  obtain ⟨k, hk⟩ := htrans e (γ' 1) ((hlift 1).trans γ.target).symm
  exact ((hall k).trans (hk.symm ▸ ⟨⟨γ', hp.liftPath_zero _ _ _, rfl⟩, fun t => by
    show p (γ' t) ∈ B
    rw [hlift]
    exact hγ t⟩ : JoinedIn (p ⁻¹' B) a _).symm)

end FarTopology.CG
