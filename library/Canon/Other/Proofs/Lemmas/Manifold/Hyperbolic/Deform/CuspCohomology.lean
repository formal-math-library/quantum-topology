import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CocycleExact
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspReduction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndVanishing

/-!
# The cohomology of the core

The core of cusp data has the cohomology that the deformations rest on: closed cochains with
vanishing meridian classes are exact, the classes take all values, and a closed two-cochain whose
primitives in the ends have no classes on the commutator loops is exact.

## Main results

* `Canon.IsCoreCover.hasCuspCohomology`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 EquivariantForm CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- **The cohomology of the core**, for meridian and longitude paths in the ends. -/
theorem IsCoreCover.hasCuspCohomology [Finite ι] [Finite V] (hC : IsCoreCover Γ g h c r)
    (hD : IsCuspData Γ g h m l τ) {x : ι → Γ × V} {P Q : ι → List (Γ × V)}
    (hP : ∀ i, IsEndPath g h c r i (x i) (m i * (x i).1, (x i).2) (P i))
    (hQ : ∀ i, IsEndPath g h c r i (x i) (l i * (x i).1, (x i).2) (Q i)) :
    HasCuspCohomology g h c r m l P Q (endTriples g h c r) where
  exists_coboundary_eq _ hy hd hz := hC.exists_coboundary_eq_of_cocycle_exact hD
    (fun κ hκ hκm => hC.exists_eq_sub_adjoint hD κ hκ hκm) hP hy hd hz
  exists_cuspClass_eq z := hC.exists_cuspClass_eq_of_endVanishing hD hP
    (fun _ hy hd hv => hC.exists_coboundary_eq_of_eq_zero_endMeets hD hP hy hd hv) z
  exists_coboundary_eq_of_loop y hy hd hz := by
    obtain ⟨χ, hχ⟩ := hC.exists_partition hD
    refine hC.exists_coboundary_eq_of_loop_of_endVanishing hD hP hQ
      (fun _ hy hd hv => ?_) hy hd (fun i => ?_) hz
    · obtain ⟨e, he, hde, -⟩ := hC.exists_coboundary_eq_of_eq_zero_endMeets hD hP hy hd hv
      exact ⟨e, he, hde⟩
    · obtain ⟨e, he⟩ := hχ.exists_eq_alternatingSum_endStrip hD hC i (y := y) fun s hs =>
        (if_pos (hs.mono inter_subset_left)).symm.trans (congrFun hd s)
      exact ⟨e, fun s hs => (if_pos hs.meets).trans (he s hs).symm⟩

end Canon

end
