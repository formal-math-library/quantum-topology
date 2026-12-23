/-
The Steenrod squares of formal suspensions are invariants of the stable homotopy type.
-/
import Canon.Lemmas.Topology.FormalSuspensionCohomology
import Canon.Lemmas.Topology.StableSteenrod

/-!
# Stable homotopy invariance of the Steenrod squares

The Steenrod squares are stable cohomology operations: they commute with the homomorphisms
induced by maps of pairs and with the connecting homomorphisms.  Therefore the isomorphisms of
reduced cohomology given by a stable homotopy equivalence of formal suspensions of well-pointed
spaces can be chosen to commute with the Steenrod squares `Topology.FormalSuspension.sq`: the
action of the Steenrod squares on the cohomology modulo 2 is an invariant of the stable
homotopy type.

## Main results

* `AlgebraicTopology.isStableOperation_steenrodSq`.
* `Topology.FormalSuspension.StablyEquivalent.exists_linearEquiv_sq`.
-/

universe u

open AlgebraicTopology

/-- The Steenrod square `Sqᵏ` is a stable cohomology operation of degree `k` on the cohomology
modulo 2. -/
theorem AlgebraicTopology.isStableOperation_steenrodSq (k : ℕ) :
    relativeCohomology.IsStableOperation.{u} (ZMod 2) (ZMod 2) k
      fun (Y : Type u) [TopologicalSpace Y] (S : Set Y) (_ m : ℕ) (h : _ + k = m) =>
        ⇑(steenrodSq k S h) :=
  ⟨fun _ _ _ _ f _ _ hf _ _ h c => map_steenrodSq k h f hf c,
    fun _ _ S T _ _ h h' c => steenrodSq_connecting k S T h h' c⟩

namespace Topology

namespace FormalSuspension

/-- **The Steenrod squares are invariants of the stable homotopy type.**  For stably homotopy
equivalent formal suspensions `E` and `F` of well-pointed spaces there are isomorphisms of the
reduced cohomology modulo 2 of `E` and of `F`, one in each degree, which commute with all
Steenrod squares `Sqᵏ`. -/
theorem StablyEquivalent.exists_linearEquiv_sq {E F : FormalSuspension.{u}}
    (hE : E.space.IsWellPointed) (hF : F.space.IsWellPointed) (h : E.StablyEquivalent F) :
    ∃ e : ∀ i : ℤ, E.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        F.reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (k : ℕ) (i : ℤ) (c : E.reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + k) (sq k E i c) = sq k F i (e i c) := by
  obtain ⟨e₀, he₀⟩ := h.exists_linearEquiv_comm (ZMod 2) (ZMod 2) hE hF
  -- in the degrees `i` at or above both integers, the two sides are cohomology groups of the
  -- spaces, in the degrees `i - E.degree` and `i - F.degree`
  let e : ∀ i : ℤ, E.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      F.reducedCohomology (ZMod 2) (ZMod 2) i := fun i =>
    if hi : E.degree ≤ i ∧ F.degree ≤ i then
      (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E (k := (i - E.degree).toNat) (by omega)).trans
        ((e₀ (i - E.degree).toNat (i - F.degree).toNat (by omega)).trans
          (reducedCohomologyEquiv (ZMod 2) (ZMod 2) F (k := (i - F.degree).toNat)
            (by omega)).symm)
    else (h.nonempty_reducedCohomology_linearEquiv (ZMod 2) (ZMod 2) hE hF i).some
  refine ⟨e, fun k i c => ?_⟩
  by_cases hi : E.degree ≤ i ∧ F.degree ≤ i
  · have hik : E.degree ≤ i + k ∧ F.degree ≤ i + k := ⟨by omega, by omega⟩
    have hn : ((i - E.degree).toNat : ℤ) + E.degree = i := by omega
    have hm : ((i - F.degree).toNat : ℤ) + F.degree = i := by omega
    have hn' : ((i + k - E.degree).toNat : ℤ) + E.degree = i + k := by omega
    have hm' : ((i + k - F.degree).toNat : ℤ) + F.degree = i + k := by omega
    have hnn : (i - E.degree).toNat + k = (i + k - E.degree).toNat := by omega
    have hmm : (i - F.degree).toNat + k = (i + k - F.degree).toNat := by omega
    apply (reducedCohomologyEquiv (ZMod 2) (ZMod 2) F hm').injective
    have h1 : reducedCohomologyEquiv (ZMod 2) (ZMod 2) F hm' (e (i + k) (sq k E i c)) =
        e₀ _ _ (by omega) (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hn' (sq k E i c)) := by
      simp only [e, dif_pos hik, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have h2 : reducedCohomologyEquiv (ZMod 2) (ZMod 2) F hm (e i c) =
        e₀ _ _ (by omega) (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hn c) := by
      simp only [e, dif_pos hi, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have h3 : reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hn' (sq k E i c) =
        steenrodSq k {E.space.pt} hnn (reducedCohomologyEquiv (ZMod 2) (ZMod 2) E hn c) :=
      sq_apply_of_eq k E i c ⟨_, hn'⟩ hnn
    have h4 : reducedCohomologyEquiv (ZMod 2) (ZMod 2) F hm' (sq k F i (e i c)) =
        steenrodSq k {F.space.pt} hmm (reducedCohomologyEquiv (ZMod 2) (ZMod 2) F hm (e i c)) :=
      sq_apply_of_eq k F i (e i c) ⟨_, hm'⟩ hmm
    rw [h1, h3, h4, h2]
    exact he₀ k _ (isStableOperation_steenrodSq k) _ _ _ _ (by omega) (by omega) hnn hmm _
  · -- the reduced cohomology of `E` in degree `i` is zero
    have hsub : Subsingleton (E.reducedCohomology (ZMod 2) (ZMod 2) i) := by
      by_cases hiE : i < E.degree
      · exact subsingleton_reducedCohomology (ZMod 2) (ZMod 2) E hiE
      · have := subsingleton_reducedCohomology (ZMod 2) (ZMod 2) F (i := i) (by omega)
        exact (h.nonempty_reducedCohomology_linearEquiv (ZMod 2) (ZMod 2) hE hF
          i).some.toEquiv.subsingleton
    rw [Subsingleton.elim c 0, map_zero, map_zero, map_zero, map_zero]

end FormalSuspension

end Topology
