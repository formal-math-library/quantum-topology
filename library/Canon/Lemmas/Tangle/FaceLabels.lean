import Canon.Lemmas.Tangle.Pieces
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Planarity of a tangle code from labels of its faces

Euler's formula for a connected diagram follows from a lower bound for the number of its faces.
Such a bound is given by labels of the darts that are constant around the faces, which can be
checked for a diagram with many crossings where the count itself is out of reach.

## Main results

* `TangleB.PD.isPlanar_of_faceLabels`
-/

open CombinatorialMapB Equiv

/-- The orbits are at least as many as the values of an invariant function. -/
theorem CombinatorialMapB.card_le_numOrbits {D K : Type*} [Finite D] {S : Set (Perm D)} (c : D → K)
    (hinv : ∀ g ∈ S, ∀ d, c (g d) = c d) (hsurj : Function.Surjective c) :
    Nat.card K ≤ numOrbits S := by
  have hwell : ∀ a b : D, MulAction.orbitRel (Subgroup.closure S) D a b → c a = c b := by
    intro a b hab
    rw [MulAction.orbitRel_apply] at hab
    obtain ⟨g, rfl⟩ := hab
    exact apply_closure_eq hinv g.2 b
  refine Nat.card_le_card_of_surjective (Quotient.lift c hwell) fun k => ?_
  obtain ⟨d, rfl⟩ := hsurj k
  exact ⟨Quotient.mk _ d, rfl⟩

namespace TangleB.PD

/-- The arcs `edge` of a diagram with `n` crossings and with end points are drawn in the strip as
soon as the diagram is connected and its darts can be given labels that are constant around the
faces, as many different ones as Euler's formula predicts.  Connectedness is given by levels: from
every dart but one there is a step, to the next dart counterclockwise or along an arc, that lowers
the level. -/
theorem isPlanar_of_faceLabels {a b n f : ℕ}
    {edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)}
    (h2 : ∀ d, edge (edge d) = d) (h : ∀ d, edge d ≠ d) (hf : 2 * f = 2 * n + a + b + 2)
    (face : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → Fin f)
    (hface : ∀ d, face (rotPerm n a b (edge d)) = face d) (hsurj : Function.Surjective face)
    (level : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ℕ) (p₀ : Fin a ⊕ Fin b)
    (hlevel : ∀ d, d = Sum.inr p₀ ∨ level (rotPerm n a b d) < level d ∨ level (edge d) < level d) :
    IsPlanar edge := by
  let R : RawPD a b := ⟨n, edge, h2, h, fun _ => true, 0⟩
  refine R.isPlanar_iff.1 (R.isPlanar_iff_euler.2 ?_)
  have hV : n + 1 ≤ numOrbits ({R.rotPerm} : Set (Perm R.Dart)) := by
    refine (le_of_eq ?_).trans (card_le_numOrbits
      (Sum.elim (fun x => some x.1) fun _ => none : R.Dart → Option (Fin n)) ?_ ?_)
    · simp
    · rintro g hg (x | p)
      · rw [Set.mem_singleton_iff.1 hg]
        rfl
      · rw [Set.mem_singleton_iff.1 hg]
        rfl
    · rintro (_ | c)
      · exact ⟨Sum.inr p₀, rfl⟩
      · exact ⟨Sum.inl (c, 0), rfl⟩
  have hF : f ≤ numOrbits ({R.rotPerm * R.edgePerm} : Set (Perm R.Dart)) := by
    refine (le_of_eq (Nat.card_fin f).symm).trans (card_le_numOrbits face (fun g hg d => ?_) hsurj)
    rw [Set.mem_singleton_iff.1 hg]
    exact hface d
  have hE := card_eq_two_mul_numOrbits (α := R.edgePerm) R.edge_edge R.edge_ne
  have hD : Fintype.card R.Dart = 4 * n + (a + b) := by
    simp [RawPD.Dart, RawPD.Crossing, R, mul_comm]
  have hC : numOrbits ({R.rotPerm, R.edgePerm} : Set (Perm R.Dart)) = 1 := by
    refine numOrbits_eq_one (Sum.inr p₀) fun d => ?_
    induction hd : level d using Nat.strong_induction_on generalizing d with
    | _ k ih =>
      subst hd
      rcases hlevel d with rfl | hl | hl
      · exact ⟨1, one_mem _, rfl⟩
      · obtain ⟨g, hg, hgd⟩ := ih _ hl _ rfl
        refine ⟨R.rotPerm⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg, ?_⟩
        rw [Perm.mul_apply, hgd]
        exact R.rotPerm.symm_apply_apply d
      · obtain ⟨g, hg, hgd⟩ := ih _ hl _ rfl
        refine ⟨R.edgePerm * g, mul_mem (Subgroup.subset_closure (by simp)) hg, ?_⟩
        rw [Perm.mul_apply, hgd]
        exact h2 d
  have hle := euler_le R.rotPerm R.edgePerm R.edge_edge R.edge_ne
  omega

end TangleB.PD
