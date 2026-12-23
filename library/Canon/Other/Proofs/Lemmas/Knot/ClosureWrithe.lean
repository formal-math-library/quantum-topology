import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ClosureCycle
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Braids closing to a knot

Stabilisations bring the exponent sum of a braid that closes to a knot to zero, so every knot is a
closed braid of writhe zero.
-/

noncomputable section

namespace Canon.BraidGroup

/-- A stabilised braid closes to the same links. -/
lemma IsClosure.stabilization {n : ℕ} {β : BraidGroup n} {L : Link} (hn : 0 < n)
    (h : β.IsClosure L) (positive : Bool) :
    (BraidGroup.stabilization hn β positive).IsClosure L := by
  obtain ⟨L', hL'⟩ := exists_link_isClosure (BraidGroup.stabilization hn β positive)
  have hiso := MarkovEquivalent.isIsotopic (β := BraidGroup.stabilization hn β positive) (γ := β)
    (Relation.EqvGen.rel _ _ (MarkovMove.destabilization hn β positive)) hL' h
  obtain ⟨w, hw, hrep⟩ := hL'
  exact ⟨w, hw, hrep.of_isIsotopic hiso⟩

/-- A stabilisation moves the exponent sum by one. -/
lemma exponentSum_stabilization {n : ℕ} (hn : 0 < n) (β : BraidGroup n) (positive : Bool) :
    exponentSum (BraidGroup.stabilization hn β positive) =
      exponentSum β * Multiplicative.ofAdd (if positive then (1 : ℤ) else -1) := by
  have hi : exponentSum (inclusion n.le_succ β) = exponentSum β :=
    DFunLike.congr_fun (hom_ext (φ := exponentSum.comp (inclusion n.le_succ))
      (ψ := exponentSum) fun i => by simp) β
  cases positive <;> simp [BraidGroup.stabilization, hi]

/-- Every knot is the closure of a braid with exponent sum zero. -/
theorem exists_isClosure_exponentSum_eq_one (K : Knot) :
    ∃ (n : ℕ) (β : BraidGroup n), β.IsClosure K.1 ∧ exponentSum β = 1 := by
  suffices key : ∀ (m n : ℕ) (β : BraidGroup n), β.IsClosure K.1 →
      (exponentSum β).toAdd.natAbs = m →
        ∃ (n : ℕ) (β : BraidGroup n), β.IsClosure K.1 ∧ exponentSum β = 1 by
    obtain ⟨n, β, hβ⟩ := K.1.exists_closure
    exact key _ n β hβ rfl
  intro m
  induction m with
  | zero => exact fun n β hβ h => ⟨n, β, hβ, by
      rw [Int.natAbs_eq_zero] at h
      exact Multiplicative.toAdd.injective h⟩
  | succ m ih =>
    intro n β hβ h
    refine ih _ (BraidGroup.stabilization hβ.sameCycle.1 β
      (decide ((exponentSum β).toAdd < 0))) (hβ.stabilization _ _) ?_
    rw [exponentSum_stabilization, toAdd_mul, toAdd_ofAdd]
    split_ifs with hlt <;> simp at hlt <;> omega

end Canon.BraidGroup

end
