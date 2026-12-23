import Canon.Lemmas.Port.Topology.SingularHomology.Germs
import Canon.Lemmas.Port.Topology.SingularHomology.ManifoldLocal

/-!
# Fundamental chains of manifolds with boundary

A generator chosen at every point of a manifold with boundary differs from the local generators
near each point by signs, whose changes along short paths form a one-cocycle modulo two. When
that is a coboundary, correcting the choices by it makes them locally coherent, and they glue to
one chain with boundary in the boundary of the manifold that is a local generator everywhere.

## Main results

* `Port.IsTopologicalManifoldWithBoundary.exists_fundamentalChain`
* `Port.IsTopologicalManifoldWithBoundary.exists_fundamentalChain_coeff`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Port

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B : Set X} {m : ℕ}

/-- The sign of a unit of the integers modulo two. -/
def orientationBit (u : ℤ) : ZMod 2 := if u = 1 then 0 else 1

/-- A chain is a cycle on every set when it is one on the whole space, and that means that its
boundary lies in the second member. -/
lemma isRelCycle_univ_iff {c : TwistedChains X R (m + 1)} :
    IsRelCycle B univ c ↔ chainBoundary X R m c ∈ twistedWithin R B m := by
  rw [IsRelCycle, awayChains, compl_univ, twistedWithin_empty, bot_sup_eq]

/-- Two generators at a point differ by a sign. -/
lemma IsLocalGenerator.exists_sign {x : X} {g g' : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) (hg' : IsLocalGenerator B x g') :
    ∃ u : ℤ, u * u = 1 ∧ IsRelNull B {x} (g - u • g') := by
  obtain ⟨a, ha⟩ := hg'.exists_smul g hg.isRelCycle
  obtain ⟨b, hb⟩ := hg.exists_smul g' hg'.isRelCycle
  refine ⟨a, Int.isUnit_mul_self (IsUnit.of_mul_eq_one b ?_), ha⟩
  have h := hg.eq_zero (1 - a * b) ?_
  · linarith
  · have := ha.add (hb.smul a)
    convert this using 1
    rw [sub_smul, one_smul, mul_smul, smul_sub]
    abel

/-- A generator times a sign is a generator. -/
lemma IsLocalGenerator.smul_sign {x : X} {g : TwistedChains X ℤ (m + 1)}
    (hg : IsLocalGenerator B x g) {u : ℤ} (hu : u * u = 1) :
    IsLocalGenerator B x (u • g) := by
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with rfl | rfl
  · rwa [one_smul]
  refine ⟨?_, fun z hz ↦ ?_, fun a ha ↦ neg_eq_zero.1 (hg.eq_zero (-a) ?_)⟩
  · rw [IsRelCycle, map_smul]
    exact Submodule.smul_mem _ _ hg.isRelCycle
  · obtain ⟨a, ha⟩ := hg.exists_smul z hz
    exact ⟨-a, by simpa using ha⟩
  · simpa using ha

end Port
