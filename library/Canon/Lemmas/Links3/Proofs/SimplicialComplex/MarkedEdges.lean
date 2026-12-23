import Canon.Lemmas.LowDimensionalTopology.Tower.SlideWalks
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Mathlib.Data.ZMod.Defs

/-!
# Marked edges and cocycles modulo two

A proof marks edges of a complex, an even number on every triangle. The triangles are given by a
relation of three vertices. The marked edges are those where an official simplicial 1-cocycle with
values in the group of order two is not trivial.

## Main results

* `Published3.Links.MarkedEdges.isMarking_iff`
-/

open LowDimensionalTopology.Tower Published2

namespace Published3.Links.MarkedEdges

variable {V : Type*} [DecidableEq V] {F : V → V → V → Prop} {X : V → V → Prop} [DecidableRel X]

/-- **Markings and cocycles.** Let every vertex be a face. Then the edges `X` are a marking for the
faces `F` exactly if `F` tells which vertices span a simplex of a simplicial complex and the
function that is `1` on `X` and `0` elsewhere is an official 1-cocycle with values in `ℤ/2`. The
relation `X` of a marking is symmetric and irreflexive for all vertices, whereas the cocycle has
these properties on the edges of the complex. -/
theorem isMarking_iff (hF : ∀ a, F a a a) :
    IsMarking F X ↔ (∀ a b, X a b → X b a) ∧ (∀ a, ¬ X a a) ∧
      ∃ K : AbstractSimplicialComplex V, (∀ a b c, F a b c ↔ {a, b, c} ∈ K) ∧
        ∃! c : SimplicialCocycle K (Multiplicative (ZMod 2)), ∀ a b, {a, b} ∈ K →
          c a b = Multiplicative.ofAdd (if X a b then 1 else 0) := by
  have hz (a b c : V) : Multiplicative.ofAdd (if X a b then 1 else 0 : ZMod 2) *
      Multiplicative.ofAdd (if X b c then 1 else 0 : ZMod 2) =
        Multiplicative.ofAdd (if X a c then 1 else 0 : ZMod 2) ↔ (X a c ↔ (X a b ↔ ¬ X b c)) := by
    by_cases h1 : X a b <;> by_cases h2 : X b c <;> by_cases h3 : X a c <;>
      simp [h1, h2, h3] <;> decide
  constructor
  · intro h
    let K : AbstractSimplicialComplex V :=
      { faces := {s | s.Nonempty ∧ ∃ a b c, F a b c ∧ s ⊆ {a, b, c}}
        isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht hn =>
          ⟨hn, hs.2.imp fun a => Exists.imp fun b => Exists.imp fun c h => ⟨h.1, ht.trans h.2⟩⟩⟩
        singleton_mem := fun a => ⟨Finset.singleton_nonempty a, a, a, a, hF a, by simp⟩ }
    have hK (a b c : V) : F a b c ↔ {a, b, c} ∈ K := by
      refine ⟨fun h => ⟨by simp, a, b, c, h, subset_rfl⟩, fun ⟨_, x, y, z, hx, hs⟩ => ?_⟩
      have h1 := @h.swap
      have h2 := @h.rot
      have h3 := @h.dup
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at hs
      grind
    refine ⟨fun a b => h.symm, h.irrefl, K, hK, SimplicialCocycle.existsUnique_iff.2
      fun s hs a ha b hb c hc => (hz a b c).2 (h.even ?_)⟩
    exact (hK a b c).2 ((K.isRelLowerSet_faces hs).2
      (by simp [Finset.insert_subset_iff, ha, hb, hc]) (by simp))
  · rintro ⟨h1, h2, K, hK, hc⟩
    rw [SimplicialCocycle.existsUnique_iff] at hc
    refine ⟨fun {a b c} h => ?_, fun {a b c} h => ?_, fun {a b c} h => ?_, fun {a b} => h1 a b, h2,
      fun {a b c} h => (hz a b c).1 (hc _ ((hK a b c).1 h) a (by simp) b (by simp) c (by simp))⟩
    · rwa [hK, Finset.insert_comm, ← hK]
    · rwa [hK, Finset.pair_comm, ← hK]
    · exact (hK a a b).2 ((K.isRelLowerSet_faces ((hK a b c).1 h)).2 (by simp) (by simp))

end Published3.Links.MarkedEdges
