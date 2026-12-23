/-
Cocycles mod two on the boundary of listed tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceCocycle
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Cocycles on the boundary of listed tetrahedra

The faces of listed tetrahedra that belong to only one of them form a simplicial complex, the
boundary.  Values mod two on pairs of vertices that add up round each of these faces are the
1-cocycles on the boundary with values in the group with two elements.

## Main definitions

* `Published3.Links.BoundaryCocycle.boundary`: the boundary as a simplicial complex.

## Main results

* `Published3.Links.BoundaryCocycle.isFaceCocycle_iff`: the two notions of a cocycle agree.
-/

open NormalSurfaces.Knottedness.Stage Published2

namespace Published3.Links.BoundaryCocycle

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The **boundary** of listed tetrahedra: the simplicial complex of the faces without partner and
of their edges and vertices. -/
def boundary (v : Fin n → Fin 4 → V) : AbstractSimplicialComplex {x // OnBoundary v x} where
  faces := {s | s.Nonempty ∧ ∃ p, partner v p = none ∧ ∀ x ∈ s, x.1 ∈ faceSet v p}
  isRelLowerSet_faces := fun _ ⟨h0, p, hp, h⟩ =>
    ⟨h0, fun _ hts ht => ⟨ht, p, hp, fun x hx => h x (hts hx)⟩⟩
  singleton_mem x := ⟨Finset.singleton_nonempty x, x.2.imp fun _ hp =>
    ⟨hp.1, fun _ hy => Finset.mem_singleton.1 hy ▸ hp.2⟩⟩

/-- The two notions of a cocycle agree: values mod two on pairs of vertices add up round every face
without partner exactly when they are a 1-cocycle on the boundary. -/
theorem isFaceCocycle_iff (v : Fin n → Fin 4 → V) (w : V → V → ZMod 2) :
    IsFaceCocycle v w ↔
      ∃! c : SimplicialCocycle (boundary v) (Multiplicative (ZMod 2)),
        ∀ a b, {a, b} ∈ boundary v → c a b = Multiplicative.ofAdd (w a b) := by
  rw [SimplicialCocycle.existsUnique_iff]
  constructor
  · rintro h s ⟨-, p, hp, hs⟩ a ha b hb c hc
    exact congrArg Multiplicative.ofAdd (h p hp a (hs a ha) b (hs b hb) c (hs c hc))
  · intro h p hp a ha b hb c hc
    have hmem : {⟨a, p, hp, ha⟩, ⟨b, p, hp, hb⟩, ⟨c, p, hp, hc⟩} ∈ boundary v :=
      ⟨Finset.insert_nonempty _ _, p, hp, by simp [ha, hb, hc]⟩
    exact Multiplicative.ofAdd.injective
      (h _ hmem ⟨a, p, hp, ha⟩ (by simp) ⟨b, p, hp, hb⟩ (by simp) ⟨c, p, hp, hc⟩ (by simp))

end Published3.Links.BoundaryCocycle
