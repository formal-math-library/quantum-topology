/-
The admissible diagrams of the Fuss–Catalan algebra with two colours and `n = 2`: there are
three of them.
-/
import Canon.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The Fuss–Catalan algebra with two colours on four strands

For two colours and `n = 2` the boundary points of an edge are coloured `0 1 1 0`.  A diagram on
four strands in which every string joins two points of one colour is the identity, the generator
which joins the two middle points of each edge, or the diagram with two nested arcs on each edge.
So the Fuss–Catalan algebra `FC(2, a₁, a₂)` has rank `3`, the Fuss–Catalan number
`1 / (2 n + 1) * (3 n).choose n` for `n = 2`.

## Main results

* `TemperleyLiebB.FussCatalan.eq_of_isColoured_two_two`: the three admissible diagrams.
* `TemperleyLiebB.FussCatalan.natCard_colouredDiagram_two_two`: there are three of them.
* `TemperleyLiebB.FussCatalan.finrank_two_two`: the rank of the algebra is `3`.

The pairing of an admissible diagram sends every boundary point to one of the three other
points of its colour.  Among the tables of such values the pairings of diagrams are found by
`decide`, first on the four points of the first colour and then on the others.
-/

namespace TemperleyLiebB

open Sum

namespace FussCatalan

/-- The pairing of the diagram on four strands with two nested arcs on each edge. -/
def nestPartner : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 :=
  Sum.elim ![inl 3, inl 2, inl 1, inl 0] ![inr 3, inr 2, inr 1, inr 0]

/-- The diagram on four strands with two nested arcs on each edge. -/
def nest : Diagram (2 * 2) (2 * 2) :=
  (⟨nestPartner, by decide⟩ : Diagram 4 4)

/-- The three other boundary points of the colour of a boundary point, for two colours and four
points on each edge. -/
def mates : Fin 4 ⊕ Fin 4 → List (Fin 4 ⊕ Fin 4) :=
  Sum.elim
    ![[inl 3, inr 0, inr 3], [inl 2, inr 1, inr 2], [inl 1, inr 1, inr 2], [inl 0, inr 0, inr 3]]
    ![[inl 0, inl 3, inr 3], [inl 1, inl 2, inr 2], [inl 1, inl 2, inr 1], [inl 0, inl 3, inr 0]]

/-- A boundary point of the colour of another one is one of its three mates. -/
theorem mem_mates {x y : Fin 4 ⊕ Fin 4}
    (hc : boundaryColour (FussCatalan.colour 2) y = boundaryColour (FussCatalan.colour 2) x)
    (hne : y ≠ x) : y ∈ mates x := by
  have key : ∀ x y : Fin 4 ⊕ Fin 4,
      boundaryColour (FussCatalan.colour 2) y = boundaryColour (FussCatalan.colour 2) x → y ≠ x →
      ∃ z ∈ mates x, z = y := by
    decide
  obtain ⟨z, hz, rfl⟩ := key x y hc hne
  exact hz

/-- The mates of the four boundary points of the first colour have the first colour. -/
theorem mem_of_mem_mates : ∀ x ∈ ([inl 0, inl 3, inr 0, inr 3] : List (Fin 4 ⊕ Fin 4)),
    ∀ y ∈ mates x, ∃ z ∈ ([inl 0, inl 3, inr 0, inr 3] : List (Fin 4 ⊕ Fin 4)), z = y := by
  decide

/-- Among the tables of values which send every boundary point to one of its mates, the
pairings of diagrams are the identity, the middle generator and the nested diagram. -/
theorem eq_of_isDiagram_elim :
    ∀ a ∈ mates (inl 0), ∀ d ∈ mates (inl 3), ∀ a' ∈ mates (inr 0), ∀ d' ∈ mates (inr 3),
      Sum.elim ![a, inl 1, inl 2, d] ![a', inr 1, inr 2, d'] a = inl 0 →
      Sum.elim ![a, inl 1, inl 2, d] ![a', inr 1, inr 2, d'] d = inl 3 →
      Sum.elim ![a, inl 1, inl 2, d] ![a', inr 1, inr 2, d'] a' = inr 0 →
      Sum.elim ![a, inl 1, inl 2, d] ![a', inr 1, inr 2, d'] d' = inr 3 →
    ∀ b ∈ mates (inl 1), ∀ c ∈ mates (inl 2), ∀ b' ∈ mates (inr 1), ∀ c' ∈ mates (inr 2),
      IsDiagram (Sum.elim ![a, b, c, d] ![a', b', c', d']) →
      Sum.elim ![a, b, c, d] ![a', b', c', d'] = idPartner 4 ∨
      Sum.elim ![a, b, c, d] ![a', b', c', d'] = cupCapPartner 1 (by norm_num) ∨
      Sum.elim ![a, b, c, d] ![a', b', c', d'] = nestPartner := by
  decide

/-- A function on the boundary points of the strip with four points on each edge is given by
the table of its values. -/
theorem eq_elim (f : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4) :
    f = Sum.elim ![f (inl 0), f (inl 1), f (inl 2), f (inl 3)]
      ![f (inr 0), f (inr 1), f (inr 2), f (inr 3)] := by
  funext x
  rcases x with i | i <;> fin_cases i <;> rfl

/-- **The admissible diagrams for two colours and `n = 2`.**  The pairing of a diagram on four
strands in which every string joins two points of one colour of the colouring `0 1 1 0` is the
pairing of the identity, of the generator in the middle, or of the nested diagram. -/
theorem eq_of_isColoured_two_two {f : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4} (hf : IsDiagram f)
    (hc : ∀ x, boundaryColour (FussCatalan.colour 2) (f x) =
      boundaryColour (FussCatalan.colour 2) x) :
    f = idPartner 4 ∨ f = cupCapPartner 1 (by norm_num) ∨ f = nestPartner := by
  have hm : ∀ x, f x ∈ mates x := fun x => mem_mates (hc x) (hf.2.1 x)
  -- on the four points of the first colour the table does not depend on the other values
  have h0 : ∀ x ∈ ([inl 0, inl 3, inr 0, inr 3] : List (Fin 4 ⊕ Fin 4)),
      Sum.elim ![f (inl 0), inl 1, inl 2, f (inl 3)] ![f (inr 0), inr 1, inr 2, f (inr 3)]
        (f x) = x := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_of_mem_mates x hx (f x) (hm x)
    have h1 : Sum.elim ![f (inl 0), inl 1, inl 2, f (inl 3)]
        ![f (inr 0), inr 1, inr 2, f (inr 3)] z = f z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> rfl
    rw [← hzx, h1, hzx, hf.1 x]
  have key := eq_of_isDiagram_elim (f (inl 0)) (hm _) (f (inl 3)) (hm _) (f (inr 0)) (hm _)
    (f (inr 3)) (hm _) (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp)) (h0 _ (by simp))
    (f (inl 1)) (hm _) (f (inl 2)) (hm _) (f (inr 1)) (hm _) (f (inr 2)) (hm _)
    (by rw [← eq_elim f]; exact hf)
  rwa [← eq_elim f] at key

/-- The three admissible diagrams for two colours and `n = 2`: the identity, the generator in
the middle and the nested diagram. -/
def colouredDiagramTwoTwo : Fin 3 → ColouredDiagram (FussCatalan.colour 2) (2 * 2) (2 * 2) :=
  ![ColouredDiagram.id (FussCatalan.colour 2) (2 * 2),
    ⟨Diagram.cupCap 1 (by norm_num), Diagram.isColoured_cupCap _ _ (by decide)⟩,
    ⟨nest, by decide⟩]

/-- For two colours and `n = 2` the admissible diagrams are the identity, the generator in the
middle and the nested diagram, and these three are different. -/
theorem bijective_colouredDiagramTwoTwo : Function.Bijective colouredDiagramTwoTwo := by
  constructor
  · intro i j hij
    have h1 : ∀ i j : Fin 3, (colouredDiagramTwoTwo i).1.1 (inl 1) =
        (colouredDiagramTwoTwo j).1.1 (inl 1) → (colouredDiagramTwoTwo i).1.1 (inl 0) =
        (colouredDiagramTwoTwo j).1.1 (inl 0) → i = j := by
      decide
    exact h1 i j (by rw [hij]) (by rw [hij])
  · intro D
    rcases eq_of_isColoured_two_two (f := D.1.1) D.1.2 D.2 with h | h | h
    · exact ⟨0, Subtype.ext (Subtype.ext h.symm)⟩
    · exact ⟨1, Subtype.ext (Subtype.ext h.symm)⟩
    · exact ⟨2, Subtype.ext (Subtype.ext h.symm)⟩

/-- **There are three admissible diagrams for two colours and `n = 2`**: the Fuss–Catalan
number `1 / (2 n + 1) * (3 n).choose n` for `n = 2`. -/
theorem natCard_colouredDiagram_two_two :
    Nat.card (ColouredDiagram (FussCatalan.colour 2) (2 * 2) (2 * 2)) = 3 := by
  rw [← Nat.card_eq_of_bijective _ bijective_colouredDiagramTwoTwo, Nat.card_fin]

universe u

/-- **The Fuss–Catalan algebra `FC(2, a₁, a₂)` has rank `3`** over a nontrivial commutative
ring. -/
theorem finrank_two_two {K : Type u} [CommRing K] [Nontrivial K] (a : Fin 2 → K) :
    Module.finrank K (FussCatalan K a 2) = 3 := by
  rw [Module.finrank_eq_nat_card_basis (basis K a 2), natCard_colouredDiagram_two_two]

end FussCatalan

end TemperleyLiebB
