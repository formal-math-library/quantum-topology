/-
The ribbon graphs of the two checkerboard colours of a virtual link diagram are dual.
-/
import Canon.Lemmas.Virtual.StateBands

/-!
# Duality between the two colours

Exchanging the colours of a checkerboard colouring gives a second ribbon graph with the same
edges, one for each classical crossing.  A spanning subgraph of the first and the spanning
subgraph of the second on the other crossings have the same boundary circles.  So each graph with
all its edges has one boundary circle for each region of the other colour, and the signs of the
edges are exchanged.

* `Virtual.LinkDiagram.IsCheckerboardColouring.compl`: the exchanged colouring.
* `Virtual.LinkDiagram.numBoundary_compl`: complementary subgraphs have the same boundary circles.
* `Virtual.LinkDiagram.numBoundary_empty`: without edges there is one circle for each vertex.
* `Virtual.LinkDiagram.numBoundary_univ`: with all edges there is one circle for each region of
  the other colour.
* `Virtual.LinkDiagram.mem_negativeEdges_compl_iff`: the signs are exchanged.
-/

namespace Virtual.LinkDiagram

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The exchange of the colours of a checkerboard colouring is a checkerboard colouring. -/
theorem IsCheckerboardColouring.compl (hχ : D.IsCheckerboardColouring χ) :
    D.IsCheckerboardColouring fun d => !χ d :=
  ⟨fun d => congrArg (!·) (hχ.1 d), fun d => congrArg (!·) (hχ.2 d)⟩

/-- At a crossing a black corner and a white one have different labels over and under. -/
theorem IsCheckerboardColouring.isOver_white (hχ : D.IsCheckerboardColouring χ)
    (a : D.BlackCorner χ) (b : D.BlackCorner fun d => !χ d) (h : b.1.1 = a.1.1) :
    D.code.isOver b.1 = !D.code.isOver a.1 := by
  rw [← hχ.isOver_black a, ← hχ.compl.isOver_black b, h]
  cases D.code.isOver (a.1.1, 0) <;> cases χ (a.1.1, 0) <;> rfl

/-- Without edges a ribbon graph has one boundary circle for each vertex. -/
theorem numBoundary_empty (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph χ hχ).numBoundary ∅ = Nat.card (BlackRegion hχ) := by
  classical
  let G := D.ribbonGraph χ hχ
  have hflip : G.flipOn ∅ = 1 := Equiv.ext fun h => if_neg id
  let f : Quotient (Equiv.Perm.SameCycle.setoid G.next) → Set.range G.vert :=
    Quotient.lift (fun h => ⟨G.vert h, h, rfl⟩) fun a b hab => by
      obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hab : G.next.SameCycle a b)
      refine Subtype.ext ?_
      subst hn
      clear hab
      show G.vert a = G.vert ((G.next ^ n) a)
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.vert_next, ih]
  have hf : Function.Bijective f := by
    constructor
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
      intro e
      obtain ⟨n, hn⟩ := G.exists_pow_next_eq a b (congrArg Subtype.val e)
      exact Quotient.sound ⟨n, by rw [zpow_natCast]; exact hn⟩
    · rintro ⟨_, h, rfl⟩
      exact ⟨Quotient.mk _ h, rfl⟩
  show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (G.next * G.flipOn ∅))) +
    (Set.range G.vert)ᶜ.ncard = _
  rw [hflip, mul_one, Nat.card_eq_of_bijective f hf, Nat.card_coe_set_eq,
    Set.ncard_add_ncard_compl]

/-- **Duality.**  If a subgraph for one colour has its edges exactly at the crossings at which a
subgraph for the other colour has none, then the two have as many boundary circles. -/
theorem numBoundary_compl (hχ : D.IsCheckerboardColouring χ)
    (F : Set (D.ribbonGraph χ hχ).Edge)
    (F' : Set (D.ribbonGraph (fun d => !χ d) hχ.compl).Edge)
    (hF : ∀ (a : D.BlackCorner χ) (b : D.BlackCorner fun d => !χ d), b.1.1 = a.1.1 →
      ((D.ribbonGraph (fun d => !χ d) hχ.compl).edgeOf b ∈ F' ↔
        (D.ribbonGraph χ hχ).edgeOf a ∉ F)) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).numBoundary F' =
      (D.ribbonGraph χ hχ).numBoundary F := by
  classical
  obtain ⟨e, he⟩ := exists_ribbonGraph_edgeEquiv hχ
  let l : D.ClassicalCrossing → Bool := fun c => D.code.isOver (c.1, 0) == χ (c.1, 0)
  let s : D.State := fun c => if e.symm c ∈ F then l c else !l c
  have hs : ∀ h : D.BlackCorner χ,
      (D.ribbonGraph χ hχ).edgeOf h ∈ F ↔ s ⟨h.1.1, h.2.1⟩ = D.code.isOver h.1 := by
    intro h
    have e1 : e.symm ⟨h.1.1, h.2.1⟩ = (D.ribbonGraph χ hχ).edgeOf h := by
      rw [← he h, Equiv.symm_apply_apply]
    simp only [s, l, e1, hχ.isOver_black h]
    by_cases hh : (D.ribbonGraph χ hχ).edgeOf h ∈ F <;>
      cases D.code.isOver h.1 <;> simp [hh]
  rw [numBoundary_ribbonGraph hχ F s hs, numBoundary_ribbonGraph hχ.compl F' s]
  intro b
  obtain ⟨i, hi⟩ := hχ.exists_black b.2.1
  let a : D.BlackCorner χ := ⟨(b.1.1, i), b.2.1, hi⟩
  rw [hF a b rfl, hχ.isOver_white a b rfl, hs a]
  show ¬(s ⟨b.1.1, b.2.1⟩ = D.code.isOver a.1) ↔ _
  cases s ⟨b.1.1, b.2.1⟩ <;> cases D.code.isOver a.1 <;> decide

/-- With all its edges the ribbon graph of one colour has one boundary circle for each region of
the other colour. -/
theorem numBoundary_univ (hχ : D.IsCheckerboardColouring χ) :
    (D.ribbonGraph χ hχ).numBoundary Set.univ = Nat.card (BlackRegion hχ.compl) := by
  rw [← numBoundary_empty hχ.compl,
    numBoundary_compl hχ Set.univ ∅ fun a b _ => iff_of_false id (not_not.2 trivial)]

/-- An edge is negative for one colour exactly when the edge of that crossing is positive for
the other. -/
theorem mem_negativeEdges_compl_iff (hχ : D.IsCheckerboardColouring χ)
    (a : D.BlackCorner χ) (b : D.BlackCorner fun d => !χ d) (h : b.1.1 = a.1.1) :
    (D.ribbonGraph (fun d => !χ d) hχ.compl).edgeOf b ∈
        D.negativeEdges (fun d => !χ d) hχ.compl ↔
      (D.ribbonGraph χ hχ).edgeOf a ∉ D.negativeEdges χ hχ := by
  rw [mem_negativeEdges_iff, mem_negativeEdges_iff, hχ.isOver_white a b h]
  cases D.code.isOver a.1 <;> decide

end Virtual.LinkDiagram
