import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap

/-!
# The replacement of a diagram by itself, and the empty diagram

With one mark on each edge and circle a diagram replaces itself with nothing inside. The cube of
the empty diagram has no differentials, so the constant chain is a class that is not zero.
-/

noncomputable section

open MvPolynomial

namespace Canon

namespace LinkHomology.KhovanovRozansky

open Marking (ofLink)

variable (D : LinkDiagram)

/-- With one mark on each edge every free circle has a positive number of marks. -/
lemma ofLink_circleMarks_pos (k : Fin D.numFreeCircles) : 0 < (ofLink D).circleMarks k := one_pos

/-- The relabelling of a diagram by the identity. -/
def _root_.Canon.LinkDiagram.identityRelabelling : D.Relabelling D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩

/-- A diagram with one mark on each edge replaced by itself, nothing being inside. -/
def DiagramMatching.identity : DiagramMatching D D where
  marking := ofLink D
  marking' := ofLink D
  circleMarks_pos := ofLink_circleMarks_pos D
  circleMarks_pos' := ofLink_circleMarks_pos D
  crossings := PEquiv.refl _
  marks := PEquiv.refl _
  arcs := PEquiv.refl _
  isPositive_eq c c' h := by obtain rfl : c = c' := Option.some.inj h; rfl
  slot_eq c c' h k := by
    obtain rfl : c = c' := Option.some.inj h
    by_cases hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (c, k)) = true
    · refine ⟨.inl ⟨⟨.inl (c, k), hy⟩, (0 : Fin 1)⟩, _, rfl, ?_, ?_⟩ <;>
        exact (dif_pos hy).trans rfl
    · refine ⟨.inl ⟨⟨.inl (D.edge (c, k)), ?_⟩, (0 : Fin 1)⟩, _, rfl, ?_, ?_⟩
      · have := isSource_edge (VirtualTangleDiagram.ofLinkDiagram D) (.inl (c, k))
        rw [Bool.eq_false_iff.2 hy] at this
        exact this
      all_goals exact (dif_neg hy).trans rfl
  arc_eq j j' h := by
    obtain rfl : j = j' := Option.some.inj h
    have hj := List.get_mem (ofLink D).arcs j
    simp only [Marking.ofLink_arcs] at hj
    obtain ⟨f, -, hf⟩ := List.mem_map.1 hj
    refine ⟨.inr ⟨f, (0 : Fin 1)⟩, _, .inr ⟨f, (0 : Fin 1)⟩, _, rfl, rfl,
      ?_, ?_⟩ <;> exact hf.symm

variable {D} {n : ℕ}

/-- The zero map commutes with the outside. -/
lemma DiagramMatching.isOutsideLinear_zero {D' : LinkDiagram} (L : DiagramMatching D D')
    (p h : ZMod 2) : L.IsOutsideLinear p h 0 :=
  ⟨fun _ _ _ v => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- The zero map is homogeneous of every degree. -/
lemma DiagramMatching.isHomogeneous_zero {D' : LinkDiagram} (L : DiagramMatching D D')
    (p : ZMod 2) (h q : ℤ) : L.IsHomogeneous n p h q 0 :=
  fun _ _ _ _ _ _ _ a b hb => absurd (by simp) hb

/-- The zero map is null-homotopic. -/
lemma DiagramMatching.isNullHomotopic_zero {D' : LinkDiagram} (L : DiagramMatching D D')
    (p : ZMod 2) (q : ℤ) : L.IsNullHomotopic n p q 0 :=
  ⟨0, 0, L.isOutsideLinear_zero p 1, L.isHomogeneous_zero p (-1) q, by simp,
    L.isOutsideLinear_zero _ 0, L.isHomogeneous_zero _ 0 _, by simp⟩

/-- The empty diagram. -/
abbrev emptyDiagram : LinkDiagram := LinkDiagram.circles 0

/-- In the empty diagram the factorizations have no differential. -/
lemma factorizationDifferential_emptyDiagram (n : ℕ) (w : CubeChain emptyDiagram) :
    factorizationDifferential n emptyDiagram w = 0 := by
  funext s S
  have : IsEmpty (Fin (numRows emptyDiagram)) := Fin.isEmpty
  show koszulDifferential (R := MarkRing emptyDiagram) _ _ (w s) S = 0
  simp only [koszulDifferential, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.eq_empty_of_isEmpty Sᶜ, Finset.eq_empty_of_isEmpty S]
  simp

/-- A diagram without crossings has no edges in its cube. -/
lemma linkCubeDifferential_of_isEmpty {D : LinkDiagram} (n : ℕ)
    (hD : IsEmpty (Fin D.numCrossings)) (w : CubeChain D) :
    linkCubeDifferential n D w = 0 := by
  funext s
  simp only [linkCubeDifferential, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun c _ => hD.elim c

/-- The empty diagram has no boundaries but zero. -/
lemma complexBoundaries_emptyDiagram (n : ℕ) (i j : ℤ) :
    complexBoundaries n emptyDiagram i j = ⊥ := by
  refine le_bot_iff.1 (sup_le ?_ ?_) <;> rintro _ ⟨u, -, rfl⟩
  · exact factorizationDifferential_emptyDiagram n u
  · exact linkCubeDifferential_of_isEmpty n (D := emptyDiagram) Fin.isEmpty u

/-- The constant chain is a cycle of degree zero of the empty diagram. -/
lemma one_mem_complexCycles_emptyDiagram (n : ℕ) :
    (fun _ _ => 1 : CubeChain emptyDiagram) ∈ complexCycles n emptyDiagram 0 0 := by
  refine ⟨⟨fun s => ⟨fun hi => absurd ?_ hi, fun S m hm => ?_⟩,
    factorizationDifferential_emptyDiagram n _⟩, ?_⟩
  · exact Finset.sum_eq_zero fun c _ => Fin.elim0 c
  · have : IsEmpty (Fin (numRows emptyDiagram)) := Fin.isEmpty
    obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S
    change ((1 : MarkRing emptyDiagram).coeff m) ≠ 0 at hm
    rw [coeff_one] at hm
    split at hm
    · next h1 =>
      subst h1
      refine ⟨by unfold resolutionParity; decide +kernel, ?_⟩
      rw [show resolutionShift n emptyDiagram s = 0 from
        Finset.sum_eq_zero fun c _ => Fin.elim0 c]
      obtain rfl : s = ∅ := Finset.eq_empty_of_forall_notMem fun c => Fin.elim0 c
      simp [basisDegree]
    · exact absurd rfl hm
  · refine Submodule.mem_comap.2 ?_
    rw [linkCubeDifferential_of_isEmpty n (D := emptyDiagram) Fin.isEmpty]
    exact zero_mem _

/-- The class of the constant chain of the empty diagram is not zero. -/
lemma mk_one_emptyDiagram_ne_zero (n : ℕ) :
    (Submodule.Quotient.mk (⟨_, one_mem_complexCycles_emptyDiagram n⟩ :
      complexCycles n emptyDiagram 0 0) : khovanovRozanskyHomology n emptyDiagram 0 0) ≠ 0 := by
  intro h
  have h' : (fun _ _ => 1 : CubeChain emptyDiagram) ∈ complexBoundaries n emptyDiagram 0 0 :=
    ((Submodule.Quotient.mk_eq_zero _).1 h :)
  rw [complexBoundaries_emptyDiagram, Submodule.mem_bot] at h'
  have e := congrArg (fun x : CubeChain emptyDiagram => constantCoeff (x ∅ ∅)) h'
  simp at e

end LinkHomology.KhovanovRozansky

end Canon
