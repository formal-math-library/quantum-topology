import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InvarianceReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SplicedMarking

/-!
# Shifted complexes of spliced codes

If gluing keeps shifted complexes in each argument, then so do joining two ends and putting two
codes side by side, hence splicing.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

/-- Gluing keeps shifted complexes in the first argument. -/
def KeepsShiftLeft (n : ℕ) : Prop :=
  ∀ {b₁ b₂ b : ℕ} {ι : Type} [Fintype ι] {D₁ D₁' : VirtualTangleDiagram b₁}
    {D₂ : VirtualTangleDiagram b₂} {D D' : VirtualTangleDiagram b} {μ₁ : Marking D₁}
    {μ₁' : Marking D₁'} {μ₂ : Marking D₂} {μ : Marking D} {μ' : Marking D'}
    (G : GluedMarking ι μ₁ μ₂ μ) (G' : GluedMarking ι μ₁' μ₂ μ'),
    G.left = G'.left → G.right = G'.right → D'.isInward = D.isInward →
      IsShiftedComplex n D₁ D₁' → IsShiftedComplex n D D'

/-- Gluing keeps shifted complexes in the second argument. -/
def KeepsShiftRight (n : ℕ) : Prop :=
  ∀ {b₁ b₂ b : ℕ} {ι : Type} [Fintype ι] {D₁ : VirtualTangleDiagram b₁}
    {D₂ D₂' : VirtualTangleDiagram b₂} {D D' : VirtualTangleDiagram b} {μ₁ : Marking D₁}
    {μ₂ : Marking D₂} {μ₂' : Marking D₂'} {μ : Marking D} {μ' : Marking D'}
    (G : GluedMarking ι μ₁ μ₂ μ) (G' : GluedMarking ι μ₁ μ₂' μ'),
    G.left = G'.left → G.right = G'.right → D'.isInward = D.isInward →
      IsShiftedComplex n D₂ D₂' → IsShiftedComplex n D D'

/-- With one mark everywhere no free circle is markless. -/
lemma isEmpty_marklessCircle_oneOnEach {b : ℕ} (D : VirtualTangleDiagram b) :
    IsEmpty (Marking.oneOnEach D).MarklessCircle :=
  ⟨fun f => Nat.one_ne_zero f.2⟩

variable {n : ℕ}

/-- Diagrams with shifted complexes have the same directions at the boundary. -/
lemma IsShiftedComplex.isInward_eq {b : ℕ} {D D' : VirtualTangleDiagram b}
    (h : IsShiftedComplex n D D') : D'.isInward = D.isInward :=
  (h _ rfl).1

/-- Joining two ends keeps shifted complexes when gluing does in the first argument. -/
theorem IsShiftedComplex.joinEnds (hl : KeepsShiftLeft n) {b : ℕ}
    {E E' : VirtualTangleDiagram (b + 2)}
    (hE : E.isInward (Fin.natAdd b 0) ≠ E.isInward (Fin.natAdd b 1))
    (hE' : E'.isInward (Fin.natAdd b 0) ≠ E'.isInward (Fin.natAdd b 1))
    (h : IsShiftedComplex n E E') :
    IsShiftedComplex n (VirtualTangleDiagram.joinEnds E hE)
      (VirtualTangleDiagram.joinEnds E' hE') := by
  obtain ⟨μ, G, hG₁, hG₂⟩ := exists_gluedMarking_joinEnds E hE (Marking.oneOnEach E)
    (isEmpty_marklessCircle_oneOnEach E)
  have key : ∀ v, (!E'.isInward (Fin.natAdd b 0)) = v →
      ∃ (μ' : Marking (VirtualTangleDiagram.joinEnds E' hE'))
        (G' : GluedMarking (Fin 2) (Marking.oneOnEach E') (Marking.ofStrand v) μ'),
        G'.left = Fin.append (fun i => MvPolynomial.C (MvPolynomial.X i))
            (fun j => MvPolynomial.X j) ∧
          G'.right = fun j => MvPolynomial.X j := by
    rintro _ rfl
    exact exists_gluedMarking_joinEnds E' hE' _ (isEmpty_marklessCircle_oneOnEach E')
  obtain ⟨μ', G', hG'₁, hG'₂⟩ := key _ (congrArg not (congrFun h.isInward_eq (Fin.natAdd b 0)))
  exact hl G G' (hG₁.trans hG'₁.symm) (hG₂.trans hG'₂.symm)
    (funext fun i => congrFun h.isInward_eq (Fin.castAdd 2 i)) h

/-- Juxtaposition keeps shifted complexes when gluing does in the second argument. -/
theorem IsShiftedComplex.juxtapose (hr : KeepsShiftRight n) {b₁ b₂ b : ℕ}
    (O : VirtualTangleDiagram b₁) {L L' : VirtualTangleDiagram b₂} (e : Fin (b₁ + b₂) ≃ Fin b)
    (h : IsShiftedComplex n L L') :
    IsShiftedComplex n (renumberEnds e (VirtualTangleDiagram.juxtapose O L))
      (renumberEnds e (VirtualTangleDiagram.juxtapose O L')) := by
  obtain ⟨μ, G, hG₁, hG₂⟩ := exists_gluedMarking_juxtapose O L e _ (Marking.oneOnEach L)
    (isEmpty_marklessCircle_oneOnEach O) (isEmpty_marklessCircle_oneOnEach L)
  obtain ⟨μ', G', hG'₁, hG'₂⟩ := exists_gluedMarking_juxtapose O L' e _ (Marking.oneOnEach L')
    (isEmpty_marklessCircle_oneOnEach O) (isEmpty_marklessCircle_oneOnEach L')
  exact hr G G' (hG₁.trans hG'₁.symm) (hG₂.trans hG'₂.symm)
    (congrArg (fun w => Fin.append O.isInward w ∘ e.symm) h.isInward_eq) h

/-- Joining pairs of ends keeps shifted complexes when gluing does in the first argument. -/
theorem IsShiftedComplex.joinPairs (hl : KeepsShiftLeft n) {b : ℕ} :
    ∀ (m : ℕ) {E E' : VirtualTangleDiagram (b + 2 * m)} (hE : ∀ j : Fin m,
      E.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
        E.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩))
      (hE' : ∀ j : Fin m, E'.isInward (Fin.natAdd b ⟨2 * j, by omega⟩) ≠
        E'.isInward (Fin.natAdd b ⟨2 * j + 1, by omega⟩)),
      IsShiftedComplex n E E' → IsShiftedComplex n (VirtualTangleDiagram.joinPairs m E hE)
        (VirtualTangleDiagram.joinPairs m E' hE')
  | 0, _, _, _, _, h => h
  | m + 1, _, _, _, _, h => joinPairs hl m _ _ (IsShiftedComplex.joinEnds hl _ _ h)

/-- Splicing keeps shifted complexes. -/
theorem IsShiftedComplex.splice (hl : KeepsShiftLeft n) (hr : KeepsShiftRight n) {b m : ℕ}
    (O : VirtualTangleDiagram (b + m)) {L L' : VirtualTangleDiagram m}
    (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)
    (h' : ∀ j, O.isInward (Fin.natAdd b j) ≠ L'.isInward j) (hL : IsShiftedComplex n L L') :
    IsShiftedComplex n (VirtualTangleDiagram.splice O L h)
      (VirtualTangleDiagram.splice O L' h') :=
  IsShiftedComplex.joinPairs hl m _ _ (IsShiftedComplex.juxtapose hr O _ hL)

end Canon.LinkHomology.KhovanovRozansky
