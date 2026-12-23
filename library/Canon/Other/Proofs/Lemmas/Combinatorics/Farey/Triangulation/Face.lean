import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation

/-!
# Edges and faces of a model triangulation

The edge and the face of a dart, when two darts share one, and the sides of a face read from any
of its darts.
-/

namespace Canon.Farey.Triangulation

open FareyCusp

variable {I : Type*} {G : I → Subgroup ModularWord} (P : Triangulation G)

/-- The edge of a dart. -/
def edgeAt (x : P.Dart) : P.Edge := P.edgeOf (P.mkDart x)

/-- The face to the left of a dart. -/
def faceAt (x : P.Dart) : P.Face := P.faceOf (P.mkDart x)

variable {P}

/-- A dart and its reverse are one edge. -/
@[simp] lemma edgeAt_rev (x : P.Dart) : P.edgeAt x.rev = P.edgeAt x :=
  ((P.edgeOf_eq_iff (x := P.mkDart x) (y := P.mkDart x.rev)).2 (Or.inr rfl)).symm

/-- Darts in a row round a triangle are in one face. -/
@[simp] lemma faceAt_next (x : P.Dart) : P.faceAt x.next = P.faceAt x :=
  (Quotient.sound (s := P.faceSetoid) (a := P.mkDart x) (b := P.mkDart x.next) ⟨1, rfl⟩).symm

/-- Two darts are one edge when the group carries one to the other or to its reverse. -/
lemma edgeAt_eq_iff {x y : P.Dart} :
    P.edgeAt x = P.edgeAt y ↔ x.idx = y.idx ∧ ∃ g ∈ G x.idx,
      (g • x.src = y.src ∧ g • x.dst = y.dst) ∨ (g • x.src = y.dst ∧ g • x.dst = y.src) := by
  refine (P.edgeOf_eq_iff).trans ⟨?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨hi, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 h.symm
      exact ⟨hi, g, hg, Or.inl ⟨e₁, e₂⟩⟩
    · obtain ⟨hi, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 h.symm
      exact ⟨hi, g, hg, Or.inr ⟨e₂, e₁⟩⟩
  · rintro ⟨hi, g, hg, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩
    · exact Or.inl (mkDart_eq_iff.2 ⟨hi, g, hg, e₁, e₂⟩).symm
    · exact Or.inr ((mkDart_eq_iff (x := x.rev) (y := y)).2 ⟨hi, g, hg, e₂, e₁⟩).symm

/-- Two darts are in one face when one step or two, or none, lead from one orbit to the other. -/
lemma faceAt_eq_iff {x y : P.Dart} :
    P.faceAt x = P.faceAt y ↔ P.mkDart y = P.mkDart x ∨ P.mkDart y = P.mkDart x.next ∨
      P.mkDart y = P.mkDart x.next.next := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Quotient.exact (s := P.faceSetoid) h
    fin_cases n
    exacts [Or.inl hn.symm, Or.inr (Or.inl hn.symm), Or.inr (Or.inr hn.symm)]
  · rintro (h | h | h) <;> refine Quotient.sound (s := P.faceSetoid) ?_
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]

/-- Where two different faces meet, the next dart is another edge. -/
lemma edgeAt_next_ne {x : P.Dart} (hx : P.faceAt x ≠ P.faceAt x.rev) :
    P.edgeAt x.next ≠ P.edgeAt x := by
  intro h
  rcases P.edgeOf_eq_iff.1 h.symm with e | e
  · exact next_ne (P.mkDart x) e
  · exact hx ((faceAt_next x).symm.trans (congrArg P.faceOf e))

/-- Where two different faces meet, the dart before is another edge. -/
lemma edgeAt_next_next_ne {x : P.Dart} (hx : P.faceAt x ≠ P.faceAt x.rev) :
    P.edgeAt x.next.next ≠ P.edgeAt x := by
  intro h
  rcases P.edgeOf_eq_iff.1 h.symm with e | e
  · refine next_ne (P.mkDart x) ?_
    have := congrArg next (show next (next (P.mkDart x)) = P.mkDart x from e)
    rwa [next_next_next, eq_comm] at this
  · exact hx (((faceAt_next x.next).trans (faceAt_next x)).symm.trans (congrArg P.faceOf e))

/-- The sides of a face, read from any of its darts. -/
lemma isRotation_side (x : P.Dart) : IsRotation (P.gluing.side (P.faceAt x))
    ![P.edgeAt x, P.edgeAt x.next, P.edgeAt x.next.next] := by
  obtain ⟨⟨f, m⟩, hm⟩ := P.corner.surjective (P.mkDart x)
  have hc : ∀ k : Fin 3, P.corner (f, k) = next^[k] (Quotient.out f : P.DartOrbit) := fun _ => rfl
  have hf : P.faceAt x = f := by
    rw [faceAt, ← hm, hc]
    exact (Quotient.sound (s := P.faceSetoid) ⟨m, rfl⟩).symm.trans (Quotient.out_eq f)
  rw [hf]
  refine ⟨-m, fun n => ?_⟩
  rw [gluing_side, hc]
  simp only [edgeAt, ← next_mk, ← hm, hc]
  generalize (Quotient.out f : P.DartOrbit) = o
  fin_cases n <;> fin_cases m <;> simp [Fin.add_def, Fin.neg_def]

/-- Every face has a dart. -/
lemma exists_faceAt_eq (f : P.Face) : ∃ x : P.Dart, P.faceAt x = f := by
  induction f using Quotient.ind with
  | _ o =>
    induction o using Quotient.ind with
    | _ x => exact ⟨x, rfl⟩

/-- Every edge has a dart. -/
lemma exists_edgeAt_eq (e : P.Edge) : ∃ x : P.Dart, P.edgeAt x = e := by
  induction e using Quotient.ind with
  | _ o =>
    induction o using Quotient.ind with
    | _ x => exact ⟨x, rfl⟩

end Canon.Farey.Triangulation
