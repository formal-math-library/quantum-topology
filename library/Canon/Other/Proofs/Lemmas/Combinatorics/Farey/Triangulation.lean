import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Separation
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Word
import Canon.Other.Proofs.Skein.ChekhovFock.Gluing

/-!
# Triangulations of the Farey model

A triangulation of the model is, for each component, a set of chords between cusps that do not
cross, of which only finitely many cross a given chord, each with a triangle on either side, and
which is invariant under the group of the component with finitely many orbits. Its orbits form a
triangle gluing: edges are orbits of chords and faces orbits of triangles.

## Main definitions

* `Canon.Farey.Triangulation`, `Canon.Farey.Triangulation.gluing`
-/

namespace Canon.Farey

open FareyCusp

/-- A triangulation of the Farey model: invariant chords forming locally finitely many triangles,
with finitely many orbits, at least one chord in each component, no group element rotating a
triangle, and a chord with exchanged ends being a Farey edge. -/
structure Triangulation {I : Type*} (G : I → Subgroup ModularWord) where
  /-- The chords of each component. -/
  chord : I → FareyCusp → FareyCusp → Prop
  symm : ∀ i a b, chord i a b → chord i b a
  ne : ∀ i a b, chord i a b → a ≠ b
  noncrossing : ∀ i a b c d, chord i a b → chord i c d → ¬Crosses a b c d
  finite_crossing : ∀ i a b,
    {p : FareyCusp × FareyCusp | chord i p.1 p.2 ∧ Crosses a b p.1 p.2}.Finite
  exists_apex : ∀ i a b, chord i a b → ∃ c, sbtw a b c ∧ chord i b c ∧ chord i c a
  invariant : ∀ i, ∀ g ∈ G i, ∀ a b, chord i a b → chord i (g • a) (g • b)
  finite_orbits : ∃ s : Set (I × FareyCusp × FareyCusp), s.Finite ∧ ∀ i a b, chord i a b →
    ∃ g ∈ G i, (i, g • a, g • b) ∈ s
  free : ∀ i, ∀ g ∈ G i, ∀ a b c, sbtw a b c → chord i a b → chord i b c → chord i c a →
    g • a = b → g • b = c → False
  halfTurn : ∀ i, ∀ g ∈ G i, ∀ a b, chord i a b → g • a = b → g • b = a → IsEdge a b
  nonempty : ∀ i, ∃ a b, chord i a b

namespace Triangulation

variable {I : Type*} {G : I → Subgroup ModularWord}

/-- Triangulations with the same chords are equal. -/
@[ext]
theorem ext {P Q : Triangulation G} (h : ∀ i a b, P.chord i a b ↔ Q.chord i a b) : P = Q := by
  have : P.chord = Q.chord := by funext i a b; exact propext (h i a b)
  cases P; cases Q; cases this; rfl

variable (P : Triangulation G) {i : I} {a b c c' : FareyCusp}

/-- A triangle of the triangulation, met in the positive order. -/
def IsTriangle (i : I) (a b c : FareyCusp) : Prop :=
  sbtw a b c ∧ P.chord i a b ∧ P.chord i b c ∧ P.chord i c a

variable {P}

/-- Rotating a triangle gives a triangle. -/
lemma IsTriangle.rotate (h : P.IsTriangle i a b c) : P.IsTriangle i b c a :=
  ⟨sbtw_cyclic_left h.1, h.2.2.1, h.2.2.2, h.2.1⟩

/-- The triangle on a given side of a chord is unique. -/
lemma IsTriangle.apex_unique (h : P.IsTriangle i a b c) (h' : P.IsTriangle i a b c') : c = c' := by
  have key : ∀ {c c'}, P.IsTriangle i a b c → P.IsTriangle i a b c' → ¬sbtw a c c' :=
    fun {c c'} h h' hs => P.noncrossing i a c b c' (P.symm _ _ _ h.2.2.2) h'.2.2.1
      (crosses_diagonals h.1 hs)
  by_contra hne
  rcases sbtw_or_sbtw (ne_of_sbtw h'.1).2.2.symm (ne_of_sbtw h.1).2.2 hne with hs | hs
  · exact key h h' hs
  · exact key h' h (sbtw_cyclic_left (sbtw_cyclic_left hs))

/-- The group carries triangles to triangles. -/
lemma IsTriangle.smul (h : P.IsTriangle i a b c) {g : ModularWord} (hg : g ∈ G i) :
    P.IsTriangle i (g • a) (g • b) (g • c) :=
  ⟨(ModularWord.sbtw_smul g).2 h.1, P.invariant i g hg _ _ h.2.1, P.invariant i g hg _ _ h.2.2.1,
    P.invariant i g hg _ _ h.2.2.2⟩

variable (P)

/-- An oriented chord of a component. -/
structure Dart where
  /-- The component. -/
  idx : I
  /-- The first end. -/
  src : FareyCusp
  /-- The second end. -/
  dst : FareyCusp
  chord : P.chord idx src dst

variable {P}

/-- Darts in one orbit: an element of the group of their component carries one to the other. -/
def Dart.Rel (x y : P.Dart) : Prop :=
  x.idx = y.idx ∧ ∃ g ∈ G x.idx, g • x.src = y.src ∧ g • x.dst = y.dst

variable (P)

/-- The orbit relation on darts. -/
instance dartSetoid : Setoid P.Dart where
  r := Dart.Rel
  iseqv :=
    { refl := fun x => ⟨rfl, 1, one_mem _, one_smul _ _, one_smul _ _⟩
      symm := fun {x y} ⟨h, g, hg, e₁, e₂⟩ =>
        ⟨h.symm, g⁻¹, inv_mem (h ▸ hg), inv_smul_eq_iff.2 e₁.symm, inv_smul_eq_iff.2 e₂.symm⟩
      trans := fun {x y z} ⟨h, g, hg, e₁, e₂⟩ ⟨h', g', hg', e₁', e₂'⟩ =>
        ⟨h.trans h', g' * g, mul_mem (h.symm ▸ hg') hg, by rw [mul_smul, e₁, e₁'],
          by rw [mul_smul, e₂, e₂']⟩ }

/-- Orbits of darts. -/
def DartOrbit : Type _ := Quotient (dartSetoid P)

/-- The orbit of a dart. -/
def mkDart (x : P.Dart) : P.DartOrbit := Quotient.mk _ x

variable {P}

/-- Two darts have the same orbit exactly when the group carries one to the other. -/
lemma mkDart_eq_iff {x y : P.Dart} : P.mkDart x = P.mkDart y ↔ Dart.Rel x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := dartSetoid P) h⟩

/-- The dart with its ends exchanged. -/
def Dart.rev (x : P.Dart) : P.Dart := ⟨x.idx, x.dst, x.src, P.symm _ _ _ x.chord⟩

/-- The third vertex of the triangle to the left of a dart. -/
noncomputable def Dart.apex (x : P.Dart) : FareyCusp := (P.exists_apex _ _ _ x.chord).choose

/-- A dart spans a triangle with its third vertex. -/
lemma Dart.isTriangle (x : P.Dart) : P.IsTriangle x.idx x.src x.dst x.apex :=
  ⟨(P.exists_apex _ _ _ x.chord).choose_spec.1, x.chord,
    (P.exists_apex _ _ _ x.chord).choose_spec.2.1, (P.exists_apex _ _ _ x.chord).choose_spec.2.2⟩

/-- The next dart round the triangle to the left of a dart. -/
noncomputable def Dart.next (x : P.Dart) : P.Dart :=
  ⟨x.idx, x.dst, x.apex, x.isTriangle.2.2.1⟩

/-- The next dart after the next one ends at the start of the first. -/
lemma Dart.apex_next (x : P.Dart) : x.next.apex = x.src :=
  (x.next.isTriangle).apex_unique x.isTriangle.rotate

/-- Three steps round a triangle return to the dart. -/
lemma Dart.next_next_next (x : P.Dart) : x.next.next.next = x := by
  have h : x.next.next.apex = x.dst := x.next.apex_next
  obtain ⟨i, a, b, hx⟩ := x
  simp only [Dart.next] at h ⊢
  congr 1
  exact Dart.apex_next (⟨i, a, b, hx⟩ : P.Dart)

/-- The second dart after a dart runs from its apex back to its start. -/
lemma Dart.next_next_eq (x : P.Dart) :
    x.next.next = ⟨x.idx, x.apex, x.src, x.isTriangle.2.2.2⟩ := by
  obtain ⟨i, a, b, hx⟩ := x
  simp only [Dart.next, Dart.mk.injEq, true_and]
  exact Dart.apex_next (⟨i, a, b, hx⟩ : P.Dart)

/-- The apex follows the group. -/
lemma Dart.Rel.smul_apex {x y : P.Dart} {g : ModularWord} (hi : x.idx = y.idx) (hg : g ∈ G x.idx)
    (h₁ : g • x.src = y.src) (h₂ : g • x.dst = y.dst) : g • x.apex = y.apex := by
  have := x.isTriangle.smul hg
  rw [h₁, h₂, hi] at this
  exact this.apex_unique y.isTriangle

/-- The next dart of an orbit. -/
noncomputable def next : P.DartOrbit → P.DartOrbit :=
  Quotient.lift (fun x => P.mkDart x.next) fun _ _ ⟨h, g, hg, e₁, e₂⟩ =>
    mkDart_eq_iff.2 ⟨h, g, hg, e₂, Dart.Rel.smul_apex h hg e₁ e₂⟩

/-- The reversed dart of an orbit. -/
def rev : P.DartOrbit → P.DartOrbit :=
  Quotient.lift (fun x => P.mkDart x.rev) fun _ _ ⟨h, g, hg, e₁, e₂⟩ =>
    mkDart_eq_iff.2 ⟨h, g, hg, e₂, e₁⟩

/-- The next dart of the orbit of a dart. -/
@[simp] lemma next_mk (x : P.Dart) : next (P.mkDart x) = P.mkDart x.next := rfl

/-- The reversed dart of the orbit of a dart. -/
@[simp] lemma rev_mk (x : P.Dart) : rev (P.mkDart x) = P.mkDart x.rev := rfl

/-- Reversing twice is the identity. -/
@[simp] lemma rev_rev (o : P.DartOrbit) : rev (rev o) = o := by
  induction o using Quotient.ind with
  | _ x => rfl

/-- Three steps round a face are the identity. -/
@[simp] lemma next_next_next (o : P.DartOrbit) : next (next (next o)) = o := by
  induction o using Quotient.ind with
  | _ x => exact congrArg (P.mkDart ·) x.next_next_next

/-- No dart orbit is its own successor, as no group element rotates a triangle. -/
lemma next_ne (o : P.DartOrbit) : next o ≠ o := by
  induction o using Quotient.ind with
  | _ x =>
    intro h
    obtain ⟨-, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 (show P.mkDart x = P.mkDart x.next from h.symm)
    exact P.free x.idx g hg _ _ _ x.isTriangle.1 x.chord x.isTriangle.2.2.1 x.isTriangle.2.2.2
      e₁ e₂

/-- There are finitely many orbits of darts. -/
instance finite_dartOrbit : Finite P.DartOrbit := by
  classical
  obtain ⟨s, hs, hcov⟩ := P.finite_orbits
  have := hs.to_subtype
  let f : {p : s // P.chord p.1.1 p.1.2.1 p.1.2.2} → P.DartOrbit := fun p =>
    P.mkDart ⟨_, _, _, p.2⟩
  refine Finite.of_surjective f fun o => ?_
  induction o using Quotient.ind with
  | _ x =>
    obtain ⟨g, hg, hm⟩ := hcov _ _ _ x.chord
    refine ⟨⟨⟨_, hm⟩, P.invariant _ g hg _ _ x.chord⟩, ?_⟩
    exact ((mkDart_eq_iff (x := x) (y := ⟨_, _, _, P.invariant _ g hg _ _ x.chord⟩)).2
      ⟨rfl, g, hg, rfl, rfl⟩).symm

/-- A dart and its reverse lie on one edge. -/
instance edgeSetoid : Setoid P.DartOrbit where
  r x y := y = x ∨ y = rev x
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := fun {x y} h => by rcases h with rfl | rfl <;> simp
      trans := fun {x y z} h h' => by
        rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp }

/-- Darts of one face are reached from one another by steps round it. -/
def faceSetoid (P : Triangulation G) : Setoid P.DartOrbit where
  r x y := ∃ n : Fin 3, next^[n] x = y
  iseqv :=
    { refl := fun x => ⟨0, rfl⟩
      symm := fun {x y} ⟨n, hn⟩ => ⟨-n, by subst hn; fin_cases n <;> simp [Fin.neg_def]⟩
      trans := fun {x y z} ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by
        subst hn hm; fin_cases n <;> fin_cases m <;> simp [Fin.add_def]⟩ }

variable (P)

/-- The edges: orbits of chords. -/
def Edge : Type _ := Quotient (edgeSetoid (P := P))

/-- The faces: orbits of triangles. -/
def Face : Type _ := Quotient P.faceSetoid

/-- The edge of a dart orbit. -/
def edgeOf (o : P.DartOrbit) : P.Edge := Quotient.mk _ o

/-- The face to the left of a dart orbit. -/
def faceOf (o : P.DartOrbit) : P.Face := Quotient.mk _ o

instance : Finite P.Edge := inferInstanceAs (Finite (Quotient _))

instance : Finite P.Face := inferInstanceAs (Finite (Quotient _))

noncomputable instance : Fintype P.Edge := Fintype.ofFinite _

noncomputable instance : Fintype P.Face := Fintype.ofFinite _

noncomputable instance : DecidableEq P.Edge := Classical.decEq _

/-- Two dart orbits lie on one edge exactly when they are equal or opposite. -/
lemma edgeOf_eq_iff {x y : P.DartOrbit} : P.edgeOf x = P.edgeOf y ↔ y = x ∨ y = rev x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := edgeSetoid) h⟩

/-- The corners of the faces are the dart orbits, from a chosen first one in each face. -/
noncomputable def corner : P.Face × Fin 3 ≃ P.DartOrbit :=
  Equiv.ofBijective (fun p => next^[p.2] (Quotient.out p.1 : P.DartOrbit)) (by
    constructor
    · rintro ⟨f, n⟩ ⟨f', m⟩ h
      simp only at h
      have hf : f = f' := by
        have a : ∀ (f : P.Face) (n : Fin 3),
            P.faceOf (next^[n] (Quotient.out f : P.DartOrbit)) = f :=
          fun f n => (Quotient.sound (s := P.faceSetoid) ⟨n, rfl⟩).symm.trans (Quotient.out_eq f)
        rw [← a f n, h, a]
      subst hf
      generalize (Quotient.out f : P.DartOrbit) = o at h
      have h₁ := next_ne o
      have h₂ : next (next o) ≠ o := fun e => h₁ (by simpa using (congrArg next e).symm)
      have h₃ : next (next o) ≠ next o := next_ne _
      fin_cases n <;> fin_cases m <;> simp at h ⊢ <;>
        first | exact h₁ h | exact h₁ h.symm | exact h₂ h | exact h₂ h.symm | exact h₃ h |
          exact h₃ h.symm
    · intro o
      obtain ⟨n, hn⟩ := Quotient.exact (s := P.faceSetoid) (Quotient.out_eq (P.faceOf o))
      exact ⟨(P.faceOf o, n), hn⟩)

/-- The gluing of a model triangulation: the sides of a face go round it anticlockwise. -/
noncomputable def gluing : TriangleGluing P.Edge P.Face where
  side f n := P.edgeOf (P.corner (f, n))
  ncard_incidences e := by
    obtain ⟨o, rfl⟩ : ∃ o, P.edgeOf o = e := Quotient.exists_rep e
    have h : {p : P.Face × Fin 3 | P.edgeOf (P.corner (p.1, p.2)) = P.edgeOf o} =
        P.corner.symm '' {o, rev o} := by
      ext p
      rw [Equiv.image_symm_eq_preimage, Set.mem_preimage, Set.mem_ofPred_eq, P.edgeOf_eq_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.eta]
      constructor <;> rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, rev_rev])
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, rev_rev])
    rw [h, Set.ncard_image_of_injective _ P.corner.symm.injective]
    rcases eq_or_ne o (rev o) with e | e
    · exact Or.inl (by rw [← e]; simp)
    · exact Or.inr (Set.ncard_pair e)

/-- The side of a face at a corner is the edge of its dart orbit. -/
lemma gluing_side (f : P.Face) (n : Fin 3) : P.gluing.side f n = P.edgeOf (P.corner (f, n)) := rfl

end Triangulation

end Canon.Farey
