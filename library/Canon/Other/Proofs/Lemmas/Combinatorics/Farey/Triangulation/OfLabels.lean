import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Crossings
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Face
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.ModelTransport

/-!
# Triangulations of the Farey model from labelled triangles

A labelling realises a gluing in the Farey model: in each component triangles are labelled by
faces, one orbit for each face, and crossing a side of a triangle reaches the opposite dart. The
sides of these triangles form a triangulation of the model whose gluing agrees with the given one.

## Main definitions

* `Canon.TriangleGluing.FareyLabelling`
* `Canon.TriangleGluing.FareyLabelling.triangulation`
* `Canon.TriangleGluing.FareyLabelling.edgeEquiv`

## Main results

* `Canon.TriangleGluing.FareyLabelling.agrees`
* `Canon.TriangleGluing.FareyLabelling.edgeEquiv_side`
* `Canon.Farey.Triangulation.sigma_edgeAt_eq`
-/

noncomputable section

namespace Canon

open FareyCusp

namespace Farey.Triangulation

variable {I : Type*} {G : I → Subgroup ModularWord}

/-- In equal triangulations darts with equal ends are one edge. -/
lemma sigma_edgeAt_eq {P Q : Triangulation G} (h : P = Q) {x : P.Dart} {y : Q.Dart}
    (hi : x.idx = y.idx) (h₁ : x.src = y.src) (h₂ : x.dst = y.dst) :
    (⟨P, P.edgeAt x⟩ : Σ P : Triangulation G, P.Edge) = ⟨Q, Q.edgeAt y⟩ := by
  subst h
  rw [show x = y by cases x; cases y; simp_all]

end Farey.Triangulation

namespace TriangleGluing

variable {E F I : Type*}

/-- A gluing realised in the Farey model: triangles labelled by the faces, one orbit for each face,
with non-crossing sides, the opposite dart across each side, and Farey edges as unpaired sides. -/
structure FareyLabelling (gl : TriangleGluing E F) (G : I → Subgroup ModularWord) where
  /-- The triangles of a component labelled by a face, given by their corners: the side `n` runs
  from the corner `n` to the next one. -/
  tri : I → F → (Fin 3 → FareyCusp) → Prop
  positive : ∀ {i f c}, tri i f c → sbtw (c 0) (c 1) (c 2)
  smul : ∀ {i f c}, ∀ g ∈ G i, tri i f c → tri i f (g • c)
  orbit : ∀ {i j f c c'}, tri i f c → tri j f c' → i = j ∧ ∃ g ∈ G i, g • c = c'
  exists_tri : ∀ f, ∃ i c, tri i f c
  nonempty : ∀ i, ∃ f c, tri i f c
  rot_unique : ∀ {i f f' c c'} (k : Fin 3), tri i f c → tri i f' c' →
    (∀ n, c' n = c (n + k)) → f' = f ∧ k = 0
  opp : ∀ {i f c} (n : Fin 3), tri i f c → ∃ c', tri i (gl.oppDart (f, n)).1 c' ∧
    c' (gl.oppDart (f, n)).2 = c (n + 1) ∧ c' ((gl.oppDart (f, n)).2 + 1) = c n
  noncrossing : ∀ {i f f' c c'} (n m : Fin 3), tri i f c → tri i f' c' →
    ¬Crosses (c n) (c (n + 1)) (c' m) (c' (m + 1))
  boundary : ∀ {i f c n}, tri i f c → gl.oppDart (f, n) = (f, n) → IsEdge (c n) (c (n + 1))

namespace FareyLabelling

variable {gl : TriangleGluing E F} {G : I → Subgroup ModularWord} (L : gl.FareyLabelling G)
variable {i j : I} {f f' : F} {c c' : Fin 3 → FareyCusp} {a b x : FareyCusp} {n m : Fin 3}

private lemma fin_add (n : Fin 3) : n + 1 + 1 = n + 2 ∧ n + 2 + 1 = n ∧
    (∀ l, l = n ∨ l = n + 1 ∨ l = n + 2) := by
  revert n; decide

/-- The chords of a component: the sides of its triangles. -/
def Chord (i : I) (a b : FareyCusp) : Prop := ∃ f c n, L.tri i f c ∧ c n = a ∧ c (n + 1) = b

variable {L}

/-- A side of a triangle is a chord. -/
lemma chord_side (h : L.tri i f c) (n : Fin 3) : L.Chord i (c n) (c (n + 1)) :=
  ⟨f, c, n, h, rfl, rfl⟩

/-- A triangle is positive from each corner. -/
lemma positive_rotate (h : L.tri i f c) (n : Fin 3) : sbtw (c n) (c (n + 1)) (c (n + 2)) := by
  have h₀ := L.positive h
  fin_cases n
  exacts [h₀, sbtw_cyclic_left h₀, sbtw_cyclic_left (sbtw_cyclic_left h₀)]

/-- Chords run both ways. -/
lemma Chord.symm (h : L.Chord i a b) : L.Chord i b a := by
  obtain ⟨f, c, n, h, rfl, rfl⟩ := h
  obtain ⟨c', h', e₁, e₂⟩ := L.opp n h
  exact ⟨_, c', _, h', e₁, e₂⟩

/-- Chords do not cross. -/
lemma Chord.not_crosses {p q : FareyCusp} (h : L.Chord i a b) (h' : L.Chord i p q) :
    ¬Crosses a b p q := by
  obtain ⟨f, c, n, h, rfl, rfl⟩ := h
  obtain ⟨f', c', m, h', rfl, rfl⟩ := h'
  exact L.noncrossing n m h h'

/-- The corner after a side is the only point to its left joined to both ends by chords. -/
lemma apex_eq (h : L.tri i f c) (n : Fin 3) (hs : sbtw (c n) (c (n + 1)) x)
    (h₁ : L.Chord i (c (n + 1)) x) (h₂ : L.Chord i x (c n)) : x = c (n + 2) := by
  refine eq_of_noncrossing (r := L.Chord i) (fun _ _ _ _ p q => p.not_crosses q) hs h₁ h₂.symm
    (positive_rotate h n) ?_ ?_
  · have := chord_side h (n + 1)
    rwa [(fin_add n).1] at this
  · have := chord_side h (n + 2)
    rw [(fin_add n).2.1] at this
    exact this.symm

/-- An oriented side determines the triangle and the dart. -/
lemma eq_of_side_eq (h : L.tri i f c) (h' : L.tri i f' c') (e₁ : c' m = c n)
    (e₂ : c' (m + 1) = c (n + 1)) : f' = f ∧ m = n ∧ c' = c := by
  have e₃ : c' (m + 2) = c (n + 2) := by
    refine apex_eq h n ?_ ?_ ?_
    · rw [← e₁, ← e₂]; exact positive_rotate h' m
    · have := chord_side h' (m + 1)
      rwa [(fin_add m).1, e₂] at this
    · have := chord_side h' (m + 2)
      rwa [(fin_add m).2.1, e₁] at this
  have key : ∀ l, c' l = c (l + (n - m)) := fun l => by
    rcases (fin_add m).2.2 l with rfl | rfl | rfl
    · rw [e₁, add_sub_cancel]
    · rw [e₂]; congr 1; abel
    · rw [e₃]; congr 1; abel
  obtain ⟨hf, hk⟩ := L.rot_unique (n - m) h h' key
  exact ⟨hf, (sub_eq_zero.1 hk).symm, funext fun l => by rw [key, hk, add_zero]⟩

variable (L) in
/-- A chord labelled by an edge: a side of a triangle at an incidence of the edge. -/
def Labels (i : I) (e : E) (a b : FareyCusp) : Prop :=
  ∃ f c n, L.tri i f c ∧ gl.side f n = e ∧ c n = a ∧ c (n + 1) = b

/-- A side of a triangle carries the label of its dart. -/
lemma labels_side (h : L.tri i f c) (n : Fin 3) :
    L.Labels i (gl.side f n) (c n) (c (n + 1)) :=
  ⟨f, c, n, h, rfl, rfl, rfl⟩

/-- A labelled chord is a chord. -/
lemma Labels.toChord {e : E} (h : L.Labels i e a b) : L.Chord i a b := by
  obtain ⟨f, c, n, h, -, h₁, h₂⟩ := h
  exact ⟨f, c, n, h, h₁, h₂⟩

/-- Every chord has a label. -/
lemma Chord.exists_labels (h : L.Chord i a b) : ∃ e, L.Labels i e a b := by
  obtain ⟨f, c, n, h, h₁, h₂⟩ := h
  exact ⟨_, f, c, n, h, rfl, h₁, h₂⟩

/-- Both ways along a chord carry one label. -/
lemma Labels.symm {e : E} (h : L.Labels i e a b) : L.Labels i e b a := by
  obtain ⟨f, c, n, h, rfl, rfl, rfl⟩ := h
  obtain ⟨c', h', e₁, e₂⟩ := L.opp n h
  exact ⟨_, c', _, h', gl.side_oppDart (f, n), e₁, e₂⟩

/-- A chord has one label. -/
lemma Labels.unique {e e' : E} (h : L.Labels i e a b) (h' : L.Labels i e' a b) : e = e' := by
  obtain ⟨f, c, n, h, rfl, rfl, rfl⟩ := h
  obtain ⟨f', c', m, h', rfl, e₁, e₂⟩ := h'
  obtain ⟨rfl, rfl, -⟩ := eq_of_side_eq h h' e₁ e₂
  rfl

variable (L) [Finite F]

/-- **The triangulation of a labelling**: its chords are the sides of the labelled triangles. -/
def triangulation : Farey.Triangulation G where
  chord := L.Chord
  symm _ _ _ h := h.symm
  ne := by
    rintro i a b ⟨f, c, n, h, rfl, rfl⟩
    exact (ne_of_sbtw (positive_rotate h n)).1
  noncrossing _ _ _ _ _ h h' := h.not_crosses h'
  finite_crossing i a b := by
    choose j C hC using L.exists_tri
    refine (Set.finite_iUnion fun p : F × Fin 3 => (ModularWord.finite_setOf_crosses_smul a b
      (C p.1 p.2) (C p.1 (p.2 + 1))).image fun g => (g • C p.1 p.2, g • C p.1 (p.2 + 1))).subset ?_
    rintro ⟨p, q⟩ ⟨⟨f, c, n, h, rfl, rfl⟩, hx⟩
    obtain ⟨-, g, -, rfl⟩ := L.orbit (hC f) h
    exact Set.mem_iUnion.2 ⟨(f, n), g, hx, rfl⟩
  exists_apex := by
    rintro i a b ⟨f, c, n, h, rfl, rfl⟩
    exact ⟨c (n + 2), positive_rotate h n, ⟨f, c, n + 1, h, rfl, by rw [(fin_add n).1]⟩,
      ⟨f, c, n + 2, h, rfl, by rw [(fin_add n).2.1]⟩⟩
  invariant := by
    rintro i g hg a b ⟨f, c, n, h, rfl, rfl⟩
    exact chord_side (L.smul g hg h) n
  finite_orbits := by
    choose j C hC using L.exists_tri
    refine ⟨Set.range fun p : F × Fin 3 => (j p.1, C p.1 p.2, C p.1 (p.2 + 1)),
      Set.finite_range _, ?_⟩
    rintro i a b ⟨f, c, n, h, rfl, rfl⟩
    obtain ⟨rfl, g, hg, rfl⟩ := L.orbit (hC f) h
    exact ⟨g⁻¹, inv_mem hg, (f, n), by simp⟩
  free := by
    rintro i g hg a b x hs ⟨f, c, n, h, rfl, rfl⟩ hbx hxa e₁ e₂
    obtain rfl := apex_eq h n hs hbx hxa
    obtain ⟨-, hn, -⟩ := eq_of_side_eq (n := n + 1) (m := n) h (L.smul g hg h) e₁
      (by rw [(fin_add n).1]; exact e₂)
    exact absurd hn ((show ∀ n : Fin 3, n ≠ n + 1 by decide) n)
  halfTurn := by
    rintro i g hg a b ⟨f, c, n, h, rfl, rfl⟩ e₁ e₂
    obtain ⟨c', h', o₁, o₂⟩ := L.opp n h
    obtain ⟨o, o', -⟩ := eq_of_side_eq (n := n) (m := (gl.oppDart (f, n)).2) (L.smul g hg h) h'
      (o₁.trans e₁.symm) (o₂.trans e₂.symm)
    exact L.boundary h (Prod.ext o o')
  nonempty i := by
    obtain ⟨f, c, h⟩ := L.nonempty i
    exact ⟨_, _, chord_side h 0⟩

variable {L}

/-- The dart along a side of a labelled triangle. -/
def dart (h : L.tri i f c) (n : Fin 3) : L.triangulation.Dart :=
  ⟨i, c n, c (n + 1), chord_side h n⟩

/-- The dart after a side runs along the next side. -/
lemma dart_next (h : L.tri i f c) (n : Fin 3) : (dart h n).next = dart h (n + 1) := by
  have ht := (dart h n).isTriangle
  have e : (dart h n).apex = c (n + 1 + 1) :=
    (apex_eq h n ht.1 ht.2.2.1 ht.2.2.2).trans (by rw [(fin_add n).1])
  simp only [Farey.Triangulation.Dart.next, dart] at e ⊢
  congr 1

/-- All sides of a labelled triangle lie in one face of the triangulation. -/
lemma faceAt_dart (h : L.tri i f c) (n : Fin 3) :
    L.triangulation.faceAt (dart h n) = L.triangulation.faceAt (dart h 0) := by
  have e : ∀ k, L.triangulation.faceAt (dart h (k + 1)) = L.triangulation.faceAt (dart h k) :=
    fun k => by rw [← dart_next h k, Farey.Triangulation.faceAt_next]
  fin_cases n
  exacts [rfl, e 0, (e 1).trans (e 0)]

/-- Triangles with one label have corresponding darts in one orbit. -/
lemma mkDart_eq (h : L.tri i f c) (h' : L.tri j f c') (n : Fin 3) :
    L.triangulation.mkDart (dart h n) = L.triangulation.mkDart (dart h' n) := by
  obtain ⟨e, g, hg, rfl⟩ := L.orbit h h'
  exact Farey.Triangulation.mkDart_eq_iff.2 ⟨e, g, hg, rfl, rfl⟩

/-- Sides labelled by one edge are one edge of the triangulation. -/
lemma edgeAt_eq_of_side_eq (h : L.tri i f c) (h' : L.tri j f' c')
    (e : gl.side f n = gl.side f' m) :
    L.triangulation.edgeAt (dart h n) = L.triangulation.edgeAt (dart h' m) := by
  rcases gl.eq_or_oppDart_eq (p := (f, n)) (q := (f', m)) e.symm with e' | e'
  · simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact congrArg L.triangulation.edgeOf (mkDart_eq h h' m)
  · obtain ⟨d, hd, e₁, e₂⟩ := L.opp n h
    rw [← e'] at hd e₁ e₂
    rw [← Farey.Triangulation.edgeAt_rev (dart h n)]
    refine Eq.trans ?_ (congrArg L.triangulation.edgeOf (mkDart_eq hd h' m))
    show L.triangulation.edgeAt _ = L.triangulation.edgeAt (dart hd m)
    congr 1
    simp [Farey.Triangulation.Dart.rev, dart, e₁, e₂]

/-- Sides in one edge of the triangulation carry one label. -/
lemma side_eq_of_edgeAt_eq (h : L.tri i f c) (h' : L.tri j f' c')
    (e : L.triangulation.edgeAt (dart h n) = L.triangulation.edgeAt (dart h' m)) :
    gl.side f n = gl.side f' m := by
  obtain ⟨hi, g, hg, he⟩ := Farey.Triangulation.edgeAt_eq_iff.1 e
  simp only [dart] at hi hg he
  subst hi
  rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · obtain ⟨rfl, rfl, -⟩ := eq_of_side_eq (L.smul g hg h) h' e₁.symm e₂.symm
    rfl
  · obtain ⟨d, hd, o₁, o₂⟩ := L.opp n (L.smul g hg h)
    obtain ⟨p₁, p₂, -⟩ := eq_of_side_eq (n := (gl.oppDart (f, n)).2) (m := m) hd h'
      (e₂.symm.trans o₁.symm) (e₁.symm.trans o₂.symm)
    rw [p₁, p₂, gl.side_oppDart (f, n)]

variable (L)

/-- A face has a labelled triangle, in some component. -/
def repIdx (f : F) : I := (L.exists_tri f).choose

/-- The corners of a chosen triangle of a face. -/
def repCorners (f : F) : Fin 3 → FareyCusp := (L.exists_tri f).choose_spec.choose

omit [Finite F] in
/-- The chosen triangle of a face carries its label. -/
lemma tri_rep (f : F) : L.tri (L.repIdx f) f (L.repCorners f) :=
  (L.exists_tri f).choose_spec.choose_spec

/-- The edges of the gluing are the edges of the triangulation of a labelling. -/
def edgeEquiv : E ≃ L.triangulation.Edge :=
  Equiv.ofBijective
    (fun e => L.triangulation.edgeAt
      (dart (L.tri_rep (gl.exists_side_eq e).choose.1) (gl.exists_side_eq e).choose.2)) (by
    refine ⟨fun e e' he => ?_, fun q => ?_⟩
    · exact (gl.exists_side_eq e).choose_spec.symm.trans
        ((side_eq_of_edgeAt_eq _ _ he).trans (gl.exists_side_eq e').choose_spec)
    · obtain ⟨⟨i, a, b, hab⟩, rfl⟩ := Farey.Triangulation.exists_edgeAt_eq q
      obtain ⟨f, c, n, h, rfl, rfl⟩ := hab
      exact ⟨gl.side f n, edgeAt_eq_of_side_eq _ h (gl.exists_side_eq _).choose_spec⟩)

variable {L}

/-- The edge of any labelled side is the edge of its label. -/
theorem edgeEquiv_side (h : L.tri i f c) (n : Fin 3) :
    L.edgeEquiv (gl.side f n) = L.triangulation.edgeAt (dart h n) :=
  edgeAt_eq_of_side_eq _ h (gl.exists_side_eq _).choose_spec

/-- The edge of a chord of the triangulation is that of its label. -/
theorem edgeEquiv_eq_iff {e : E} (z : L.triangulation.Dart) :
    L.edgeEquiv e = L.triangulation.edgeAt z ↔ L.Labels z.idx e z.src z.dst := by
  obtain ⟨i, p, q, hz⟩ := z
  obtain ⟨f, c, n, h, rfl, rfl⟩ := hz
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [L.edgeEquiv.injective (he.trans (edgeEquiv_side h n).symm)]
    exact labels_side h n
  · rw [he.unique (labels_side h n)]
    exact edgeEquiv_side h n

variable (L)

/-- **The gluing of the triangulation of a labelling agrees** with the labelled gluing. -/
theorem agrees : gl.Agrees L.triangulation.gluing L.edgeEquiv := by
  let π : F → L.triangulation.Face := fun f => L.triangulation.faceAt (dart (L.tri_rep f) 0)
  have hπ : Function.Bijective π := by
    refine ⟨fun f f' hff => ?_, fun q => ?_⟩
    · have key : ∀ k, L.triangulation.mkDart (dart (L.tri_rep f') 0) =
          L.triangulation.mkDart (dart (L.tri_rep f) k) → f = f' := fun k hk => by
        obtain ⟨hi, g, hg, e₁, e₂⟩ := Farey.Triangulation.mkDart_eq_iff.1 hk
        simp only [dart] at hi hg e₁ e₂
        obtain ⟨rfl, -⟩ := eq_of_side_eq (n := 0) (m := k) (L.smul g hg (L.tri_rep f'))
          (hi ▸ L.tri_rep f) e₁.symm e₂.symm
        rfl
      rcases Farey.Triangulation.faceAt_eq_iff.1 hff with e | e | e
      · exact key 0 e
      · rw [dart_next] at e; exact key _ e
      · rw [dart_next, dart_next] at e; exact key _ e
    · obtain ⟨⟨i, a, b, hab⟩, rfl⟩ := Farey.Triangulation.exists_faceAt_eq q
      obtain ⟨f, c, n, h, rfl, rfl⟩ := hab
      exact ⟨f, (congrArg L.triangulation.faceOf (mkDart_eq (L.tri_rep f) h 0)).trans
        (faceAt_dart h n).symm⟩
  refine ⟨Equiv.ofBijective π hπ, fun f => ?_⟩
  obtain ⟨d, hd⟩ := Farey.Triangulation.isRotation_side (dart (L.tri_rep f) 0)
  refine ⟨-d, fun n => ?_⟩
  simp only [edgeEquiv_side (L.tri_rep f), Equiv.ofBijective_apply]
  have := hd (n + -d)
  rw [show n + -d + d = n by abel] at this
  rw [this]
  fin_cases n <;> simp [dart_next, Fin.add_def]

end FareyLabelling

end TriangleGluing

end Canon
