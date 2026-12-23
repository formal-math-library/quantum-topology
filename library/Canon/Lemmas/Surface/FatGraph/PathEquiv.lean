/-
Edge paths of fat graphs up to backtracks.
-/
import Canon.Lemmas.Surface.FatGraph.Defs

/-!
# Edge paths of fat graphs

* `Surface.FatGraph.IsWalk.append`, `Surface.FatGraph.IsWalk.revWalk`: operations on edge paths.
* `Surface.FatGraph.PathEquiv.append`, `Surface.FatGraph.pathEquiv_self_revWalk`: edge paths up to
  backtracks form a groupoid.
* `Surface.FatGraph.reduce`, `Surface.FatGraph.pathEquiv_iff`: every edge path is equivalent to
  exactly one path without backtracks.
* `Surface.FatGraph.WalkMap.isWalk_wordImage`, `Surface.FatGraph.WalkMap.pathEquiv_wordImage`:
  maps of graphs act on edge paths.
* `Surface.FatGraph.WalkMap.Homotopic.refl`, `symm`, `trans`: homotopy is an equivalence.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph} {u v w a b : G.Dart} {l l' m m' : List G.Dart}

/-! ### Vertices -/

@[refl] theorem SameVertex.refl (G : FatGraph) (a : G.Dart) : G.SameVertex a a :=
  Equiv.Perm.SameCycle.refl _ _

theorem SameVertex.symm (h : G.SameVertex a b) : G.SameVertex b a :=
  Equiv.Perm.SameCycle.symm h

theorem SameVertex.trans (h : G.SameVertex a b) (h' : G.SameVertex b w) : G.SameVertex a w :=
  Equiv.Perm.SameCycle.trans h h'

theorem sameVertex_σ (a : G.Dart) : G.SameVertex a (G.σ a) :=
  Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

theorem sameVertex_σ_pow (a : G.Dart) (n : ℕ) : G.SameVertex a ((G.σ ^ n) a) :=
  Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

theorem SameVertex.mem_marked (h : G.SameVertex a b) : a ∈ G.marked ↔ b ∈ G.marked := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, G.σ_mem_marked]
    exact ih (sameVertex_σ_pow a n)

/-! ### Reversed paths -/

@[simp] theorem revWalk_nil (G : FatGraph) : G.revWalk [] = [] := rfl

@[simp] theorem length_revWalk (l : List G.Dart) : (G.revWalk l).length = l.length := by
  simp [revWalk]

@[simp] theorem revWalk_append (l l' : List G.Dart) :
    G.revWalk (l ++ l') = G.revWalk l' ++ G.revWalk l := by
  simp [revWalk]

@[simp] theorem revWalk_cons (a : G.Dart) (l : List G.Dart) :
    G.revWalk (a :: l) = G.revWalk l ++ [G.τ a] := by
  simp [revWalk]

@[simp] theorem revWalk_revWalk (l : List G.Dart) : G.revWalk (G.revWalk l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, G.τ_τ]

/-! ### Edge paths -/

@[simp] theorem isWalk_nil : G.IsWalk u [] v ↔ G.SameVertex u v := Iff.rfl

@[simp] theorem isWalk_cons :
    G.IsWalk u (a :: l) v ↔ G.SameVertex u a ∧ G.IsWalk (G.τ a) l v := Iff.rfl

theorem IsWalk.congr_start (h : G.SameVertex u w) (hl : G.IsWalk w l v) : G.IsWalk u l v := by
  cases l with
  | nil => exact h.trans hl
  | cons a l => exact ⟨h.trans hl.1, hl.2⟩

theorem IsWalk.congr_end (hl : G.IsWalk u l w) (h : G.SameVertex w v) : G.IsWalk u l v := by
  induction l generalizing u with
  | nil => exact SameVertex.trans hl h
  | cons a l ih => exact ⟨hl.1, ih hl.2⟩

theorem isWalk_refl (u : G.Dart) : G.IsWalk u [] u := SameVertex.refl G u

theorem isWalk_singleton (a : G.Dart) : G.IsWalk a [a] (G.τ a) :=
  ⟨SameVertex.refl G a, SameVertex.refl G _⟩

theorem isWalk_append :
    G.IsWalk u (l ++ l') v ↔ ∃ w, G.IsWalk u l w ∧ G.IsWalk w l' v := by
  induction l generalizing u with
  | nil =>
    exact ⟨fun h => ⟨u, isWalk_refl u, h⟩, fun ⟨w, h, h'⟩ => IsWalk.congr_start h h'⟩
  | cons a l ih =>
    simp only [List.cons_append, isWalk_cons, ih]
    exact ⟨fun ⟨h, w, h', h''⟩ => ⟨w, ⟨h, h'⟩, h''⟩, fun ⟨w, ⟨h, h'⟩, h''⟩ => ⟨h, w, h', h''⟩⟩

theorem IsWalk.append (h : G.IsWalk u l v) (h' : G.IsWalk v l' w) : G.IsWalk u (l ++ l') w :=
  isWalk_append.2 ⟨v, h, h'⟩

theorem IsWalk.revWalk (h : G.IsWalk u l v) : G.IsWalk v (G.revWalk l) u := by
  induction l generalizing u with
  | nil => exact SameVertex.symm h
  | cons a l ih =>
    rw [revWalk_cons]
    refine (ih h.2).append ⟨SameVertex.refl G _, ?_⟩
    rw [isWalk_nil, G.τ_τ]
    exact h.1.symm

theorem IsWalk.sameVertex_end (h : G.IsWalk u l v) (h' : G.IsWalk u l w) :
    G.SameVertex v w := by
  induction l generalizing u with
  | nil => exact SameVertex.trans (SameVertex.symm h) h'
  | cons a l ih => exact ih h.2 h'.2

/-! ### Backtracks -/

theorem Cancels.append_left (m : List G.Dart) (h : G.Cancels l l') :
    G.Cancels (m ++ l) (m ++ l') := by
  obtain ⟨p, q, a⟩ := h
  simpa only [List.append_assoc] using Cancels.intro (m ++ p) q a

theorem Cancels.append_right (m : List G.Dart) (h : G.Cancels l l') :
    G.Cancels (l ++ m) (l' ++ m) := by
  obtain ⟨p, q, a⟩ := h
  simpa only [List.append_assoc, List.cons_append] using Cancels.intro p (q ++ m) a

theorem Cancels.revWalk (h : G.Cancels l l') : G.Cancels (G.revWalk l) (G.revWalk l') := by
  obtain ⟨p, q, a⟩ := h
  simpa [G.τ_τ, List.append_assoc] using Cancels.intro (G.revWalk q) (G.revWalk p) a

theorem IsWalk.of_cancels (h : G.Cancels l l') (hl : G.IsWalk u l v) : G.IsWalk u l' v := by
  obtain ⟨p, q, a⟩ := h
  obtain ⟨x, hp, hxa, hτ, hq⟩ := isWalk_append.1 hl
  rw [G.τ_τ] at hq
  exact hp.append (hq.congr_start hxa)

@[refl] theorem PathEquiv.refl (l : List G.Dart) : G.PathEquiv l l := Relation.EqvGen.refl l

theorem PathEquiv.symm (h : G.PathEquiv l l') : G.PathEquiv l' l := Relation.EqvGen.symm _ _ h

theorem PathEquiv.trans (h : G.PathEquiv l l') (h' : G.PathEquiv l' m) : G.PathEquiv l m :=
  Relation.EqvGen.trans _ _ _ h h'

theorem PathEquiv.of_eq (h : l = l') : G.PathEquiv l l' := h ▸ PathEquiv.refl l

theorem Cancels.pathEquiv (h : G.Cancels l l') : G.PathEquiv l l' := Relation.EqvGen.rel _ _ h

/-- A function on edge paths which respects one backtrack respects their equivalence. -/
theorem PathEquiv.map {K : FatGraph} (f : List G.Dart → List K.Dart)
    (hf : ∀ l l', G.Cancels l l' → K.PathEquiv (f l) (f l')) (h : G.PathEquiv l l') :
    K.PathEquiv (f l) (f l') := by
  induction h with
  | rel x y h => exact hf x y h
  | refl x => exact PathEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem PathEquiv.append (h : G.PathEquiv l l') (h' : G.PathEquiv m m') :
    G.PathEquiv (l ++ m) (l' ++ m') :=
  (PathEquiv.map (fun x => x ++ m) (fun _ _ hc => (hc.append_right m).pathEquiv) h).trans
    (PathEquiv.map (fun x => l' ++ x) (fun _ _ hc => (hc.append_left l').pathEquiv) h')

theorem PathEquiv.revWalk (h : G.PathEquiv l l') :
    G.PathEquiv (G.revWalk l) (G.revWalk l') :=
  PathEquiv.map _ (fun _ _ hc => hc.revWalk.pathEquiv) h

/-- A path followed by its reverse is equivalent to the empty one. -/
theorem pathEquiv_self_revWalk (l : List G.Dart) : G.PathEquiv (l ++ G.revWalk l) [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : G.PathEquiv ([a] ++ (l ++ G.revWalk l) ++ [G.τ a]) ([a] ++ [] ++ [G.τ a]) :=
      ((PathEquiv.refl [a]).append ih).append (PathEquiv.refl _)
    refine PathEquiv.trans ?_ (h.trans (Cancels.intro [] [] a).pathEquiv)
    exact PathEquiv.of_eq (by simp)

theorem pathEquiv_revWalk_self (l : List G.Dart) : G.PathEquiv (G.revWalk l ++ l) [] := by
  simpa using pathEquiv_self_revWalk (G.revWalk l)

/-- A path and its reverse cancel inside a longer path. -/
theorem pathEquiv_append_revWalk_append (p l q : List G.Dart) :
    G.PathEquiv (p ++ l ++ (G.revWalk l ++ q)) (p ++ q) := by
  simpa [List.append_assoc] using
    ((PathEquiv.refl p).append (pathEquiv_self_revWalk l)).append (PathEquiv.refl q)

/-! ### Paths without backtracks -/

/-- A dart is put in front of a path without backtracks, and cancelled if it backtracks. -/
def push (G : FatGraph) (a : G.Dart) : List G.Dart → List G.Dart
  | [] => [a]
  | b :: l => if b = G.τ a then l else a :: b :: l

/-- The path without backtracks equivalent to a path. -/
def reduce (G : FatGraph) (l : List G.Dart) : List G.Dart :=
  l.foldr G.push []

@[simp] theorem reduce_nil (G : FatGraph) : G.reduce [] = [] := rfl

@[simp] theorem reduce_cons (a : G.Dart) (l : List G.Dart) :
    G.reduce (a :: l) = G.push a (G.reduce l) := rfl

theorem IsReduced.tail (h : G.IsReduced (a :: l)) : G.IsReduced l :=
  List.IsChain.tail h

theorem isReduced_push (a : G.Dart) (h : G.IsReduced l) : G.IsReduced (G.push a l) := by
  cases l with
  | nil => exact List.IsChain.singleton a
  | cons b l =>
    rw [push]
    split_ifs with hb
    · exact h.tail
    · exact List.IsChain.cons_cons hb h

theorem isReduced_reduce (l : List G.Dart) : G.IsReduced (G.reduce l) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih => exact isReduced_push a ih

theorem push_push (a : G.Dart) (h : G.IsReduced l) : G.push a (G.push (G.τ a) l) = l := by
  cases l with
  | nil => simp [push]
  | cons b l =>
    rw [push, G.τ_τ]
    split_ifs with hb
    · subst hb
      cases l with
      | nil => rfl
      | cons c l =>
        have hc : c ≠ G.τ b := (List.isChain_cons_cons.1 h).1
        simp [push, hc]
    · simp [push]

theorem reduce_eq_of_cancels (h : G.Cancels l l') : G.reduce l = G.reduce l' := by
  obtain ⟨p, q, a⟩ := h
  simp only [reduce, List.foldr_append, List.foldr_cons]
  exact congrArg (fun m => List.foldr G.push m p) (push_push a (isReduced_reduce q))

theorem pathEquiv_push (a : G.Dart) (l : List G.Dart) :
    G.PathEquiv (a :: l) (G.push a l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [push]
    split_ifs with hb
    · subst hb
      exact (Cancels.intro [] l a).pathEquiv
    · rfl

theorem pathEquiv_reduce (l : List G.Dart) : G.PathEquiv l (G.reduce l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (((PathEquiv.refl [a]).append ih)).trans (pathEquiv_push a _)

theorem IsReduced.reduce_eq (h : G.IsReduced l) : G.reduce l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reduce_cons, ih h.tail]
    cases l with
    | nil => rfl
    | cons b l => simp [push, (List.isChain_cons_cons.1 h).1]

/-- Paths are equivalent up to backtracks exactly when their reduced forms agree. -/
theorem pathEquiv_iff : G.PathEquiv l l' ↔ G.reduce l = G.reduce l' := by
  refine ⟨fun h => ?_, fun h => (pathEquiv_reduce l).trans
    ((PathEquiv.of_eq h).trans (pathEquiv_reduce l').symm)⟩
  induction h with
  | rel x y h => exact reduce_eq_of_cancels h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem PathEquiv.eq_of_isReduced (h : G.PathEquiv l l') (hl : G.IsReduced l)
    (hl' : G.IsReduced l') : l = l' := by
  rw [← hl.reduce_eq, ← hl'.reduce_eq]
  exact pathEquiv_iff.1 h

theorem IsWalk.push (h : G.IsWalk u (a :: l) v) : G.IsWalk u (G.push a l) v := by
  cases l with
  | nil => exact h
  | cons b l =>
    rw [FatGraph.push]
    split_ifs with hb
    · subst hb
      exact IsWalk.of_cancels (Cancels.intro [] l a) h
    · exact h

theorem IsWalk.reduce (h : G.IsWalk u l v) : G.IsWalk u (G.reduce l) v := by
  induction l generalizing u with
  | nil => exact h
  | cons a l ih => exact IsWalk.push ⟨h.1, ih h.2⟩

/-- A path running one way round circles of a blown up graph has no backtracks. -/
theorem isReduced_of_forall_inr {m : List G.blowUp.Dart} {b : Bool}
    (h : ∀ x ∈ m, ∃ a, x = .inr (a, b)) : G.blowUp.IsReduced m := by
  rw [IsReduced, List.isChain_iff_getElem]
  intro i hi e
  obtain ⟨a, ha⟩ := h _ (List.getElem_mem (by omega : i < m.length))
  obtain ⟨c, hc⟩ := h _ (List.getElem_mem hi)
  rw [ha, hc] at e
  exact Bool.not_ne_self b (congrArg Prod.snd (Sum.inr.inj e)).symm

/-- A conjugation of paths may be read backwards. -/
theorem PathEquiv.conj {p q : List G.Dart} (h : G.PathEquiv m (G.revWalk p ++ l ++ q)) :
    G.PathEquiv l (p ++ m ++ G.revWalk q) := by
  have h₂ := ((pathEquiv_self_revWalk p).append (PathEquiv.refl l)).append
    (pathEquiv_self_revWalk q)
  have h₁ := ((PathEquiv.refl p).append h).append (PathEquiv.refl (G.revWalk q))
  simp only [List.append_assoc, List.nil_append, List.append_nil] at h₁ h₂ ⊢
  exact h₂.symm.trans h₁.symm

/-! ### Maps of graphs -/

namespace WalkMap

variable (g : WalkMap G H)

theorem sameVertex_base (h : G.SameVertex u v) : H.SameVertex (g.base u) (g.base v) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (g.base_σ _)

@[simp] theorem wordImage_nil : g.wordImage [] = [] := rfl

@[simp] theorem wordImage_cons (a : G.Dart) (l : List G.Dart) :
    g.wordImage (a :: l) = g.word a ++ g.wordImage l := rfl

@[simp] theorem wordImage_append (l l' : List G.Dart) :
    g.wordImage (l ++ l') = g.wordImage l ++ g.wordImage l' :=
  List.flatMap_append

@[simp] theorem wordImage_revWalk (l : List G.Dart) :
    g.wordImage (G.revWalk l) = H.revWalk (g.wordImage l) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, g.word_τ]

theorem isWalk_wordImage (h : G.IsWalk u l v) :
    H.IsWalk (g.base u) (g.wordImage l) (g.base v) := by
  induction l generalizing u with
  | nil => exact g.sameVertex_base h
  | cons a l ih =>
    rw [wordImage_cons]
    exact ((g.isWalk a).congr_start (g.sameVertex_base h.1)).append (ih h.2)

theorem pathEquiv_wordImage (h : G.PathEquiv l l') :
    H.PathEquiv (g.wordImage l) (g.wordImage l') := by
  refine PathEquiv.map _ ?_ h
  rintro _ _ ⟨p, q, a⟩
  simpa [g.word_τ, List.append_assoc] using
    pathEquiv_append_revWalk_append (g.wordImage p) (g.word a) (g.wordImage q)

variable {g} {g' g'' : WalkMap G H}

theorem Homotopic.refl (g : WalkMap G H) : g.Homotopic g :=
  ⟨fun _ => [], fun _ => isWalk_refl _, fun _ => rfl, fun d => by simpa using PathEquiv.refl _⟩

theorem Homotopic.symm (h : g.Homotopic g') : g'.Homotopic g := by
  obtain ⟨c, hc, hσ, he⟩ := h
  refine ⟨fun d => H.revWalk (c d), fun d => (hc d).revWalk, fun d => by simp only [hσ],
    fun d => ?_⟩
  simpa using (he d).conj

theorem Homotopic.trans (h : g.Homotopic g') (h' : g'.Homotopic g'') : g.Homotopic g'' := by
  obtain ⟨c, hc, hσ, he⟩ := h
  obtain ⟨c', hc', hσ', he'⟩ := h'
  refine ⟨fun d => c d ++ c' d, fun d => (hc d).append (hc' d), fun d => by simp only [hσ, hσ'],
    fun d => ?_⟩
  refine (he' d).trans ?_
  simpa [List.append_assoc] using
    ((PathEquiv.refl (H.revWalk (c' d))).append (he d)).append (PathEquiv.refl (c' (G.τ d)))

end WalkMap

end FatGraph

end Surface

end
