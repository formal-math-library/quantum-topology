/-
Replacing a patch by another and the classes of end pairs.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Topology.TetrahedralGluing.Patch

/-!
# Replacement of patches

A replacement of a patch by another with the same ports says on end pairs, in finitely many checks,
how the vertices and edges correspond: every edge of the old patch survives, finitely many vertices
and edges are new, and some corners may have their vertices merged.  Then in every surrounding the
classes of end pairs of the new gluing are those of the old one and the new ones, up to merging.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {α α' B τ : Type}

/-- The end pairs across the inner faces that avoid an end pair. -/
def innerNext (P : Patch α B) (x : α × Fin 4 × Fin 4) : List (α × Fin 4 × Fin 4) :=
  (List.finRange 4).filterMap fun a =>
    if a = x.2.1 ∨ a = x.2.2 then none
    else (P.partner (.inl (x.1, a))).getLeft?.map fun g =>
      (g.1, P.map (.inl (x.1, a)) x.2.1, P.map (.inl (x.1, a)) x.2.2)

/-- Statements on the end pairs across the inner faces are checked by evaluation. -/
instance decidableForallInnerNext (P : Patch α B) (x : α × Fin 4 × Fin 4)
    (p : α × Fin 4 × Fin 4 → Prop) [DecidablePred p] : Decidable (∀ y ∈ P.innerNext x, p y) :=
  decidable_of_iff ((P.innerNext x).all fun y => p y) (by simp)

/-- At most `n` inner faces lead from the one end pair to the other. -/
def InnerNear (P : Patch α B) : ℕ → (α × Fin 4 × Fin 4) → (α × Fin 4 × Fin 4) → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z ∈ P.innerNext x, P.InnerNear n z y

/-- Nearness of end pairs is checked by evaluation. -/
def decidableInnerNear [DecidableEq α] (P : Patch α B) :
    ∀ (n : ℕ) (x y : α × Fin 4 × Fin 4), Decidable (P.InnerNear n x y)
  | 0, x, y => inferInstanceAs (Decidable (x = y))
  | n + 1, x, y =>
    have : DecidablePred fun z => P.InnerNear n z y := fun z => decidableInnerNear P n z y
    decidable_of_iff (x = y ∨ (P.innerNext x).any fun z => P.InnerNear n z y) (by simp [InnerNear])

instance [DecidableEq α] (P : Patch α B) (n : ℕ) (x y : α × Fin 4 × Fin 4) :
    Decidable (P.InnerNear n x y) :=
  P.decidableInnerNear n x y

/-- An end pair of the port, as seen in the patch. -/
def portPair (P : Patch α B) (b : B) (i j : Fin 4) : α × Fin 4 × Fin 4 :=
  ((P.portFace b).1, P.map (.inr b) i, P.map (.inr b) j)

/-- The class in an assembled gluing of an end pair of the patch. -/
def innerPair (P : Patch α B) (C : Context τ B) (x : α × Fin 4 × Fin 4) :
    (P.assemble C).EndPair :=
  (P.assemble C).endPair (.inr x.1, x.2)

/-- A step across an inner face keeps the class. -/
theorem innerPair_next (P : Patch α B) (C : Context τ B) {x y : α × Fin 4 × Fin 4}
    (h : y ∈ P.innerNext x) : P.innerPair C y = P.innerPair C x := by
  simp only [innerNext, List.mem_filterMap] at h
  obtain ⟨a, -, ha⟩ := h
  split_ifs at ha with h'
  push Not at h'
  cases hp : P.partner (.inl (x.1, a)) with
  | inr b => simp [hp] at ha
  | inl g =>
    simp only [hp, Sum.getLeft?_inl, Option.map_some, Option.some.injEq] at ha
    subst ha
    obtain ⟨h1, h2⟩ := P.assemble_inner C hp
    have := (P.assemble C).endPair_map (t := .inr x.1) h'.1 h'.2
    rw [h1, h2] at this
    exact this

/-- Near end pairs have one class. -/
theorem InnerNear.innerPair_eq {P : Patch α B} (C : Context τ B) :
    ∀ {n : ℕ} {x y : α × Fin 4 × Fin 4}, P.InnerNear n x y → P.innerPair C x = P.innerPair C y
  | 0, _, _, h => congrArg _ h
  | _ + 1, _, _, .inl h => congrArg _ h
  | _ + 1, _, _, .inr ⟨_, hz, h⟩ => (P.innerPair_next C hz).symm.trans (h.innerPair_eq C)

/-- The class of an end pair on a face or port of the surroundings. -/
def outerPair (P : Patch α B) (C : Context τ B) (z : τ × Fin 4 ⊕ B) (i j : Fin 4) :
    (P.assemble C).EndPair :=
  (P.assemble C).endPair ((P.embed z).1.1, (P.embed z).2 i, (P.embed z).2 j)

/-- The gluing of the surroundings keeps the class. -/
theorem outerPair_partner (P : Patch α B) (C : Context τ B) (z : τ × Fin 4 ⊕ B) {i j : Fin 4}
    (hi : portLabel z ≠ i) (hj : portLabel z ≠ j) :
    P.outerPair C (C.partner z) (C.map z i) (C.map z j) = P.outerPair C z i j := by
  obtain ⟨h1, h2⟩ := P.assemble_embed C z
  have := (P.assemble C).endPair_map (t := (P.embed z).1.1) (a := (P.embed z).1.2)
    (i := (P.embed z).2 i) (j := (P.embed z).2 j)
    (by rw [← P.embed_label z]; exact (P.embed z).2.injective.ne hi)
    (by rw [← P.embed_label z]; exact (P.embed z).2.injective.ne hj)
  rw [h1, h2] at this
  simpa [outerPair] using this

/-- A function on end pairs respects an assembled gluing when it does so on the inner faces and
on those of the surroundings. -/
theorem pairGlued_cases (P : Patch α B) (C : Context τ B) {Z : Type}
    (F : (τ ⊕ α) × Fin 4 × Fin 4 → Z)
    (hin : ∀ x, ∀ y ∈ P.innerNext x, F (.inr y.1, y.2) = F (.inr x.1, x.2))
    (hout : ∀ z i j, portLabel z ≠ i → portLabel z ≠ j →
      F ((P.embed (C.partner z)).1.1, (P.embed (C.partner z)).2 (C.map z i),
          (P.embed (C.partner z)).2 (C.map z j)) =
        F ((P.embed z).1.1, (P.embed z).2 i, (P.embed z).2 j))
    {x y : (τ ⊕ α) × Fin 4 × Fin 4} (h : (P.assemble C).PairGlued x y) : F x = F y := by
  obtain ⟨a, hi, hj, rfl⟩ := h
  rcases hc : P.classify (x.1, a) with ⟨z, p⟩ | ⟨g, p⟩
  · have he := P.embed_of_classify hc
    obtain ⟨k1, k2⟩ := P.assemble_embed C z
    have hlab := P.embed_label z
    rw [he] at k1 k2 hlab
    rw [k1, k2]
    obtain ⟨t, u, v⟩ := x
    obtain ⟨i, rfl⟩ := p⁻¹.surjective u
    obtain ⟨j, rfl⟩ := p⁻¹.surjective v
    have hzi : portLabel z ≠ i := fun e => hi (by rw [← e]; exact hlab.symm)
    have hzj : portLabel z ≠ j := fun e => hj (by rw [← e]; exact hlab.symm)
    have hF := hout z i j hzi hzj
    rw [he] at hF
    simp at hF ⊢
    exact hF.symm
  · obtain ⟨t | s, u, v⟩ := x
    · simp [classify] at hc
    cases hp : P.partner (.inl (s, a)) with
    | inr b => simp [classify, hp] at hc
    | inl k =>
      obtain ⟨h1, h2⟩ := P.assemble_inner C hp
      simp only at h1 h2 hi hj ⊢
      rw [h1, h2]
      refine (hin (s, u, v) (k.1, P.map (.inl (s, a)) u, P.map (.inl (s, a)) v) ?_).symm
      refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
      simp [hp, hi, hj]

/-- End pairs or new edges are the same up to `n` inner faces and the merging of vertices. -/
def CloseUpTo {ι : Type} (P : Patch α B) (n : ℕ) (merged : List ((α × Fin 4) × (α × Fin 4))) :
    (α × Fin 4 × Fin 4) ⊕ ι → (α × Fin 4 × Fin 4) ⊕ ι → Prop
  | .inl u, .inl v => P.InnerNear n u v ∨ IsVertexPair u ∧ IsVertexPair v ∧
      (((u.1, u.2.1), (v.1, v.2.1)) ∈ merged ∨ ((v.1, v.2.1), (u.1, u.2.1)) ∈ merged)
  | .inr k, .inr l => k = l
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

instance {ι : Type} [DecidableEq α] [DecidableEq ι] (P : Patch α B) (n : ℕ)
    (merged : List ((α × Fin 4) × (α × Fin 4))) (u v : (α × Fin 4 × Fin 4) ⊕ ι) :
    Decidable (P.CloseUpTo n merged u v) := by
  rcases u with u | u <;> rcases v with v | v <;> simp only [CloseUpTo] <;> infer_instance

/-- The correspondence of end pairs under a replacement of the patch `P` by `Q`, with new edges
indexed by `ι`. -/
structure Replacement [DecidableEq α] (P : Patch α B) (Q : Patch α' B) (ι : Type) where
  /-- The number of inner faces that the checks may cross. -/
  depth : ℕ
  /-- The end pair of the new patch that an old one becomes. -/
  fwd : α × Fin 4 × Fin 4 → α' × Fin 4 × Fin 4
  /-- The new edges. -/
  extra : ι → α' × Fin 4 × Fin 4
  /-- The old end pair or new edge that an end pair of the new patch is. -/
  back : α' × Fin 4 × Fin 4 → (α × Fin 4 × Fin 4) ⊕ ι
  /-- The corners whose vertices are merged. -/
  merged : List ((α × Fin 4) × (α × Fin 4))
  /-- Old inner faces are respected. -/
  fwd_inner : ∀ x, ∀ y ∈ P.innerNext x, Q.InnerNear depth (fwd y) (fwd x)
  /-- Ports are kept. -/
  fwd_port : ∀ b i j, i ≠ 3 → j ≠ 3 → Q.InnerNear depth (fwd (P.portPair b i j)) (Q.portPair b i j)
  /-- Merged corners become one vertex. -/
  fwd_merged : ∀ m ∈ merged,
    Q.InnerNear depth (fwd (m.1.1, m.1.2, m.1.2)) (fwd (m.2.1, m.2.2, m.2.2))
  /-- Vertices stay vertices and edges stay edges. -/
  fwd_kind : ∀ x, IsVertexPair (fwd x) ↔ IsVertexPair x
  /-- Tails are kept. -/
  fwd_tail : ∀ x, Q.InnerNear depth (fwd (x.1, x.2.1, x.2.1)) ((fwd x).1, (fwd x).2.1, (fwd x).2.1)
  /-- Reversal is kept. -/
  fwd_reverse : ∀ x,
    Q.InnerNear depth (fwd (x.1, x.2.2, x.2.1)) ((fwd x).1, (fwd x).2.2, (fwd x).2.1)
  /-- A new edge taken backwards is another new edge. -/
  extra_reverse : ∀ k, IsVertexPair (extra k) ∨ ∃ l, l ≠ k ∧
    Q.InnerNear depth ((extra k).1, (extra k).2.2, (extra k).2.1) (extra l)
  /-- New inner faces are respected. -/
  back_inner : ∀ x, ∀ y ∈ Q.innerNext x, P.CloseUpTo depth merged (back y) (back x)
  /-- Ports come back to themselves. -/
  back_port : ∀ b i j, i ≠ 3 → j ≠ 3 →
    P.CloseUpTo depth merged (back (Q.portPair b i j)) (.inl (P.portPair b i j))
  /-- Going forth and back is the identity up to inner faces and merging. -/
  back_fwd : ∀ x, P.CloseUpTo depth merged (back (fwd x)) (.inl x)
  /-- New edges come back to themselves. -/
  back_extra : ∀ k, back (extra k) = .inr k
  /-- Every new end pair comes from an old one or is a new edge. -/
  fwd_back : ∀ y, Q.InnerNear depth (Sum.elim fwd extra (back y)) y

end Patch

namespace Patch.Replacement

variable {α α' B τ ι : Type} [DecidableEq α] {P : Patch α B} {Q : Patch α' B}
  (R : Replacement P Q ι) (C : Context τ B)

/-- The class after the replacement of an end pair before it. -/
def fwdClass : (τ ⊕ α) × Fin 4 × Fin 4 → (Q.assemble C).EndPair
  | (.inl t, p) => (Q.assemble C).endPair (.inl t, p)
  | (.inr s, p) => Q.innerPair C (R.fwd (s, p))

/-- Forward classes agree on faces and ports of the surroundings. -/
theorem fwdClass_embed (z : τ × Fin 4 ⊕ B) {i j : Fin 4} (hi : portLabel z ≠ i)
    (hj : portLabel z ≠ j) :
    R.fwdClass C ((P.embed z).1.1, (P.embed z).2 i, (P.embed z).2 j) = Q.outerPair C z i j := by
  rcases z with f | b
  · rfl
  · exact (R.fwd_port b i j hi.symm hj.symm).innerPair_eq C

/-- The map of classes from the old gluing. -/
def oldClass : (P.assemble C).EndPair → (Q.assemble C).EndPair :=
  Quot.lift (R.fwdClass C) fun _ _ h => by
    refine P.pairGlued_cases C (R.fwdClass C)
      (fun x y hy => (R.fwd_inner x y hy).innerPair_eq C) (fun z i j hi hj => ?_) h
    have hz : ∀ k, portLabel z ≠ k → portLabel (C.partner z) ≠ C.map z k := fun k hk => by
      rw [← C.map_self]
      exact (C.map z).injective.ne hk
    rw [R.fwdClass_embed C _ (hz i hi) (hz j hj), R.fwdClass_embed C z hi hj]
    exact Q.outerPair_partner C z hi hj

/-- The map of classes: old classes and new edges. -/
def transfer : (P.assemble C).EndPair ⊕ ι → (Q.assemble C).EndPair :=
  Sum.elim (R.oldClass C) fun k => Q.innerPair C (R.extra k)

/-- Two old classes are merged by the replacement. -/
def Merged (u v : (P.assemble C).EndPair ⊕ ι) : Prop :=
  ∃ m ∈ R.merged, u = .inl (P.innerPair C (m.1.1, m.1.2, m.1.2)) ∧
    v = .inl (P.innerPair C (m.2.1, m.2.2, m.2.2))

/-- The old class of an end pair after the replacement, up to merging. -/
def backClass : (τ ⊕ α') × Fin 4 × Fin 4 → Quot (R.Merged C)
  | (.inl t, p) => Quot.mk _ (.inl ((P.assemble C).endPair (.inl t, p)))
  | (.inr s, p) => Quot.mk _ ((R.back (s, p)).map (P.innerPair C) id)

/-- Old end pairs that count as close have one class up to merging. -/
theorem mk_eq_of_close {u v : (α × Fin 4 × Fin 4) ⊕ ι}
    (h : P.CloseUpTo R.depth R.merged u v) :
    Quot.mk (R.Merged C) (u.map (P.innerPair C) id) = Quot.mk _ (v.map (P.innerPair C) id) := by
  rcases u with u | k <;> rcases v with v | l
  case inr.inr => exact congrArg (fun k => Quot.mk (R.Merged C) (Sum.inr k)) h
  case inl.inl =>
    rcases h with h | ⟨hu, hv, h⟩
    · simp [h.innerPair_eq C]
    have e : ∀ w : α × Fin 4 × Fin 4, IsVertexPair w → w = (w.1, w.2.1, w.2.1) := fun w hw =>
      Prod.ext rfl (Prod.ext rfl hw.symm)
    rcases h with h | h
    · exact Quot.sound ⟨_, h, by rw [Sum.map_inl, ← e u hu], by rw [Sum.map_inl, ← e v hv]⟩
    · exact (Quot.sound
        ⟨_, h, by rw [Sum.map_inl, ← e v hv], by rw [Sum.map_inl, ← e u hu]⟩).symm
  all_goals exact h.elim

/-- The inverse map up to merging. -/
def backTransfer : (Q.assemble C).EndPair → Quot (R.Merged C) :=
  Quot.lift (R.backClass C) fun _ _ h => by
    refine Q.pairGlued_cases C (R.backClass C)
      (fun x y hy => R.mk_eq_of_close C (R.back_inner x y hy)) (fun z i j hi hj => ?_) h
    have hz : ∀ k, portLabel z ≠ k → portLabel (C.partner z) ≠ C.map z k := fun k hk => by
      rw [← C.map_self]
      exact (C.map z).injective.ne hk
    have key : ∀ z i j, portLabel z ≠ i → portLabel z ≠ j →
        R.backClass C ((Q.embed z).1.1, (Q.embed z).2 i, (Q.embed z).2 j) =
          Quot.mk _ (.inl (P.outerPair C z i j)) := by
      rintro (f | b) i j hi hj
      · rfl
      · exact R.mk_eq_of_close C (R.back_port b i j hi.symm hj.symm)
    rw [key _ _ _ (hz i hi) (hz j hj), key z i j hi hj, P.outerPair_partner C z hi hj]

/-- Every new class comes from an old one or from a new edge. -/
theorem transfer_surjective : Function.Surjective (R.transfer C) := by
  intro v
  obtain ⟨⟨t | s, p⟩, rfl⟩ := (Q.assemble C).exists_endPair v
  · exact ⟨.inl ((P.assemble C).endPair (.inl t, p)), rfl⟩
  · have h := (R.fwd_back (s, p)).innerPair_eq C
    rcases hb : R.back (s, p) with x | k
    · rw [hb] at h
      exact ⟨.inl (P.innerPair C x), h⟩
    · rw [hb] at h
      exact ⟨.inr k, h⟩

/-- Transfer followed by going back gives the class up to merging. -/
theorem backTransfer_transfer (u : (P.assemble C).EndPair ⊕ ι) :
    R.backTransfer C (R.transfer C u) = Quot.mk _ u := by
  rcases u with u | k
  · obtain ⟨⟨t | s, p⟩, rfl⟩ := (P.assemble C).exists_endPair u
    · rfl
    · exact R.mk_eq_of_close C (R.back_fwd (s, p))
  · exact congrArg (fun x => Quot.mk (R.Merged C) (Sum.map _ id x)) (R.back_extra k)

/-- Classes with one image are merged. -/
theorem eqvGen_of_transfer_eq {u v : (P.assemble C).EndPair ⊕ ι}
    (h : R.transfer C u = R.transfer C v) : Relation.EqvGen (R.Merged C) u v :=
  Quot.eqvGen_exact (by rw [← R.backTransfer_transfer C u, h, R.backTransfer_transfer C v])

end Patch.Replacement

end TetrahedralGluing
