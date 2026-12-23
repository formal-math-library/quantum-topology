import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Basic

/-!
# Chords slide off cups

At a cup a circle runs down one strand, turns and runs up the next one. An end lifted to both
strands just above the cup gives the same word twice with opposite signs, so the glued diagram of
a pulled-back element placed on cups vanishes as soon as an end is on a strand that is replaced by
strands paired off by cups.
-/

noncomputable section

namespace Canon.FiniteType

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] {R : Type*}
  [CommRing R] {n m m' k i j : ℕ}

namespace Gluing

variable {p : Fin k → List (Fin m × Bool)}

/-- Some circle runs down the strand `s` and then up the strand `s'`. -/
def IsCup (p : Fin k → List (Fin m × Bool)) (s s' : Fin m) : Prop :=
  ∃ c Q, p c ~r (s, false) :: (s', true) :: Q

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
/-- Words made piece by piece from rotated lists of pieces are rotated. -/
theorem isRotated_flatMap {l l' : List β} (h : l ~r l') (g : β → List α) :
    l.flatMap g ~r l'.flatMap g := by
  obtain ⟨t, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop (t % l.length) l, List.flatMap_append]
  exact List.isRotated_append

/-- An end lifted to both strands of a cup, just above it, cancels. -/
theorem glueClass_cup_add (hp : IsGluing p) {s s' : Fin m} (h : IsCup p s s')
    (v : (Skeleton.strands m).Component → List α) (a : α) :
    glueClass R n p (Function.update v (.inr s) (a :: v (.inr s))) +
      glueClass R n p (Function.update v (.inr s') (a :: v (.inr s'))) = 0 := by
  obtain ⟨c, Q, hc⟩ := h
  have hs : (s, false) ∈ p c := hc.mem_iff.2 List.mem_cons_self
  have hs' : (s', true) ∈ p c := hc.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnd : (((s, false) :: (s', true) :: Q).map Prod.fst).Nodup :=
    (hc.perm.map Prod.fst).nodup_iff.1 (hp.nodup c)
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hne, hsQ⟩, hs'Q, -⟩ := hnd
  have hother : ∀ d, d ≠ c → ∀ y ∈ p d, y.1 ≠ s ∧ y.1 ≠ s' := fun d hd y hy => by
    have key : ∀ (t : Fin m) (b : Bool), (t, b) ∈ p c → y.1 ≠ t := fun t b ht he => by
      have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hy)
      have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) ht)
      have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count t)
        (Finset.subset_univ {d, c})
      rw [Finset.sum_pair hd, hp] at h3
      rw [he] at h1
      simp only at h2
      omega
    exact ⟨key s _ hs, key s' _ hs'⟩
  rw [glueClass, glueClass, glueSign_update hp v hs (by simp),
    glueSign_update hp v hs' (by simp),
    ChordWord.classOf_congr_order (w := glueWord p (Function.update v (.inr s) (a :: v (.inr s))))
      (w' := glueWord p (Function.update v (.inr s') (a :: v (.inr s')))) fun d => ?_]
  · simp
  · rcases d with d | d
    swap; · exact d.elim0
    simp only [Skeleton.SameOrder, glueWord, Sum.elim_inl]
    by_cases hd : d = c
    · subst hd
      refine (isRotated_flatMap hc _).trans (List.IsRotated.trans ?_ (isRotated_flatMap hc _).symm)
      refine ⟨0, (List.rotate_zero _).trans ?_⟩
      simp only [List.flatMap_cons]
      rw [List.flatMap_congr fun y hy => piece_update_of_ne v _ fun e =>
          hsQ (List.mem_map.2 ⟨y, hy, e⟩),
        List.flatMap_congr (g := piece v) (fun y hy => piece_update_of_ne v _ fun e =>
          hs'Q (List.mem_map.2 ⟨y, hy, e⟩))]
      simp [piece, hne, Ne.symm hne]
      rfl
    · refine ⟨0, (List.rotate_zero _).trans ?_⟩
      exact List.flatMap_congr fun y hy => by
        rw [piece_update_of_ne v _ (hother d hd y hy).1,
            piece_update_of_ne v _ (hother d hd y hy).2]

/-- An end lifted to all strands of a set paired off by cups, just above them, cancels. -/
theorem sum_glueClass_cups_eq_zero (hp : IsGluing p) (S : Finset (Fin m)) (τ : Fin m → Fin m)
    (hτ : ∀ s ∈ S, τ s ∈ S ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (IsCup p s (τ s) ∨ IsCup p (τ s) s))
    (v : (Skeleton.strands m).Component → List α) (a : α) :
    ∑ s ∈ S, glueClass R n p (Function.update v (.inr s) (a :: v (.inr s))) = 0 := by
  refine Finset.sum_involution (fun s _ => τ s) (fun s hs => ?_) (fun s hs _ => (hτ s hs).2.2.1)
    (fun s hs => (hτ s hs).1) (fun s hs => (hτ s hs).2.1)
  rcases (hτ s hs).2.2.2 with h | h
  · exact glueClass_cup_add hp h v a
  · rw [add_comm]
    exact glueClass_cup_add hp h v a

end Gluing

namespace FramedChordSpace

open Gluing ChordWord

variable {p : Fin k → List (Fin m × Bool)}

theorem glue_classOf (hp : IsGluing p) (v : (Skeleton.strands m).Component → List α)
    (hcard : Fintype.card α = n) (hv : ∀ a, ∑ c, (v c).count a = 2) :
    glue hp (classOf R n v) = glueClass R n p v := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let w : ChordWord (Skeleton.strands m) (Fin n) := (⟨v, hv⟩ : ChordWord _ α).relabel e
  rw [show classOf R n v = ofDiagram R (.mk w) from classOf_word ⟨v, hv⟩ hcard, glue_ofDiagram_mk]
  exact glueClass_map e v

/-- A pulled-back diagram below another one glues to the sum over its lifts. -/
theorem glue_stack_pullSum (hp : IsGluing p) (f : Fin m → Fin m')
    (u : ChordWord (Skeleton.strands m) (Fin i)) (w : ChordWord (Skeleton.strands m') (Fin j)) :
    glue hp (stack (ofDiagram R (.mk u)) (pullStrands f (ofDiagram R (.mk w)))) =
      ((lifts f w.word).map fun v => glueClass R (i + j) p fun c =>
        (v c).map .inr ++ (u.word c).map (.inl : Fin i → Fin i ⊕ Fin j)).sum := by
  rw [pullStrands_ofDiagram, ChordDiagram.pullSum_mk, map_multiset_sum, map_multiset_sum,
    Multiset.map_map, Multiset.map_map, ← classOf_word_fin u]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv => ?_)
  rw [Function.comp_apply, Function.comp_apply,
    stack_classOf u.count_eq_two fun b => (count_lifts hv b).trans (w.count_eq_two b)]
  refine glue_classOf hp _ (by simp) fun b => ?_
  rcases b with b | b
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (u.count_eq_two b)
    exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans
      ((count_lifts hv b).trans (w.count_eq_two b))
    exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1

/-- When the lowest end to be lifted goes to strands paired off by cups, the lifts cancel. -/
theorem sum_liftEnds_cups_eq_zero (hp : IsGluing p) (f : Fin m → Fin m') (s₀ : Fin m') (a : β)
    (L : List (Fin m' × β)) (τ : Fin m → Fin m) (x : Fin m → List α)
    (hτ : ∀ s, f s = s₀ → f (τ s) = s₀ ∧ τ (τ s) = s ∧ τ s ≠ s ∧
      (IsCup p s (τ s) ∨ IsCup p (τ s) s)) :
    ((liftEnds f ((s₀, a) :: L)).map fun e => glueClass R n p
      (Sum.elim (fun c => c.elim0) (fun s => (e s).map .inr ++ (x s).map .inl) :
        (Skeleton.strands m).Component → List (α ⊕ β))).sum = 0 := by
  rw [liftEnds, Multiset.map_bind, Multiset.sum_bind]
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 hy
  rw [Multiset.map_map]
  let V : (Skeleton.strands m).Component → List (α ⊕ β) :=
    Sum.elim (fun c => c.elim0) fun s => (e s).map .inr ++ (x s).map .inl
  refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun s _ => ?_))
    (sum_glueClass_cups_eq_zero (R := R) (n := n) hp (Finset.univ.filter fun s => f s = s₀) τ
      (fun s hs => ?_) V (.inr a))
  · refine congrArg (glueClass R n p) (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · by_cases hc : c = s
      · subst hc; simp [V]
      · simp [V, hc]
  · obtain ⟨h1, h2⟩ := hτ s (by simpa using hs)
    exact ⟨by simpa using h1, h2⟩

/-- A diagram pulled back along `f` and placed on cups glues to zero if one of its ends lies on a
strand that `f` replaces by strands paired off by cups. -/
theorem glue_stack_pullStrands_eq_zero (hp : IsGluing p)
    (x : FramedChordSpace R (Skeleton.strands m) i) (f : Fin m → Fin m')
    (w : ChordWord (Skeleton.strands m') (Fin j)) (s₀ : Fin m') (hw : w.word (.inr s₀) ≠ [])
    (τ : Fin m → Fin m)
    (hτ : ∀ s, f s = s₀ → f (τ s) = s₀ ∧ τ (τ s) = s ∧ τ s ≠ s ∧
      (IsCup p s (τ s) ∨ IsCup p (τ s) s)) :
    glue hp (stack x (pullStrands f (ofDiagram R (.mk w)))) = 0 := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hw
    obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem (List.mem_finRange s₀)
    have hnd := List.nodup_finRange m'
    rw [hS, List.nodup_append] at hnd
    obtain ⟨-, -, hdis⟩ := hnd
    let L₁ : List (Fin m' × Fin j) := S₁.flatMap fun s => (w.word (.inr s)).map fun b => (s, b)
    let L₂ : List (Fin m' × Fin j) :=
      l.map (fun b => (s₀, b)) ++ S₂.flatMap fun s => (w.word (.inr s)).map fun b => (s, b)
    have hends : ends w.word = L₁ ++ (s₀, a) :: L₂ := by
      simp [ends, hS, hl, L₁, L₂]
    have hlift : liftEnds f (ends w.word) = liftEnds f ((s₀, a) :: (L₂ ++ L₁)) := by
      rw [hends]
      refine (liftEnds_append_comm fun s hs hs' => ?_).trans (by rw [List.cons_append])
      simp only [L₁, L₂, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map,
        Function.comp_apply, List.map_cons, List.mem_cons, List.map_append,
            List.mem_append] at hs hs'
      obtain ⟨t, ht, b, -, rfl⟩ := hs
      rcases hs' with h | ⟨b', -, h⟩ | ⟨t', ht', b', -, h⟩
      · exact hdis t ht t (by simp [show t = s₀ from h]) rfl
      · exact hdis t ht t (by simp [show t = s₀ from h.symm]) rfl
      · exact hdis t ht t' (List.mem_cons_of_mem _ ht') h.symm
    rw [glue_stack_pullSum hp f u w]
    rw [lifts, hlift, Multiset.map_map]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun e _ => ?_))
      (sum_liftEnds_cups_eq_zero hp f s₀ a (L₂ ++ L₁) τ (fun s => u.word (.inr s)) hτ)
    refine congrArg (glueClass R (i + j) p) (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · rfl
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]

end FramedChordSpace

end Canon.FiniteType
