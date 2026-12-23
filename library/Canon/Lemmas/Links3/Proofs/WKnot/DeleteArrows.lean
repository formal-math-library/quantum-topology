import Canon.Lemmas.Links3.Proofs.WKnot.ArrowWord
import Canon.Lemmas.Perm.CycleImage
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Other.Proofs.FiniteType.WKnot.GaussDiagram
import Canon.Topology.Knot.Virtual.Link

/-!
# Deleting arrows of a long Gauss diagram

A long Gauss diagram closes up to a Gauss diagram on one circle.  Deleting arrows on the line is
deleting the same arrows on the circle.  It is also the operation on the official long Gauss
diagrams, which makes crossings virtual.

## Main definitions

* `Published3.Links.LongGauss.closure`: the Gauss diagram on one circle.
* `Published3.Links.LongGauss.toLong`: the official long Gauss diagram.

## Main results

* `Published3.Links.LongGauss.isDeletion_closure_iff`: the deletions of the closure are the
  renumberings of the closure of the diagram with the arrows deleted.
* `Published3.Links.LongGauss.toLong_deleteArrows`: deleting arrows erases them.
-/

open Equiv

namespace Published3.Links.LongGauss

/-- Let `l'` list the entries of the cyclic word `x :: l` with the property `P`, starting from `x`
as well.  Then the step from `x` in the shorter word is the first return in the longer one. -/
theorem exists_first_return {α β : Type*} [DecidableEq α] [DecidableEq β] {f : β → α}
    {P : α → Prop} [DecidablePred P] {x : β} {l : List α} {l' : List β} (hl : (f x :: l).Nodup)
    (hl' : (x :: l').Nodup) (h : l'.map f = l.filter P) :
    ∃ k > 0, ((f x :: l).formPerm ^ k) (f x) = f ((x :: l').formPerm x) ∧
      ∀ j < k, 0 < j → ¬ P (((f x :: l).formPerm ^ j) (f x)) := by
  cases l' with
  | nil =>
    refine ⟨(f x :: l).length, Nat.succ_pos _, ?_, fun j hj hj0 => ?_⟩
    · rw [List.formPerm_pow_length_eq_one_of_nodup _ hl, List.formPerm_singleton]
      rfl
    · rw [List.formPerm_pow_apply_head _ _ hl]
      have hj1 : j % (f x :: l).length = j := Nat.mod_eq_of_lt hj
      simp only [hj1]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      have := List.filter_eq_nil_iff.1 h.symm (l[i]'(by simpa using hj)) (List.getElem_mem _)
      simpa using this
  | cons y l' =>
    rw [List.formPerm_apply_head _ _ _ hl']
    obtain ⟨l₁, l₂, rfl, h₁, -, -⟩ := List.filter_eq_cons_iff.1 h.symm
    refine ⟨l₁.length + 1, Nat.succ_pos _, ?_, fun j hj hj0 => ?_⟩
    · rw [List.formPerm_pow_apply_head _ _ hl]
      have hj1 : (l₁.length + 1) % (f x :: (l₁ ++ f y :: l₂)).length = l₁.length + 1 :=
        Nat.mod_eq_of_lt (by simp)
      simp only [hj1]
      simp
    · rw [List.formPerm_pow_apply_head _ _ hl]
      have hj1 : j % (f x :: (l₁ ++ f y :: l₂)).length = j :=
        Nat.mod_eq_of_lt (by simp; omega)
      simp only [hj1]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      have hi : i < l₁.length := by omega
      have := h₁ (l₁[i]) (List.getElem_mem _)
      simpa [List.getElem_append_left hi] using this

/-- Leaving out the entries without the property `P` of a cyclic word turns the steps along the
word into the first returns to the other entries. -/
theorem exists_steps {α β : Type*} [DecidableEq α] [DecidableEq β] {f : β → α}
    (hf : Function.Injective f) {P : α → Prop} [DecidablePred P] {l : List α} {l' : List β}
    (hl : l.Nodup) (h : l'.map f = l.filter P) {x : β} (hx : x ∈ l') :
    ∃ k > 0, (l.formPerm ^ k) (f x) = f (l'.formPerm x) ∧
      ∀ j < k, 0 < j → ¬ P ((l.formPerm ^ j) (f x)) := by
  have hl' : l'.Nodup := (h ▸ hl.filter _ : (l'.map f).Nodup).of_map _
  have hfx : f x ∈ l := List.mem_of_mem_filter (h ▸ List.mem_map_of_mem hx)
  have hP : P (f x) := by
    have := List.of_mem_filter (h ▸ List.mem_map_of_mem hx : f x ∈ l.filter P)
    simpa using this
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hfx
  rw [List.filter_append, List.filter_cons_of_pos (by simpa using hP),
    List.map_eq_append_iff] at h
  obtain ⟨u', w', rfl, hu, hw⟩ := h
  obtain ⟨y, v', rfl, hy, hv⟩ := List.map_eq_cons_iff.1 hw
  obtain rfl := hf hy
  have h1 : (u ++ f y :: v) ~r (f y :: (v ++ u)) := List.isRotated_append
  have h2 : (u' ++ y :: v') ~r (y :: (v' ++ u')) := List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hl h1, List.formPerm_eq_of_isRotated hl' h2]
  exact exists_first_return (h1.nodup_iff.1 hl) (h2.nodup_iff.1 hl')
    (by rw [List.map_append, hv, hu, List.filter_append])

open Canon.FiniteType.WKnot

variable (D : GaussDiagram)

/-- The end point on the line that belongs to an end of a numbered arrow, the arrows being numbered
in the order of their tails. -/
def endPoint (p : Fin (tails D.ends).length × Bool) : EndPoint ℕ :=
  ((tails D.ends)[p.1], if p.2 then .head else .tail)

/-- Different ends are different end points. -/
theorem endPoint_injective : Function.Injective (endPoint D) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  refine Prod.ext (Fin.ext (D.isArrowWord.nodup_tails.getElem_inj_iff.1 h₁)) ?_
  cases s <;> cases t <;> simp_all

/-- The end points of the line are those of the numbered arrows. -/
theorem mem_ends_iff {e : EndPoint ℕ} : e ∈ D.ends ↔ e ∈ Set.range (endPoint D) := by
  constructor
  · intro he
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem (D.isArrowWord.mem_tails_fst he)
    refine ⟨(⟨i, hi⟩, decide (e.2 = .head)), Prod.ext h ?_⟩
    rcases e with ⟨a, _ | _⟩ <;> simp [endPoint]
  · rintro ⟨⟨i, s⟩, rfl⟩
    have h := mem_tails.1 (List.getElem_mem i.2)
    cases s
    · exact h
    · exact (D.isArrowWord.tail_mem_iff _).1 h

/-- The ends of the numbered arrows in the order of the line. -/
def circleWord : List (Fin (tails D.ends).length × Bool) :=
  D.ends.attach.map fun e =>
    (⟨(tails D.ends).idxOf e.1.1, List.idxOf_lt_length_iff.2 (D.isArrowWord.mem_tails_fst e.2)⟩,
      decide (e.1.2 = .head))

/-- The ends of the numbered arrows are the end points of the line, in the same order. -/
theorem map_endPoint_circleWord : (circleWord D).map (endPoint D) = D.ends := by
  rw [circleWord, List.map_map]
  refine (List.map_congr_left fun e _ => ?_).trans D.ends.attach_map_subtype_val
  rcases e with ⟨⟨a, _ | _⟩, he⟩ <;> simp [endPoint]

/-- Every end of an arrow is in the list. -/
theorem mem_circleWord (p : Fin (tails D.ends).length × Bool) : p ∈ circleWord D := by
  rw [← List.mem_map_of_injective (endPoint_injective D), map_endPoint_circleWord, mem_ends_iff]
  exact ⟨p, rfl⟩

/-- No end of an arrow is listed twice. -/
theorem nodup_circleWord : (circleWord D).Nodup :=
  ((map_endPoint_circleWord D).symm ▸ D.isArrowWord.nodup :
    ((circleWord D).map (endPoint D)).Nodup).of_map _

/-- The closure of a long Gauss diagram: the two ends of the line are joined, so that the last end
point is followed by the first one. The arrows are numbered in the order of their tails. -/
def closure : LinkGaussDiagram where
  m := (tails D.ends).length
  next := (circleWord D).formPerm
  sign i := D.sign (tails D.ends)[i]
  free := if (tails D.ends).length = 0 then 1 else 0

/-- The closure has one circle. -/
theorem numCircles_closure : (closure D).numCircles = 1 := by
  show Nat.card (Quotient (Perm.SameCycle.setoid (circleWord D).formPerm)) +
    (if (tails D.ends).length = 0 then 1 else 0) = 1
  split_ifs with h
  · have : IsEmpty (Fin (tails D.ends).length × Bool) := by rw [h]; infer_instance
    simp
  · have : Subsingleton (Quotient (Perm.SameCycle.setoid (circleWord D).formPerm)) := by
      refine ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_circleWord D x)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_circleWord D y)
      refine ⟨((j + ((circleWord D).length - i) : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, List.formPerm_pow_apply_getElem _ (nodup_circleWord D)]
      have : (i + (j + ((circleWord D).length - i))) % (circleWord D).length = j := by
        rw [show i + (j + ((circleWord D).length - i)) = j + (circleWord D).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      simp only [this]
    have : Nonempty (Quotient (Perm.SameCycle.setoid (circleWord D).formPerm)) :=
      ⟨Quotient.mk _ (⟨0, Nat.pos_of_ne_zero h⟩, false)⟩
    rw [Nat.card_unique]

/-- The arrows with names in `T`, by their numbers. -/
def numbers (T : Finset ℕ) : Finset (Fin (tails D.ends).length) :=
  Finset.univ.filter fun i => (tails D.ends)[i] ∈ T

/-- Deleting arrows on the line deletes the same arrows on the closure. -/
theorem isDeletion_closure (T : Finset ℕ) :
    (closure D).IsDeletion (numbers D T) (closure (D.deleteArrows T)) := by
  have ht : tails (D.deleteArrows T).ends = (tails D.ends).filter fun a => decide (a ∉ T) :=
    tails_filter D.ends fun a => decide (a ∉ T)
  have hmem : ∀ i : Fin (tails (D.deleteArrows T).ends).length,
      (tails (D.deleteArrows T).ends)[i] ∈ tails D.ends ∧
        (tails (D.deleteArrows T).ends)[i] ∉ T := fun i => by
    have h : (tails (D.deleteArrows T).ends)[i] ∈
        (tails D.ends).filter fun a => decide (a ∉ T) := ht ▸ List.getElem_mem i.2
    simpa using List.mem_filter.1 h
  have hex : ∀ i : Fin (tails (D.deleteArrows T).ends).length,
      ∃ j : Fin (tails D.ends).length,
        (tails D.ends)[j] = (tails (D.deleteArrows T).ends)[i] := fun i => by
    obtain ⟨j, hj, h⟩ := List.getElem_of_mem (hmem i).1
    exact ⟨⟨j, hj⟩, h⟩
  choose e he using hex
  have hinj : Function.Injective e := fun i j hij => by
    have h : (tails (D.deleteArrows T).ends)[i] = (tails (D.deleteArrows T).ends)[j] := by
      rw [← he, ← he, hij]
    exact Fin.ext ((D.deleteArrows T).isArrowWord.nodup_tails.getElem_inj_iff.1 h)
  have hend : endPoint D ∘ Prod.map e id = endPoint (D.deleteArrows T) :=
    funext fun p => Prod.ext (he p.1) rfl
  have hS : ∀ i, i ∈ numbers D T ↔ (tails D.ends)[i] ∈ T := fun i => by simp [numbers]
  have hword : (circleWord (D.deleteArrows T)).map (Prod.map e id) =
      (circleWord D).filter fun p => p.1 ∉ numbers D T := by
    refine List.map_injective_iff.2 (endPoint_injective D) ?_
    rw [List.map_map, hend, map_endPoint_circleWord]
    calc D.ends.filter (fun e => decide (e.1 ∉ T))
        = ((circleWord D).map (endPoint D)).filter (fun e => decide (e.1 ∉ T)) :=
          congrArg _ (map_endPoint_circleWord D).symm
      _ = _ := by
          rw [List.filter_map]
          refine congrArg _ (List.filter_congr fun p _ => ?_)
          simp only [Function.comp_apply, hS]
          rfl
  have hf : Function.Injective (Prod.map e (id : Bool → Bool)) :=
    hinj.prodMap Function.injective_id
  choose k hk0 hk hkj using fun p => exists_steps hf (P := fun p => p.1 ∉ numbers D T)
    (nodup_circleWord D) hword (mem_circleWord (D.deleteArrows T) p)
  have hnot : ∀ i, e i ∉ numbers D T := fun i hi => (hmem i).2 (he i ▸ (hS _).1 hi)
  refine ⟨⟨e, hinj⟩, ?_, fun b => congrArg D.sign (he b).symm,
    Perm.apply_eq_iff_exists_pow_of_steps _ _ (Prod.map e id) hf (fun p => p.1 ∈ numbers D T)
      (fun p => hnot p.1) k hk0 hk fun p j hj hj0 => not_not.1 (hkj p j hj hj0), ?_⟩
  · refine Set.Subset.antisymm (by rintro _ ⟨b, rfl⟩; exact Finset.mem_compl.2 (hnot b))
      fun a ha => ?_
    have h1 : (tails D.ends)[a] ∈ tails (D.deleteArrows T).ends := by
      rw [ht, List.mem_filter]
      exact ⟨List.getElem_mem a.2, decide_eq_true fun h => Finset.mem_compl.1 ha ((hS a).2 h)⟩
    obtain ⟨b, hb, hba⟩ := List.getElem_of_mem h1
    have h2 : (tails D.ends)[e ⟨b, hb⟩] = (tails D.ends)[a] := (he ⟨b, hb⟩).trans hba
    exact ⟨⟨b, hb⟩, Fin.ext (D.isArrowWord.nodup_tails.getElem_inj_iff.1 h2)⟩
  · rw [numCircles_closure, numCircles_closure]

/-- The Gauss diagrams that a deletion leaves are the renumberings of any one of them. -/
theorem isDeletion_iff_of_isDeletion {A B C : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (hC : A.IsDeletion S C) : A.IsDeletion S B ↔ C.IsDeletion ∅ B := by
  obtain ⟨c, hc, hcs, hcn, hcc⟩ := hC
  have step : ∀ p q, (∃ k > 0, (C.next ^ k) p = q ∧
      ∀ j, 0 < j → j < k → ((C.next ^ j) p).1 ∈ (∅ : Finset (Fin C.m))) ↔ C.next p = q := by
    refine fun p q => ⟨fun ⟨k, hk, h, hj⟩ => ?_, fun h => ⟨1, one_pos, h, by omega⟩⟩
    obtain rfl : k = 1 := by
      by_contra hne
      exact Finset.notMem_empty _ (hj 1 one_pos (by omega))
    exact h
  constructor
  · rintro ⟨b, hb, hbs, hbn, hbc⟩
    choose τ hτ using fun i => show b i ∈ Set.range c from hc.trans hb.symm ▸ Set.mem_range_self i
    have hmap : ∀ p : Fin B.m × Bool, Prod.map c id (Prod.map τ id p) = Prod.map b id p :=
      fun p => Prod.ext (hτ p.1) rfl
    refine ⟨⟨τ, fun i j h => b.injective (by rw [← hτ, ← hτ, h])⟩, ?_, fun a => ?_, fun p q => ?_,
      hbc.trans hcc.symm⟩
    · refine Set.Subset.antisymm (by simp) fun i _ => ?_
      obtain ⟨j, hj⟩ := show c i ∈ Set.range b from hb.trans hc.symm ▸ Set.mem_range_self i
      exact ⟨j, c.injective ((hτ j).trans hj)⟩
    · rw [hbs, ← hτ]
      exact (hcs _).symm
    · refine Iff.trans ?_ (step _ _).symm
      change _ ↔ C.next (Prod.map τ id p) = Prod.map τ id q
      rw [hbn, hcn, hmap, hmap]
  · rintro ⟨σ, hσ, hσs, hσn, hσc⟩
    refine ⟨σ.trans c, ?_, fun a => (hσs a).trans (hcs _), fun p q => ?_, hσc.trans hcc⟩
    · rw [← hc]
      exact Function.Surjective.range_comp (Set.range_eq_univ.1 (by simpa using hσ)) c
    · exact ((hσn p q).trans (step _ _)).trans (hcn _ _)

/-- **Deleting arrows.**  The Gauss diagrams that are left when the arrows with names in `T` are
deleted from the closure of a long Gauss diagram are the renumberings of the closure of the long
Gauss diagram with these arrows deleted. -/
theorem isDeletion_closure_iff (T : Finset ℕ) (B : LinkGaussDiagram) :
    (closure D).IsDeletion (numbers D T) B ↔ (closure (D.deleteArrows T)).IsDeletion ∅ B :=
  isDeletion_iff_of_isDeletion (isDeletion_closure D T)

/-- The letter of an end point, with the sign of its arrow. -/
def signedLetter (e : EndPoint ℕ) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) :=
  (ArrowWord.letter e).map (fun a => (a, D.sign a)) fun a => (a, D.sign a)

/-- The long Gauss diagram with its arrows numbered in the order of their tails. -/
def toLong : WKnot.LongGaussDiagram :=
  .ofWord (D.ends.map (signedLetter D))

/-- The word of a long Gauss diagram with signs has one tail and one head for each arrow. -/
theorem valid_signedLetter : WKnot.Valid (D.ends.map (signedLetter D)) := by
  have h := ArrowWord.valid_map_letter_iff.2 D.isArrowWord
  have := h.map (f := fun a => (a, D.sign a)) fun a _ b _ hab => (Prod.mk.inj hab).1
  rwa [List.map_map] at this

/-- The arrows of the word with signs, in the order of their tails. -/
theorem tails_signedLetter :
    WKnot.tails (D.ends.map (signedLetter D)) = (tails D.ends).map fun a => (a, D.sign a) := by
  rw [← ArrowWord.tails_map_letter, ← WKnot.tails_map, List.map_map]
  rfl

/-- Deleting arrows on the line in the official form: the arrows are given by their numbers. -/
theorem toLong_deleteArrows (T : Finset ℕ) :
    toLong (D.deleteArrows T) =
      (toLong D).erase (T.image fun a => (tails D.ends).idxOf a) := by
  have hv := valid_signedLetter D
  have hg := WKnot.renumberSigned_injOn hv
  rw [WKnot.LongGaussDiagram.erase, toLong, toLong, WKnot.LongGaussDiagram.word_ofWord hv,
    WKnot.renumberSigned_eq_map, List.filter_map, WKnot.LongGaussDiagram.ofWord_map
      (fun a => ((WKnot.tails (D.ends.map (signedLetter D))).idxOf a, a.2)) (fun _ => rfl) _
      (hg.mono (WKnot.arrows_filter_subset _ _)), List.filter_map]
  refine congrArg (fun w => WKnot.LongGaussDiagram.ofWord (w.map (signedLetter D)))
    (List.filter_congr fun e he => ?_)
  have hm := D.isArrowWord.mem_tails_fst he
  have hi : ((tails D.ends).map fun a => (a, D.sign a)).idxOf (e.1, D.sign e.1) =
      (tails D.ends).idxOf e.1 :=
    WKnot.idxOf_map_of_injOn (f := fun a => (a, D.sign a)) fun b _ hb => (Prod.mk.inj hb).1
  have ha : ∀ g : ℕ × ℤˣ → ℕ × ℤˣ,
      WKnot.arrowOf ((signedLetter D e).map g g) = g (e.1, D.sign e.1) := fun g => by
    rcases e with ⟨a, _ | _⟩ <;> rfl
  simp only [Function.comp_apply, ha, tails_signedLetter, hi, Finset.mem_image, decide_eq_decide,
    not_iff_not]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, h, hae⟩ => (List.idxOf_inj hm).1 hae.symm ▸ h⟩

end Published3.Links.LongGauss
