import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Turn

/-!
# Joining pieces into upward strands

A gluing may also join strands, run through upwards or downwards, into upward strands. This is a
linear map between the spaces of diagrams on strands; joining and then gluing is gluing along the
composed lists of pieces, moving strands along an injection is a special joining, and a stack of
two joinings is a joining of a stack. So a strand may be cut between two factors and a diagram at
a turn may be read on one side of it.

## Main definitions

* `Canon.FiniteType.Gluing.comp`: the composed lists of pieces.
* `Canon.FiniteType.FramedChordSpace.join`, `Canon.FiniteType.ChordSeries.join`: the maps.

## Main results

* `Canon.FiniteType.FramedChordSpace.glue_join`, `join_join`: composition.
* `Canon.FiniteType.ChordSeries.join_mul_join`: stacks.
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]
  [Fintype β] {k l l' m m₁ m₂ n i j : ℕ}

namespace Gluing

variable {p : Fin k → List (Fin l × Bool)} {q : Fin l → List (Fin m × Bool)}

/-- The words along upward strands into which pieces are joined. -/
def joinWord (q : Fin l → List (Fin m × Bool)) (v : (Skeleton.strands m).Component → List α) :
    (Skeleton.strands l).Component → List α :=
  Sum.elim (fun c => c.elim0) fun c => (q c).flatMap (piece v)

/-- The pieces run through for a piece: those joined into its strand, read backwards if it is run
through downwards. -/
def substPieces (q : Fin l → List (Fin m × Bool)) (y : Fin l × Bool) : List (Fin m × Bool) :=
  if y.2 then q y.1 else ((q y.1).map fun x => (x.1, !x.2)).reverse

/-- Gluing along `p` strands that are themselves joined along `q`. -/
def comp (p : Fin k → List (Fin l × Bool)) (q : Fin l → List (Fin m × Bool)) (c : Fin k) :
    List (Fin m × Bool) :=
  (p c).flatMap (substPieces q)

/-- A composed gluing runs through every piece once. -/
theorem IsGluing.comp (hp : IsGluing p) (hq : IsGluing q) : IsGluing (Gluing.comp p q) := fun s =>
    by
  have key : ∀ y : Fin l × Bool,
      ((substPieces q y).map Prod.fst).count s = ((q y.1).map Prod.fst).count s := fun y => by
    unfold substPieces
    split_ifs <;> simp [List.map_reverse, List.map_map, Function.comp_def]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    ((hp.sum_pieces fun t => ((q t).map Prod.fst).count s).trans (hq s))
  simp only [Gluing.comp, List.map_flatMap, List.count_flatMap, Function.comp_def, key]

omit [DecidableEq α] [Fintype α] in
/-- A piece of a joined strand is made of pieces. -/
theorem piece_joinWord (v : (Skeleton.strands m).Component → List α) (y : Fin l × Bool) :
    piece (joinWord q v) y = (substPieces q y).flatMap (piece v) := by
  obtain ⟨t, _ | _⟩ := y
  · simp only [piece, substPieces, joinWord, Sum.elim_inr, Bool.false_eq_true, if_false,
      List.reverse_flatMap, ← List.map_reverse, List.flatMap_map]
    refine List.flatMap_congr fun x _ => ?_
    obtain ⟨s, _ | _⟩ := x <;> simp [piece]
  · simp [piece, substPieces, joinWord]

omit [Fintype α] in
/-- Joining keeps the number of ends of every chord. -/
theorem count_joinWord (hq : IsGluing q) (v : (Skeleton.strands m).Component → List α) (a : α) :
    ∑ c, (joinWord q v c).count a = ∑ c, (v c).count a := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, joinWord, Sum.elim_inr]
  simp only [List.count_flatMap, Function.comp_def, piece_count]
  exact hq.sum_pieces fun s => (v (.inr s)).count a

/-- The sign of one piece. -/
def pieceSign (v : (Skeleton.strands m).Component → List α) (x : Fin m × Bool) : ℤ :=
  if x.2 then 1 else (-1) ^ (v (.inr x.1)).length

omit [DecidableEq α] [Fintype α] in
/-- The sign of a gluing is the product of those of its pieces. -/
theorem glueSign_eq_pieceSign (v : (Skeleton.strands m).Component → List α) :
    glueSign q v = ∏ t, ((q t).map (pieceSign v)).prod := rfl

omit [DecidableEq α] [Fintype α] in
/-- Signs multiply under composition. -/
theorem glueSign_comp (hp : IsGluing p) (v : (Skeleton.strands m).Component → List α) :
    glueSign (Gluing.comp p q) v = glueSign p (joinWord q v) * glueSign q v := by
  have hflip : ∀ L : List (Fin m × Bool),
      ((L.map fun x => (x.1, !x.2)).map (pieceSign v)).prod =
        (-1) ^ (L.map fun x => (v (.inr x.1)).length).sum * (L.map (pieceSign v)).prod := fun L =>
            by
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, ih]
      obtain ⟨s, _ | _⟩ := x
      · have h1 : ((-1 : ℤ) ^ (v (.inr s)).length) * (-1) ^ (v (.inr s)).length = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
        simp only [pieceSign, Bool.not_false, if_true, one_mul, Bool.false_eq_true, if_false]
        linear_combination (-(-1 : ℤ) ^ (L.map fun x => (v (.inr x.1)).length).sum *
          (L.map (pieceSign v)).prod) * h1
      · simp [pieceSign]; ring
  have hy : ∀ y : Fin l × Bool, ((substPieces q y).map (pieceSign v)).prod =
      pieceSign (joinWord q v) y * ((q y.1).map (pieceSign v)).prod := fun y => by
    obtain ⟨t, _ | _⟩ := y
    · simp only [substPieces, Bool.false_eq_true, if_false, List.map_reverse, List.prod_reverse,
        hflip]
      refine congrArg (· * _) ?_
      simp only [pieceSign, Bool.false_eq_true, if_false, joinWord, Sum.elim_inr,
        List.length_flatMap]
      refine congrArg (fun L => (-1 : ℤ) ^ List.sum L) (List.map_congr_left fun x _ => ?_)
      obtain ⟨s, _ | _⟩ := x <;> simp [piece]
    · simp [substPieces, pieceSign]
  have hprod := congrArg Additive.toMul
    (hp.sum_pieces (N := Additive ℤ) fun t => Additive.ofMul ((q t).map (pieceSign v)).prod)
  simp only [toMul_sum, toMul_list_sum, List.map_map, Function.comp_def, toMul_ofMul] at hprod
  simp only [glueSign_eq_pieceSign, Gluing.comp, List.flatMap_def,
    List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def, hy, List.prod_map_mul,
    Finset.prod_mul_distrib, hprod]

/-- The signed class on upward strands of a family of words on the pieces. -/
def joinClass (R : Type*) [CommRing R] (n : ℕ) (q : Fin l → List (Fin m × Bool))
    (v : (Skeleton.strands m).Component → List α) : FramedChordSpace R (Skeleton.strands l) n :=
  glueSign q v • ChordWord.classOf R n (joinWord q v)

/-- The joined class does not depend on the names of the chords. -/
theorem joinClass_map (e : α ≃ β)
    (v : (Skeleton.strands m).Component → List α) :
    joinClass R n q (fun c => (v c).map e) = joinClass R n q v := by
  refine congrArg₂ (· • ·) (by simp [glueSign]) (ChordWord.classOf_congr e fun c => .of_eq ?_).symm
  rcases c with c | c
  · exact c.elim0
  · simp only [joinWord, Sum.elim_inr, List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    unfold piece; split_ifs <;> simp

/-- The four-term relation passes to the joined diagrams. -/
theorem sum_travel_joinClass (hq : IsGluing q) (v : (Skeleton.strands m).Component → List α)
    (a x : α) (hax : a ≠ x) (hcard : Fintype.card α = n)
    (hcount : ∀ b, ∑ c, (v c).count b = if b = x then 1 else 2) :
    ∑ c, travel a x (v c) (fun r => joinClass R n q (Function.update v c r)) = 0 := by
  have h4 := sum_travel_classOf_eq_zero (R := R) (joinWord q v) a x hax hcard fun b => by
    rw [count_joinWord hq, hcount]
  rw [Fintype.sum_sum_type] at h4
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h4
  let Ψ : (Fin l → List α) → FramedChordSpace R (Skeleton.strands l) n := fun W =>
    ChordWord.classOf R n (Sum.elim (fun c => c.elim0) W :
      (Skeleton.strands l).Component → List α)
  have h := sum_travel_joined hq v a x Ψ
  simp only [Ψ, Sum.elim_update_right] at h
  simp only [joinWord, Sum.elim_inr] at h4
  simp only [joinClass, joinWord]
  rw [h, h4, smul_zero]

end Gluing

namespace FramedChordSpace

open Gluing ChordWord

variable {q : Fin l → List (Fin m × Bool)}

/-- The signed class on upward strands of a diagram on the pieces. -/
def joinDiagram (R : Type*) [CommRing R] (q : Fin l → List (Fin m × Bool))
    (D : ChordDiagram (Skeleton.strands m) n) : FramedChordSpace R (Skeleton.strands l) n :=
  Quotient.liftOn D (fun w => joinClass R n q w.word) fun w w' ⟨e, h⟩ => by
    rw [← joinClass_map e w.word]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · exact h (.inr c)

/-- The four-term relation holds after joining. -/
theorem satisfiesFourTerm_joinDiagram (hq : IsGluing q) :
    SatisfiesFourTerm (joinDiagram R q : ChordDiagram (Skeleton.strands m) n → _) := fun T =>
  (T.sum_fixedEnds (joinDiagram R q) (joinClass R n q) fun _ => rfl).trans
    (sum_travel_joinClass hq T.word _ _ T.fixedChord_ne_movingChord (Fintype.card_fin n) T.count_eq)

/-- Joining pieces into upward strands, on diagrams modulo the four-term relations. -/
def join (hq : IsGluing q) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands l) n :=
  lift (joinDiagram R q) (satisfiesFourTerm_joinDiagram hq)

/-- Joining a diagram. -/
theorem join_ofDiagram_mk (hq : IsGluing q) (w : ChordWord (Skeleton.strands m) (Fin n)) :
    join hq (ofDiagram R (.mk w)) = joinClass R n q w.word :=
  lift_ofDiagram _ _ _

/-- Joining the class of a family of words. -/
theorem join_classOf (hq : IsGluing q) (v : (Skeleton.strands m).Component → List α)
    (hcard : Fintype.card α = n) (hv : ∀ a, ∑ c, (v c).count a = 2) :
    join hq (classOf R n v) = joinClass R n q v := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let w : ChordWord (Skeleton.strands m) (Fin n) := (⟨v, hv⟩ : ChordWord _ α).relabel e
  rw [show classOf R n v = ofDiagram R (.mk w) from classOf_word ⟨v, hv⟩ hcard, join_ofDiagram_mk]
  exact joinClass_map e v

/-- Gluing joined strands is gluing along the composed lists. -/
theorem glue_join {p : Fin k → List (Fin l × Bool)} (hp : IsGluing p) (hq : IsGluing q)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    glue hp (join hq x) = glue (hp.comp hq) x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [join_ofDiagram_mk, glue_ofDiagram_mk, joinClass, map_zsmul,
      glue_classOf hp _ (Fintype.card_fin n) fun a => (count_joinWord hq _ a).trans
          (w.count_eq_two a),
      glueClass, smul_smul, mul_comm, ← glueSign_comp hp, glueClass]
    refine congrArg (_ • ·) (congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · simp only [glueWord, Sum.elim_inl, Gluing.comp, List.flatMap_assoc]
      exact List.flatMap_congr fun y _ => piece_joinWord _ y
    · exact c.elim0
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- Joining joined strands is joining along the composed lists. -/
theorem join_join {q' : Fin l' → List (Fin l × Bool)} (hq' : IsGluing q') (hq : IsGluing q)
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    join hq' (join hq x) = join (hq'.comp hq) x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [join_ofDiagram_mk, join_ofDiagram_mk, joinClass, map_zsmul,
      join_classOf hq' _ (Fintype.card_fin n) fun a =>
        (count_joinWord hq _ a).trans (w.count_eq_two a),
      joinClass, smul_smul, mul_comm, ← glueSign_comp hq', joinClass]
    refine congrArg (_ • ·) (congrArg _ (funext fun c => ?_))
    rcases c with c | c
    · exact c.elim0
    · simp only [joinWord, Sum.elim_inr, Gluing.comp, List.flatMap_assoc]
      exact List.flatMap_congr fun y _ => piece_joinWord _ y
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- Moving strands along an injection is joining single upward pieces. -/
theorem join_eq_extendStrands (hq : IsGluing q) (ι : Fin m ↪ Fin l)
    (h₁ : ∀ s, q (ι s) = [(s, true)]) (h₂ : ∀ c, (∀ s, ι s ≠ c) → q c = [])
    (x : FramedChordSpace R (Skeleton.strands m) n) : join hq x = extendStrands ι x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [join_ofDiagram_mk, extendStrands_ofDiagram, ChordDiagram.extendStrands_mk, joinClass,
      show glueSign q w.word = 1 from Finset.prod_eq_one fun c _ => List.prod_eq_one fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        by_cases hc : ∃ s, ι s = c
        · obtain ⟨s, rfl⟩ := hc
          obtain rfl : y = (s, true) := by simpa [h₁] using hy
          simp
        · simp [h₂ c (not_exists.1 hc)] at hy,
      one_smul, ← classOf_word_fin]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · exact c.elim0
    · by_cases hc : ∃ s, ι s = c
      · obtain ⟨s, rfl⟩ := hc
        simp [joinWord, h₁, piece, ChordWord.extendStrands, extendWord, ι.injective.extend_apply]
      · simp [joinWord, h₂ c (not_exists.1 hc), ChordWord.extendStrands, extendWord,
          Function.extend_apply' _ _ _ hc]
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- A stack of two joinings is the joining of the stack, the pieces of the lower one first. -/
theorem stack_join_join {q₁ : Fin l → List (Fin m₁ × Bool)} {q₂ : Fin l → List (Fin m₂ × Bool)}
    (hq₁ : IsGluing q₁) (hq₂ : IsGluing q₂) (hq : IsGluing q) (ι₁ : Fin m₁ ↪ Fin m)
    (ι₂ : Fin m₂ ↪ Fin m) (hd : ∀ a b, ι₁ a ≠ ι₂ b)
    (h : ∀ c, q c = (q₂ c).map (Prod.map ι₂ id) ++ (q₁ c).map (Prod.map ι₁ id))
    (x : FramedChordSpace R (Skeleton.strands m₁) i)
    (y : FramedChordSpace R (Skeleton.strands m₂) j) :
    stack (join hq₁ x) (join hq₂ y) = join hq (stack (extendStrands ι₁ x) (extendStrands ι₂ y)) :=
        by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      have hu := (u.extendStrands ι₁).count_eq_two
      have hv := (v.extendStrands ι₂).count_eq_two
      rw [join_ofDiagram_mk, join_ofDiagram_mk, extendStrands_ofDiagram, extendStrands_ofDiagram,
        ChordDiagram.extendStrands_mk, ChordDiagram.extendStrands_mk, ← classOf_word_fin,
        ← classOf_word_fin, stack_classOf' (Fintype.card_fin i) (Fintype.card_fin j) hu hv,
        join_classOf hq _ (by simp) fun b => ?_, joinClass, joinClass, joinClass]
      on_goal 1 => simp only [map_zsmul, LinearMap.smul_apply]
      on_goal 1 => rw [stack_classOf' (Fintype.card_fin i) (Fintype.card_fin j)
          (fun a => (count_joinWord hq₁ _ a).trans (u.count_eq_two a))
          (fun a => (count_joinWord hq₂ _ a).trans (v.count_eq_two a)), smul_smul]
      swap
      · rcases b with b | b
        · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hu b)
          exact (count_append_left Sum.inl_injective (fun _ _ => Sum.inr_ne_inl) _ _ _).2
        · refine (Finset.sum_congr rfl fun c _ => ?_).trans (hv b)
          exact (count_append_left Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) _ _ _).1
      set W : (Skeleton.strands m).Component → List (Fin i ⊕ Fin j) := fun c =>
        ((v.extendStrands ι₂).word c).map .inr ++ ((u.extendStrands ι₁).word c).map .inl with hW
      have e₁ : ∀ s, W (.inr (ι₁ s)) = (u.word (.inr s)).map .inl := fun s => by
        simp [hW, ChordWord.extendStrands, extendWord, ι₁.injective.extend_apply,
          Function.extend_apply' (f := ι₂) _ _ _ fun ⟨b, hb⟩ => hd s b hb.symm]
      have e₂ : ∀ s, W (.inr (ι₂ s)) = (v.word (.inr s)).map .inr := fun s => by
        simp [hW, ChordWord.extendStrands, extendWord, ι₂.injective.extend_apply,
          Function.extend_apply' (f := ι₁) _ _ _ fun ⟨b, hb⟩ => hd b s hb]
      refine congrArg₂ (· • ·) ?_ (congrArg _ (funext fun c => ?_))
      · simp only [glueSign, h, List.map_append, List.prod_append, Finset.prod_mul_distrib,
          List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, e₁, e₂,
          List.length_map]
      · rcases c with c | c
        · exact c.elim0
        simp only [joinWord, Sum.elim_inr, h, List.flatMap_append, List.flatMap_map,
          List.map_flatMap]
        refine congrArg₂ (· ++ ·) (List.flatMap_congr fun z _ => ?_)
          (List.flatMap_congr fun z _ => ?_)
        all_goals simp only [piece, Prod.map_fst, Prod.map_snd, id_eq, e₁, e₂]
        all_goals split_ifs <;> simp
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- Joining commutes with a change of the name of the degree. -/
theorem join_degreeCast (hq : IsGluing q) (h : i = j)
    (x : FramedChordSpace R (Skeleton.strands m) i) :
    join hq (degreeCast h x) = degreeCast h (join hq x) := by
  subst h; simp

/-- Turning the circles of a gluing keeps the glued diagrams. -/
theorem glue_eq_of_forall_isRotated {p p' : Fin k → List (Fin m × Bool)} (hp : IsGluing p)
    (hp' : IsGluing p') (h : ∀ c, p c ~r p' c) (x : FramedChordSpace R (Skeleton.strands m) n) :
    glue hp x = glue hp' x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [glue_ofDiagram_mk, glue_ofDiagram_mk, glueClass, glueClass,
      show glueSign p w.word = glueSign p' w.word from
        Finset.prod_congr rfl fun c _ => ((h c).perm.map _).prod_eq]
    refine congrArg (_ • ·) (classOf_congr_order fun c => ?_)
    rcases c with c | c
    · exact isRotated_flatMap (h c) _
    · exact c.elim0
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

end FramedChordSpace

namespace ChordSeries

open Gluing

variable {q : Fin l → List (Fin m × Bool)}

/-- Joining pieces into upward strands, on series. -/
def join (hq : IsGluing q) : ChordSeries R m →ₗ[R] ChordSeries R l where
  toFun x := ChordSeries.mk fun n => FramedChordSpace.join hq (component R m n x)
  map_add' x y := ChordSeries.ext fun n => by simp
  map_smul' c x := ChordSeries.ext fun n => by simp

/-- The parts of a joined series. -/
@[simp] theorem component_join (hq : IsGluing q) (x : ChordSeries R m) (n : ℕ) :
    component R l n (join hq x) = FramedChordSpace.join hq (component R m n x) :=
  component_mk _ n

/-- Joining joined series is joining along the composed lists. -/
theorem join_join {q' : Fin l' → List (Fin l × Bool)} (hq' : IsGluing q') (hq : IsGluing q)
    (x : ChordSeries R m) : join hq' (join hq x) = join (hq'.comp hq) x :=
  ChordSeries.ext fun n => by simp [FramedChordSpace.join_join]

/-- Moving strands along an injection is joining single upward pieces. -/
theorem join_eq_extendStrands (hq : IsGluing q) (ι : Fin m ↪ Fin l)
    (h₁ : ∀ s, q (ι s) = [(s, true)]) (h₂ : ∀ c, (∀ s, ι s ≠ c) → q c = [])
    (x : ChordSeries R m) : join hq x = extendStrands ι x :=
  ChordSeries.ext fun n => by simp [FramedChordSpace.join_eq_extendStrands hq ι h₁ h₂]

/-- A product of two joinings is the joining of a product, the pieces of the lower one first. -/
theorem join_mul_join {q₁ : Fin l → List (Fin m₁ × Bool)} {q₂ : Fin l → List (Fin m₂ × Bool)}
    (hq₁ : IsGluing q₁) (hq₂ : IsGluing q₂) (hq : IsGluing q) (ι₁ : Fin m₁ ↪ Fin m)
    (ι₂ : Fin m₂ ↪ Fin m) (hd : ∀ a b, ι₁ a ≠ ι₂ b)
    (h : ∀ c, q c = (q₂ c).map (Prod.map ι₂ id) ++ (q₁ c).map (Prod.map ι₁ id))
    (x : ChordSeries R m₁) (y : ChordSeries R m₂) :
    join hq₁ x * join hq₂ y = join hq (extendStrands ι₁ x * extendStrands ι₂ y) :=
  ChordSeries.ext fun n => by
    rw [component_join, component_mul_eq_sum, component_mul_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [FramedChordSpace.join_degreeCast, component_join, component_join, component_extendStrands,
      component_extendStrands, FramedChordSpace.stack_join_join hq₁ hq₂ hq ι₁ ι₂ hd h]

end ChordSeries

end Canon.FiniteType

end
