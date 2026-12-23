import Canon.Other.Proofs.FiniteType.LinkDeframing
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.ConnectSum
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BlockSplice
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ChordProducts
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide

/-!
# The deframing of glued products of chords

Deframing the glued diagram of a product of chords between strands trades every chord whose ends
come to lie on one circle for itself minus a kink, with the sign of the directions in which the
two strands are run through. A kink on a strand glues to the connected sum with `Θ` at its
circle.

## Main definitions

* `Canon.FiniteType.ChordSeries.deframedChord`: a chord less the kink for which it is traded.

## Main results

* `Canon.FiniteType.FramedChordSpace.deframeOnComponents_glue_stackedChords`
* `Canon.FiniteType.FramedChordSpace.glue_component_kink_mul`
-/

noncomputable section

namespace Canon.FiniteType

variable {R : Type*} [CommRing R] {N k n j : ℕ} {p : Fin k → List (Fin N × Bool)}
  {c : Fin N → Fin k} {ε : Fin N → Bool}

attribute [local instance 2000] instBEqOfDecidableEq

namespace Gluing

/-- The strand `s` is a piece of the circle `c s`, run through in the direction `ε s`. -/
def RunsThrough (p : Fin k → List (Fin N × Bool)) (c : Fin N → Fin k) (ε : Fin N → Bool) : Prop :=
  ∀ s, (s, ε s) ∈ p (c s)

/-- Every piece of a circle is the piece of its strand. -/
theorem RunsThrough.eq_of_mem (hc : RunsThrough p c ε) (hp : IsGluing p) {i : Fin k}
    {x : Fin N × Bool} (hx : x ∈ p i) : c x.1 = i ∧ x.2 = ε x.1 := by
  have hci : c x.1 = i := by
    by_contra hne
    have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hx)
    have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) (hc x.1))
    have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count x.1)
      (Finset.subset_univ {c x.1, i})
    rw [Finset.sum_pair hne, hp] at h3
    simp only at h2
    omega
  refine ⟨hci, ?_⟩
  have hm : (x.1, ε x.1) ∈ p i := by rw [← hci]; exact hc x.1
  have h := List.inj_on_of_nodup_map (hp.nodup i) hx hm rfl
  exact congrArg Prod.snd h

/-- The ends of a chord on a circle are those on the strands of the circle. -/
theorem RunsThrough.count_glueWord (hc : RunsThrough p c ε) (hp : IsGluing p) {α : Type*}
    [DecidableEq α] (v : (Skeleton.strands N).Component → List α) (i : Fin k) (a : α) :
    (glueWord p v (.inl i)).count a = ∑ s with c s = i, (v (.inr s)).count a := by
  have h := hp.sum_pieces (N := ℕ) fun s => if c s = i then (v (.inr s)).count a else 0
  rw [← Finset.sum_filter, Finset.sum_eq_single i (fun d _ hd => List.sum_eq_zero fun z hz => ?_)
    (fun h => absurd (Finset.mem_univ i) h)] at h
  · rw [← h]
    simp only [glueWord, Sum.elim_inl, List.count_flatMap, Function.comp_def, piece_count]
    exact congrArg List.sum (List.map_congr_left fun x hx => by rw [if_pos (hc.eq_of_mem hp hx).1])
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    rw [if_neg ((hc.eq_of_mem hp hx).1 ▸ hd)]

/-- The sign of glued words is the product of the signs of the strands. -/
theorem RunsThrough.glueSign_eq_prod (hc : RunsThrough p c ε) (hp : IsGluing p) {α : Type*}
    (v : (Skeleton.strands N).Component → List α) :
    glueSign p v = ∏ s, (if ε s then (1 : ℤ) else -1) ^ (v (.inr s)).length := by
  have hmem : ∀ d, ∀ x ∈ p d, (if x.2 then (1 : ℤ) else (-1) ^ (v (.inr x.1)).length) =
      (if ε x.1 then (1 : ℤ) else -1) ^ (v (.inr x.1)).length := fun d x hx => by
    rw [(hc.eq_of_mem hp hx).2]
    split_ifs <;> simp
  have h := hp.sum_pieces (N := Additive ℤ) fun s =>
    Additive.ofMul ((if ε s then (1 : ℤ) else -1) ^ (v (.inr s)).length)
  rw [glueSign, Finset.prod_congr rfl fun d _ => congrArg List.prod (List.map_congr_left (hmem d))]
  refine Additive.ofMul.injective ?_
  rw [ofMul_prod, ofMul_prod, ← h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ofMul_list_prod, List.map_map]
  rfl

end Gluing

namespace ChordWord

/-- Chords that are kinks already keep their class when shrunk to kinks. -/
theorem classOf_shrink_of_blocks {X : Skeleton} {α : Type*} [DecidableEq α] [Fintype α]
    (hcard : Fintype.card α = n) {w : X.Component → List α} (hw : ∀ a, ∑ d, (w d).count a = 2)
    {J : Finset α} (hJ : ∀ a ∈ J, ∃ d P Q, w d = P ++ [a, a] ++ Q) :
    classOf R n w = classOf R n (shrink J w) := by
  induction J using Finset.induction_on with
  | empty => exact congrArg _ (funext fun d => by simp [shrink, kinks])
  | @insert a J ha ih =>
    obtain ⟨d, P, Q, hd⟩ := hJ a (Finset.mem_insert_self a J)
    rw [ih fun b hb => hJ b (Finset.mem_insert_of_mem hb)]
    have hle : ∀ e b, (w e).count b ≤ 2 := fun e b => (hw b) ▸
      Finset.single_le_sum (f := fun e => (w e).count b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
    have hout : a ∉ P ∧ a ∉ Q := by
      have h := hle d a
      rw [hd] at h
      simp only [List.count_append, List.count_cons_self, List.count_nil] at h
      exact ⟨List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega)⟩
    have hoff : ∀ e, e ≠ d → a ∉ w e := fun e he hm => by
      have h1 := hw a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), hd] at h1
      have h2 := Finset.single_le_sum (f := fun e => (w e).count a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩)
      have h3 := List.count_pos_iff.2 hm
      simp only [List.count_append, List.count_cons_self] at h1
      omega
    have hsub : ∀ J' : Finset α, (∀ b ∈ J', ∃ d P Q, w d = P ++ [b, b] ++ Q) →
        J' ⊆ selfChords w := fun J' hJ' b hb => by
      obtain ⟨d', P', Q', h'⟩ := hJ' b hb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ b, d', le_antisymm (hle d' b) ?_⟩
      rw [h']
      simp only [List.count_append, List.count_cons_self]
      omega
    have hcount : ∀ b, ∑ e, (shrink J w e).count b = 2 := fun b =>
      (count_shrink (hsub J fun b hb => hJ b (Finset.mem_insert_of_mem hb))
        (fun b _ => hw b) b).trans (hw b)
    have hcount' : ∀ b, ∑ e, (shrink (insert a J) w e).count b = 2 := fun b =>
      (count_shrink (hsub _ hJ) (fun b _ => hw b) b).trans (hw b)
    set K : X.Component → List α := fun e => (J.filter (· ∈ w e)).toList
    set U : X.Component → List α := fun e => (w e).filter (· ∉ insert a J)
    have hsh : shrink J w = Function.update (shrink J w) d
        (P.filter (· ∉ J) ++ [a, a] ++ (Q.filter (· ∉ J) ++ kinks (K d))) := by
      rw [eq_comm, Function.update_eq_self_iff, shrink, hd]
      simp [K, ha, hd, List.filter_append]
    have hQ' : ∀ b ∈ Q.filter (· ∉ J) ++ kinks (K d), b ∉ [a, a] := fun b hb hb' => by
      obtain rfl : b = a := by simpa using hb'
      rcases List.mem_append.1 hb with h | h
      · exact hout.2 (List.mem_filter.1 h).1
      · exact ha (Finset.mem_filter.1 (Finset.mem_toList.1 (mem_kinks.1 h))).1
    have hk : ∀ e, ((if e = d then K e ++ [a] else K e) : List α).Perm
        ((insert a J).filter (· ∈ w e)).toList := fun e => by
      by_cases he : e = d
      · subst he
        rw [if_pos rfl, Finset.filter_insert, if_pos (by simp [hd])]
        exact (List.perm_append_singleton a (K e)).trans
          (Finset.toList_insert (by simp [ha])).symm
      · rw [if_neg he, Finset.filter_insert, if_neg (hoff e he)]
    have hU : ∀ e, U e = (w e).filter (· ∉ J) ∨ e = d := fun e => by
      by_cases he : e = d
      · exact .inr he
      · exact .inl (List.filter_congr fun b hb => by
          have : b ≠ a := fun h => hoff e he (h ▸ hb)
          simp [this])
    rw [hsh, classOf_block_to_end (shrink J w) d (P.filter (· ∉ J)) [a, a]
      (Q.filter (· ∉ J) ++ kinks (K d)) hcard (fun b hb => by
        obtain rfl : b = a := by simpa using hb
        simp) hQ' (fun b => by rw [← hsh]; exact hcount b)]
    refine (congrArg _ (funext fun e => ?_)).trans
      (classOf_kinks_congr hcard (u := U) (u' := U) (fun e => .of_eq rfl) (fun e => (hk e))
        fun b => ?_)
    · by_cases he : e = d
      · subst he
        have hP : ∀ L : List α, a ∉ L → L.filter (· ∉ insert a J) = L.filter (· ∉ J) :=
          fun L hL => List.filter_congr fun b hb => by
            have : b ≠ a := fun h => hL (h ▸ hb)
            simp [this]
        simp only [U, hd, List.filter_append, hP P hout.1, hP Q hout.2]
        simp [kinks]
      · rcases hU e with h | h
        · simp [h, he, shrink, K]
        · exact absurd h he
    · refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (hcount' b)
      exact ((perm_kinks (hk e)).append_left _).count_eq b

end ChordWord

namespace ChordSeries

/-- A chord between two strands less, if both lie on one circle, a kink on the first of them, with
the sign of the directions in which the strands are run through. -/
def deframedChord (c : Fin N → Fin k) (ε : Fin N → Bool) (a b : Fin N) : ChordSeries R N :=
  singleChord a b -
    if c a = c b then (if ε a = ε b then (1 : R) else -1) • singleChord a a else 0

/-- A product of sums is the sum over the choices of a factor in each place. -/
theorem prod_ofFn_add {A : Type*} [Ring A] : ∀ {n : ℕ} (f g : Fin n → A),
    (List.ofFn fun j => f j + g j).prod =
      ∑ J : Finset (Fin n), (List.ofFn fun j => if j ∈ J then g j else f j).prod := by
  intro n
  induction n with
  | zero => intro f g; simp [Finset.univ_unique]
  | succ n ih =>
    intro f g
    rw [List.ofFn_succ, List.prod_cons, ih, add_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have e : ∀ b : Bool, ∀ J : Finset (Fin n), ∀ i : Fin n,
        i.succ ∈ (if b then insert 0 (J.map (Fin.succEmb n)) else J.map (Fin.succEmb n)) ↔ i ∈ J :=
      fun b J i => by cases b <;> simp [Fin.succ_ne_zero]
    let Ψ : Finset (Fin n) × Bool → Finset (Fin (n + 1)) := fun x =>
      if x.2 then insert 0 (x.1.map (Fin.succEmb n)) else x.1.map (Fin.succEmb n)
    have hΨ : Function.Bijective Ψ := by
      refine ⟨fun x y h => ?_, fun J =>
        ⟨(J.preimage (Fin.succEmb n) (by simp), decide (0 ∈ J)), ?_⟩⟩
      · refine Prod.ext (Finset.ext fun i => ?_) ?_
        · rw [← e x.2 x.1 i, ← e y.2 y.1 i]; exact iff_of_eq (congrArg (i.succ ∈ ·) h)
        · have h0 := congrArg (fun J => decide ((0 : Fin (n + 1)) ∈ J)) h
          rcases x with ⟨J, b⟩
          rcases y with ⟨J', b'⟩
          cases b <;> cases b' <;> simp [Ψ] at h0 ⊢
      · ext i
        induction i using Fin.cases with
        | zero => by_cases h : (0 : Fin (n + 1)) ∈ J <;> simp [Ψ, h]
        | succ i => by_cases h : (0 : Fin (n + 1)) ∈ J <;> simp [Ψ, h, Fin.succ_ne_zero]
    rw [← (Equiv.ofBijective Ψ hΨ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Fintype.sum_bool]
    simp only [Equiv.ofBijective_apply, List.ofFn_succ, List.prod_cons, Ψ, if_true,
      Bool.false_eq_true, if_false]
    rw [add_comm]
    simp [Fin.succ_ne_zero]

/-- Scalars come out of a product. -/
theorem prod_ofFn_smul {A : Type*} [Ring A] [Algebra R A] : ∀ {n : ℕ} (r : Fin n → R)
    (f : Fin n → A),
    (List.ofFn fun j => r j • f j).prod = (∏ j, r j) • (List.ofFn f).prod := by
  intro n
  induction n with
  | zero => intro r f; simp
  | succ n ih =>
    intro r f
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, smul_mul_smul_comm,
      Fin.prod_univ_succ]

end ChordSeries

namespace FramedChordSpace

open Gluing ChordSeries
open ChordWord hiding singleChord

/-- The sign of glued stacked chords. -/
theorem glueSign_stackedChords_eq (hc : RunsThrough p c ε) (hp : IsGluing p)
    (q : Fin n → Fin N × Fin N) :
    (glueSign p (stackedChords q).word : R) =
      ∏ j, if ε (q j).1 = ε (q j).2 then 1 else -1 := by
  have hlen : ∀ s, ((stackedChords q).word (.inr s)).length =
      ∑ j, ((if s = (q j).1 then 1 else 0) + if s = (q j).2 then 1 else 0) := fun s => by
    simp only [stackedChords, Sum.elim_inr, List.length_flatMap, List.map_reverse,
      List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn, List.length_append,
      apply_ite List.length, List.length_cons, List.length_nil, zero_add]
  rw [hc.glueSign_eq_prod hp, Int.cast_prod]
  simp only [hlen, ← Finset.prod_pow_eq_pow_sum, Int.cast_prod, Int.cast_pow, Int.cast_ite,
    Int.cast_one, Int.cast_neg]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib]
  simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  cases ε (q j).1 <;> cases ε (q j).2 <;> simp

/-- Deframing a glued product of chords trades every chord for the deframed chord. -/
theorem deframeOnComponents_glue_stackedChords (hc : RunsThrough p c ε) (hp : IsGluing p)
    (q : Fin n → Fin N × Fin N) :
    ChordSpace.deframeOnComponents (ChordSpace.ofFramed R
        (glue hp (ofDiagram R (.mk (stackedChords q))))) =
      glue hp (ChordSeries.component R N n
        (List.ofFn fun j => deframedChord c ε (q j).1 (q j).2).prod) := by
  classical
  let lam : Fin n → R := fun j =>
    if c (q j).1 = c (q j).2 then -(if ε (q j).1 = ε (q j).2 then (1 : R) else -1) else 0
  have hd : ∀ j, deframedChord (R := R) c ε (q j).1 (q j).2 =
      singleChord (q j).1 (q j).2 + lam j • singleChord (q j).1 (q j).1 := fun j => by
    simp only [deframedChord, lam]
    split_ifs <;> simp [sub_eq_add_neg]
  simp only [hd]
  rw [prod_ofFn_add, map_sum, map_sum]
  let w : ChordWord (Skeleton.strands N) (Fin n) := stackedChords q
  let W : ChordWord (Skeleton.circles k) (Fin n) :=
    ⟨glueWord p w.word, fun a => by rw [count_glueWord hp, w.count_eq_two]⟩
  rw [glue_ofDiagram_mk, glueClass, map_zsmul, map_zsmul,
    show classOf R n (glueWord p (stackedChords q).word) = ofDiagram R (.mk W) from
      classOf_word_fin W, ChordSpace.ofFramed_ofDiagram, ChordSpace.deframeOnComponents_ofDiagram]
  show glueSign p w.word • ∑ J : Finset (Fin n), shrinkTerm R n J W.word = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  let q' : Fin n → Fin N × Fin N := fun j => if j ∈ J then ((q j).1, (q j).1) else q j
  let mu : Fin n → R := fun j => if j ∈ J then lam j else 1
  have hterm : (List.ofFn fun j => if j ∈ J then lam j • singleChord (q j).1 (q j).1
      else singleChord (R := R) (q j).1 (q j).2).prod =
      (∏ j, mu j) • (List.ofFn fun j => singleChord (q' j).1 (q' j).2).prod := by
    rw [← prod_ofFn_smul]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    simp only [mu, q']
    split_ifs <;> simp
  rw [hterm, map_smul, map_smul, (component_prod_singleChord q').1, glue_ofDiagram_mk, glueClass]
  have hcnt : ∀ a i, (W.word (.inl i)).count a =
      (if c (q a).1 = i then 1 else 0) + if c (q a).2 = i then 1 else 0 := fun a i => by
    show (glueWord p w.word (.inl i)).count a = _
    rw [hc.count_glueWord hp]
    simp only [w, stackedChords, Sum.elim_inr, List.count_flatMap, List.map_reverse,
      List.sum_reverse, Function.comp_def, List.count_append, apply_ite (List.count a),
      List.count_nil, ← List.ofFn_eq_map, List.sum_ofFn]
    rw [Finset.sum_comm, Finset.sum_eq_single a (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ a) h), Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hself : ∀ a, a ∈ selfChords W.word ↔ c (q a).1 = c (q a).2 := fun a => by
    simp only [selfChords, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i | i, hi⟩
      · rw [hcnt] at hi
        split_ifs at hi with h1 h2 <;> simp_all
      · exact i.elim0
    · intro h
      exact ⟨.inl (c (q a).1), by rw [hcnt]; simp [← h]⟩
  unfold shrinkTerm
  by_cases hJ : J ⊆ selfChords W.word
  swap
  · obtain ⟨a, ha, ha'⟩ := Finset.not_subset.1 hJ
    have : mu a = 0 := by simp [mu, lam, ha, mt (hself a).2 ha']
    rw [if_neg hJ, smul_zero, Finset.prod_eq_zero (Finset.mem_univ a) this, zero_smul]
  rw [if_pos hJ]
  let w' : ChordWord (Skeleton.strands N) (Fin n) := stackedChords q'
  let W' : ChordWord (Skeleton.circles k) (Fin n) :=
    ⟨glueWord p w'.word, fun a => by rw [count_glueWord hp, w'.count_eq_two]⟩
  have hscal : (∏ j, mu j) * (glueSign p w'.word : R) =
      (glueSign p w.word : R) * (-1) ^ J.card := by
    rw [glueSign_stackedChords_eq hc hp, glueSign_stackedChords_eq hc hp, ← Finset.prod_mul_distrib,
      show (-1 : R) ^ J.card = ∏ j, if j ∈ J then (-1 : R) else 1 by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · simp [mu, q', lam, hj, (hself j).1 (hJ hj)]
    · simp [mu, q', hj]
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, ← hscal]
  refine congrArg _ ?_
  have hblock : ∀ a ∈ J, ∃ d P Q, W'.word d = P ++ [a, a] ++ Q := fun a ha => by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hc (q a).1)
    obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem (List.mem_reverse.2 (List.mem_finRange a))
    have hpiece : ∃ P Q, piece w'.word ((q a).1, ε (q a).1) = P ++ [a, a] ++ Q := by
      simp only [piece, w', stackedChords, Sum.elim_inr, hr, List.flatMap_append,
        List.flatMap_cons, q', if_pos ha, if_true]
      split_ifs
      · exact ⟨_, _, (List.append_assoc _ _ _).symm⟩
      · exact (fun X Y : List (Fin n) => show ∃ P Q, (X ++ ([a] ++ [a] ++ Y)).reverse =
          P ++ [a, a] ++ Q from ⟨Y.reverse, X.reverse, by simp⟩) _ _
    obtain ⟨P, Q, hPQ⟩ := hpiece
    refine ⟨.inl (c (q a).1), l₁.flatMap (piece w'.word) ++ P, Q ++ l₂.flatMap (piece w'.word), ?_⟩
    simp [W', glueWord, hl, hPQ]
  show classOf R n (shrink J W.word) = classOf R n W'.word
  rw [classOf_shrink_of_blocks (Fintype.card_fin n) W'.count_eq_two hblock]
  refine congrArg _ (funext fun d => ?_)
  rcases d with i | i
  swap; · exact i.elim0
  have hpiece : ∀ x, (piece w.word x).filter (· ∉ J) = (piece w'.word x).filter (· ∉ J) :=
    fun x => by
      have h : (w.word (.inr x.1)).filter (· ∉ J) = (w'.word (.inr x.1)).filter (· ∉ J) := by
        simp only [w, w', stackedChords, Sum.elim_inr, List.filter_flatMap]
        refine List.flatMap_congr fun j _ => ?_
        by_cases hj : j ∈ J
        · rw [List.filter_eq_nil_iff.2, List.filter_eq_nil_iff.2] <;>
          · intro b hb
            split_ifs at hb <;> simp_all
        · simp [q', hj]
      unfold piece
      split_ifs
      · exact h
      · rw [List.filter_reverse, List.filter_reverse, h]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · simp only [W, W', glueWord, Sum.elim_inl, List.filter_flatMap]
    exact List.flatMap_congr fun x _ => hpiece x
  · refine congrArg _ (congrArg Finset.toList (Finset.filter_congr fun a ha => ?_))
    rw [← List.count_pos_iff, ← List.count_pos_iff, hcnt,
      show (W'.word (.inl i)).count a = if c (q a).1 = i then 2 else 0 by
        show (glueWord p w'.word (.inl i)).count a = _
        rw [hc.count_glueWord hp]
        simp only [w', stackedChords, Sum.elim_inr, List.count_flatMap, List.map_reverse,
          List.sum_reverse, Function.comp_def, List.count_append, apply_ite (List.count a),
          List.count_nil, ← List.ofFn_eq_map, List.sum_ofFn]
        rw [Finset.sum_comm, Finset.sum_eq_single a (fun j _ hj => by simp [hj])
          (fun h => absurd (Finset.mem_univ a) h), Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, q', ha,
          if_true, List.count_singleton_self]
        split_ifs <;> rfl,
      ← (hself a).1 (hJ ha)]
    split_ifs <;> simp

/-- A kink on a strand glues to the connected sum with `Θ` at its circle. -/
theorem glue_component_kink_mul (hc : RunsThrough p c ε) (hp : IsGluing p) (a : Fin N)
    (x : ChordSeries R N) (j : ℕ) :
    glue hp (ChordSeries.component R N (j + 1) (singleChord a a * x)) =
      connectSumAt (.inl (c a)) rfl (glue hp (ChordSeries.component R N j x))
        (ofDiagram R ChordDiagram.theta) := by
  rw [component_mul_eq_sum,
    Finset.sum_eq_single ⟨(1, j), Finset.mem_antidiagonal.2 (add_comm 1 j)⟩
      (fun q _ hq => ?_) (fun h => absurd (Finset.mem_attach _ _) h),
    ChordSeries.component_singleChord, glue_degreeCast]
  · induction ChordSeries.component R N j x using induction_on with
    | diagram D =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      let v : ChordWord (Skeleton.strands N) (Fin 1) := ChordWord.singleChord a a
      let T : ChordWord Skeleton.circle (Fin 1) :=
        ⟨fun _ => [0, 0], fun b => by simp [Subsingleton.elim b 0]⟩
      set V : (Skeleton.strands N).Component → List (Fin 1 ⊕ Fin j) :=
        fun d => (u.word d).map .inr ++ (v.word d).map .inl with hVdef
      have hV : ∀ b, ∑ d, (V d).count b = 2 := (v.stack u).count_eq_two
      rw [← classOf_word_fin v, ← classOf_word_fin u, stack_classOf v.count_eq_two u.count_eq_two,
        glue_classOf hp V (by simp) hV, glue_classOf hp _ (by simp) u.count_eq_two,
        show ofDiagram R ChordDiagram.theta = classOf R 1 T.word from (classOf_word_fin T).symm]
      simp only [glueClass, map_zsmul, LinearMap.smul_apply]
      have hone : glueSign p v.word = 1 := by
        rw [hc.glueSign_eq_prod hp, Finset.prod_eq_single a (fun s _ hs => by
          simp [v, ChordWord.singleChord, hs]) (fun h => absurd (Finset.mem_univ a) h)]
        cases ε a <;> simp [v, ChordWord.singleChord]
      refine congrArg₂ (· • ·) ?_ ?_
      · rw [hVdef, glueSign_append, glueSign_map, glueSign_map, hone, mul_one]
      refine Eq.trans ?_ (connectSumAt_classOf (X := Skeleton.circles k) (.inl (c a)) rfl
        (Fintype.card_fin j) (fun b => by rw [count_glueWord hp, u.count_eq_two])
        (Fintype.card_fin 1) T.count_eq_two).symm
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hc a)
      let W : ChordWord (Skeleton.circles k) (Fin 1 ⊕ Fin j) :=
        ⟨glueWord p V, fun b => by rw [count_glueWord hp, hV]⟩
      have hblock : ∀ b ∈ ({Sum.inl 0} : Finset (Fin 1 ⊕ Fin j)),
          ∃ d P Q, W.word d = P ++ [b, b] ++ Q := fun b hb => by
        obtain rfl := Finset.mem_singleton.1 hb
        have hpiece : ∃ P Q, piece V (a, ε a) =
            P ++ [Sum.inl 0, Sum.inl 0] ++ Q := by
          simp only [piece, hVdef, v, ChordWord.singleChord, Sum.elim_inr, if_true]
          split_ifs
          · exact ⟨_, [], (List.append_nil _).symm⟩
          · exact ⟨[], _, by simp; rfl⟩
        obtain ⟨P, Q, hPQ⟩ := hpiece
        exact ⟨.inl (c a), l₁.flatMap (piece V) ++ P, Q ++ l₂.flatMap (piece V), by
          simp [W, glueWord, hl, hPQ]⟩
      rw [degreeCast_classOf, show glueWord p V = W.word from rfl,
        classOf_shrink_of_blocks (by simp; omega) W.count_eq_two hblock]
      refine classOf_congr (Equiv.sumComm _ _) fun d => .of_eq ?_
      rcases d with i | i
      swap; · exact i.elim0
      have hfilter : (glueWord p V (.inl i)).filter
          (· ∉ ({Sum.inl 0} : Finset (Fin 1 ⊕ Fin j))) =
            (glueWord p u.word (.inl i)).map .inr := by
        simp only [glueWord, Sum.elim_inl, List.filter_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun x _ => ?_
        unfold piece
        split_ifs <;> simp [hVdef, List.filter_append, List.filter_map, Function.comp_def,
          List.filter_reverse, List.map_reverse, Subsingleton.elim _ (0 : Fin 1)]
      have hmem : Sum.inl 0 ∈ W.word (.inl i) ↔ i = c a := by
        rw [← List.count_pos_iff]
        show 0 < (glueWord p V (.inl i)).count _ ↔ _
        rw [hc.count_glueWord hp]
        have : ∀ s, (V (.inr s)).count (Sum.inl 0) = if s = a then 2 else 0 := fun s => by
          simp only [hVdef, v, ChordWord.singleChord, Sum.elim_inr]
          split_ifs <;> simp [List.count_eq_zero]
        simp only [this, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> simp [h, Ne.symm]
      show List.map _ (List.filter _ (glueWord p V (.inl i)) ++ kinks _) = _
      rw [hfilter]
      by_cases h : i = c a
      · subst h
        simp [spliceWord, Finset.filter_singleton, hmem.2 rfl, kinks, T, Function.comp_def]
      · simp [spliceWord, Finset.filter_singleton, mt hmem.1 h, kinks, h, Function.comp_def]
    | zero => simp
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
    | smul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
  · obtain ⟨⟨i, l⟩, hil⟩ := q
    have hi : i ≠ 1 := fun h => hq (Subtype.ext (Prod.ext h (by
      have := Finset.mem_antidiagonal.1 hil
      dsimp only at h this ⊢
      omega)))
    rw [component_singleChord_of_ne _ _ hi]
    simp

end FramedChordSpace

end Canon.FiniteType
