import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Gluing
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.DeriveFintype

/-!
# The gluing map of a loop through strands

The value of a loop on words of horizontal chords respects the infinitesimal braid relations, so
it is a linear map from horizontal chord diagrams to unframed diagrams on the circle, and one of
their completions. It does not change when the loop is started elsewhere, and it commutes with
renumbering the strands.

## Main definitions

* `Canon.FiniteType.StrandLoop.glue`, `Canon.FiniteType.StrandLoop.glueSeries`: the two maps.
* `Canon.FiniteType.StrandLoop.relabel`: a loop with the strands renumbered.
-/

noncomputable section

namespace Canon.FiniteType

namespace StrandLoop

variable {R : Type*} [CommRing R] {m : ℕ} (L : StrandLoop m) {α : Type*}

/-- The ends on a strand of a nonempty word: those of the first letter, then those of the rest. -/
theorem ends_cons (e : α × (Fin m × Fin m)) (u : List (α × (Fin m × Fin m))) (s : Fin m) :
    ends (e :: u) s = (if e.2.1 = s ∨ e.2.2 = s then [e.1] else []) ++ ends u s := by
  simp only [ends, List.filter_cons]
  split_ifs <;> simp_all

/-- The sum over all strands of a function is its sum along the loop. -/
theorem sum_map_strands {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    (L.strands.map f).sum = ∑ s, f s := by
  rw [← List.sum_toFinset f L.nodup]
  exact Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun s => List.mem_toFinset.2 (L.mem s))
    fun _ _ => rfl

variable [DecidableEq α]

/-- Every end is met once along the loop. -/
theorem count_flatMap_orient (w : Fin m → List α) (x : α) :
    (L.strands.flatMap fun s => L.orient s (w s)).count x = ∑ s, (w s).count x := by
  rw [List.count_flatMap, L.sum_map_strands]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, orient]
  split_ifs <;> simp

omit L in
/-- A chord between two distinct strands has two ends. -/
theorem sum_count_ends {u : List (α × (Fin m × Fin m))} (hu : ∀ e ∈ u, e.2.1 ≠ e.2.2) (x : α) :
    ∑ s, (ends u s).count x = 2 * (u.map Prod.fst).count x := by
  induction u with
  | nil => simp [ends]
  | cons e u ih =>
    obtain ⟨a, i, j⟩ := e
    have hij : i ≠ j := hu _ List.mem_cons_self
    simp only [ends_cons, List.count_append, Finset.sum_add_distrib,
      ih fun e he => hu e (List.mem_cons_of_mem _ he), List.map_cons, List.count_cons]
    have : ∀ s, ((if i = s ∨ j = s then [a] else []).count x) =
        (if i = s then if a = x then 1 else 0 else 0) +
          (if j = s then if a = x then 1 else 0 else 0) := by
      intro s
      rcases eq_or_ne i s with rfl | hi
      · simp [hij.symm, List.count_singleton]
      · by_cases hj : j = s <;> simp [hi, hj, List.count_singleton]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      beq_iff_eq]
    ring

/-- The change of the reading of a strand when two adjacent ends `a`, `b` on it are exchanged is
a travel of `b` around `a`, up to the sign of the strand. -/
theorem travel_orient {M : Type*} [AddCommGroup M] {s : Fin m} {U V : List α} {a b : α}
    (hU : a ∉ U) (hV : a ∉ V) (g : List α → M) :
    g (L.orient s (U ++ a :: b :: V)) - g (L.orient s (U ++ b :: a :: V)) =
      L.endSign s • travel a b (L.orient s (U ++ a :: V)) g := by
  by_cases h : L.isUp s
  · simp [orient, endSign, h, travel_append, travel, travel_eq_zero, hU, hV]
  · simp [orient, endSign, h, travel_append, travel, travel_eq_zero, hU, hV]

/-- Names for a word with two adjacent letters singled out: the places in the part above them,
the two letters, the places in the part below. -/
inductive SplitName (A B : List (Fin m × Fin m)) : Type
  /-- A letter above. -/
  | upper (k : Fin A.length)
  /-- One of the two letters. -/
  | middle (c : Bool)
  /-- A letter below. -/
  | lower (k : Fin B.length)
deriving DecidableEq, Fintype

/-- A word with two adjacent letters `p`, `q` named `b` and `!b`, all others by their places. -/
def split (A B : List (Fin m × Fin m)) (p q : Fin m × Fin m) (b : Bool) :
    List (SplitName A B × (Fin m × Fin m)) :=
  (label A).map (fun x => (.upper x.1, x.2)) ++ (.middle b, p) :: (.middle !b, q) ::
    (label B).map fun x => (.lower x.1, x.2)

/-- Two labelled words with the same signs and the same reading have the same value. -/
theorem labelledValue_congr [Fintype α] {L' : StrandLoop m} {k : ℕ}
    {u v : List (α × (Fin m × Fin m))} (hd : (∀ x ∈ u, x.2.1 ≠ x.2.2) ↔ ∀ x ∈ v, x.2.1 ≠ x.2.2)
    (hs : L.wordSign (u.map Prod.snd) = L'.wordSign (v.map Prod.snd))
    (hr : L.reading u = L'.reading v) :
    L.labelledValue (R := R) k u = L'.labelledValue k v := by
  rw [labelledValue, labelledValue]
  by_cases h : ∀ x ∈ u, x.2.1 ≠ x.2.2
  · rw [if_pos h, if_pos (hd.1 h), hs, hr]
  · rw [if_neg h, if_neg fun h' => h (hd.2 h')]

omit [DecidableEq α] in
/-- The names of a labelled word are the places. -/
theorem map_fst_label (u : List (Fin m × Fin m)) :
    (label u).map Prod.fst = List.finRange u.length := by
  simp [label, List.map_map, Function.comp_def]

omit [DecidableEq α] in
/-- The names in a split word are all the names, once each. -/
theorem split_names (A B : List (Fin m × Fin m)) (p q : Fin m × Fin m) (b : Bool) :
    ((split A B p q b).map Prod.fst).Nodup ∧ ∀ x, x ∈ (split A B p q b).map Prod.fst := by
  have h : (split A B p q b).map Prod.fst = (List.finRange A.length).map .upper ++
      (.middle b) :: (.middle !b) :: (List.finRange B.length).map .lower := by
    simp only [split, List.map_append, List.map_cons, List.map_map, Function.comp_def]
    rw [← map_fst_label A, ← map_fst_label B, List.map_map, List.map_map]
    rfl
  rw [h]
  refine ⟨?_, ?_⟩
  · have h' : ((List.finRange B.length).map (SplitName.lower (A := A))).Nodup :=
      (List.nodup_finRange _).map fun _ _ e => by simpa using e
    have h'' : ((List.finRange A.length).map (SplitName.upper (B := B))).Nodup :=
      (List.nodup_finRange _).map fun _ _ e => by simpa using e
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_map]
    cases b <;> simp [h', h'']
  · rintro (x | c | x)
    · simp
    · cases b <;> cases c <;> simp
    · simp

omit [DecidableEq α] in
/-- A word computed with split names. -/
theorem wordValue_split (A B : List (Fin m × Fin m)) (p q : Fin m × Fin m) (b : Bool) :
    L.wordValue (A ++ p :: q :: B) = L.labelledValue (R := R)
      (Fintype.card (SplitName A B)) (split A B p q b) := by
  rw [L.labelledValue_eq _ (split_names A B p q b).1 (split_names A B p q b).2 rfl]
  congr 1
  simp only [split, List.map_append, List.map_cons, List.map_map, Function.comp_def]
  exact (congrArg₂ (fun x y => x ++ p :: q :: y) (map_snd_label A) (map_snd_label B)).symm

omit [DecidableEq α] in
/-- Chords on disjoint pairs of strands commute. -/
theorem wordValue_disjoint (A B : List (Fin m × Fin m)) {i j k l : Fin m} (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    L.wordValue (R := R) (A ++ (i, j) :: (k, l) :: B) =
      L.wordValue (A ++ (k, l) :: (i, j) :: B) := by
  rw [L.wordValue_split A B (i, j) (k, l) true, L.wordValue_split A B (k, l) (i, j) false]
  refine L.labelledValue_congr ?_ ?_ ?_
  · simp only [split, List.forall_mem_append, List.forall_mem_cons, Bool.not_true, Bool.not_false]
    tauto
  · simp only [split, wordSign, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      Bool.not_true, Bool.not_false]
    ring
  · refine List.flatMap_congr fun s _ => ?_
    simp only [split, ends_append, ends_cons, Bool.not_true, Bool.not_false]
    by_cases h : i = s ∨ j = s
    · have h' : ¬(k = s ∨ l = s) := by rintro (rfl | rfl) <;> simp_all
      simp [h, h']
    · simp [h]

omit [DecidableEq α] in
/-- The four-term relation of horizontal chords goes to the four-term relation on the circle. -/
theorem wordValue_fourTerm (A B : List (Fin m × Fin m)) {i j k : Fin m} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    L.wordValue (R := R) (A ++ (i, j) :: (i, k) :: B) + L.wordValue (A ++ (i, j) :: (j, k) :: B) =
      L.wordValue (A ++ (i, k) :: (i, j) :: B) + L.wordValue (A ++ (j, k) :: (i, j) :: B) := by
  rw [← sub_eq_zero, add_sub_add_comm, L.wordValue_split A B (i, j) (i, k) true,
    L.wordValue_split A B (i, j) (j, k) true, L.wordValue_split A B (i, k) (i, j) false,
    L.wordValue_split A B (j, k) (i, j) false]
  set N := Fintype.card (SplitName A B)
  set a : SplitName A B := .middle true with ha
  set b : SplitName A B := .middle false with hb
  set U : List (SplitName A B × (Fin m × Fin m)) := (label A).map fun x => (.upper x.1, x.2) with hU
  set V : List (SplitName A B × (Fin m × Fin m)) :=
    (label B).map fun x => (.lower x.1, x.2) with hV
  simp only [split, Bool.not_true, Bool.not_false, ← ha, ← hb, ← hU, ← hV]
  have haU : ∀ s, a ∉ ends U s := fun s h => by simpa [U, a] using mem_ends h
  have haV : ∀ s, a ∉ ends V s := fun s h => by simpa [V, a] using mem_ends h
  by_cases hd : ∀ e ∈ U ++ V, e.2.1 ≠ e.2.2
  swap
  · have hbad : ∀ x y : SplitName A B × (Fin m × Fin m),
        ¬∀ e ∈ U ++ x :: y :: V, e.2.1 ≠ e.2.2 := fun x y h => hd fun e he => h e <| by
      rw [List.mem_append] at he ⊢
      exact he.imp_right fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    simp only [labelledValue, if_neg (hbad _ _), sub_zero, add_zero]
  have hgood : ∀ x y : SplitName A B × (Fin m × Fin m), x.2.1 ≠ x.2.2 → y.2.1 ≠ y.2.2 →
      ∀ e ∈ U ++ x :: y :: V, e.2.1 ≠ e.2.2 := by
    intro x y hx hy e he
    simp only [List.mem_append, List.mem_cons] at he hd
    rcases he with h | rfl | rfl | h
    exacts [hd e (.inl h), hx, hy, hd e (.inr h)]
  set w : Fin m → List (SplitName A B) := fun s => ends U s ++
    ((if i = s ∨ j = s then [a] else []) ++ ((if k = s then [b] else []) ++ ends V s)) with hw
  let G : Fin m → List (SplitName A B) → UnframedCircleSum R := fun s l =>
    toCircle N (ChordWord.classOf R N fun _ : Skeleton.circle.Component =>
      L.strands.flatMap (Function.update (fun d => L.orient d (w d)) s l))
  have hcount : ∀ x, (L.strands.flatMap fun s => L.orient s (w s)).count x =
      if x = b then 1 else 2 := by
    intro x
    have h2 := sum_count_ends (hgood (a, i, j) (b, i, k) hij hik) x
    have hn := split_names A B (i, j) (i, k) true
    simp only [split, Bool.not_true, ← ha, ← hb, ← hU, ← hV] at hn
    rw [List.count_eq_one_of_mem hn.1 (hn.2 x)] at h2
    rw [count_flatMap_orient]
    have hsum : (∑ s, (ends (U ++ (a, i, j) :: (b, i, k) :: V) s).count x) =
        (∑ s, (w s).count x) + if x = b then 1 else 0 := by
      rw [show (if x = b then 1 else 0 : ℕ) =
        ∑ s : Fin m, if i = s then (if x = b then 1 else 0) else 0 by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hw, ends_append, ends_cons, List.count_append]
      rcases eq_or_ne i s with rfl | hs
      · simp only [true_or, if_true, if_neg hik.symm, List.count_cons, List.count_nil,
          beq_iff_eq, eq_comm (a := b)]
        omega
      · simp [hs]
    split_ifs at hsum ⊢ <;> omega
  have hoff : ∀ s, s ≠ i → s ≠ j → travel a b (L.orient s (w s)) (G s) = 0 := by
    intro s hi hj
    refine travel_eq_zero ?_ _
    simp only [hw, orient]
    by_cases hk : k = s <;> by_cases hu : L.isUp s <;>
      simp [haU s, haV s, hi.symm, hj.symm, hk, hu] <;> simp [a, b]
  have hG : ∀ s l, G s l = (toCircle (R := R) N).toAddMonoidHom (ChordWord.classOf R N
      (Function.update (fun _ : Skeleton.circle.Component =>
        L.strands.flatMap fun s => L.orient s (w s)) (.inl 0)
          (L.strands.flatMap (Function.update (fun d => L.orient d (w d)) s l)))) := by
    intro s l
    show toCircle N _ = toCircle N _
    refine congrArg _ (congrArg _ (funext fun d => ?_))
    rcases d with d | d
    · simp [Subsingleton.elim d 0]
    · exact d.elim0
  have hzero : travel a b (L.orient i (w i)) (G i) + travel a b (L.orient j (w j)) (G j) = 0 := by
    have h4 := congrArg (toCircle (R := R) N) (sum_travel_classOf_eq_zero (R := R)
      (fun _ : Skeleton.circle.Component => L.strands.flatMap fun s => L.orient s (w s)) a b
      (by simp [a, b]) rfl fun x => by simpa using hcount x)
    rw [map_sum, map_zero, Fintype.sum_sum_type] at h4
    simp only [Fin.sum_univ_one, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty,
      add_zero] at h4
    rw [← h4]
    refine Eq.trans ?_ (travel_map_addHom (toCircle (R := R) N).toAddMonoidHom _ _ _ _)
    rw [travel_flatMap L.nodup a b, L.sum_map_strands,
      Finset.sum_eq_add i j hij (fun s _ hs => ?_) (by simp) (by simp)]
    · congr 1 <;> refine congrArg _ (funext fun l => ?_) <;> exact hG _ l
    · exact (congrArg _ (funext fun l => (hG s l).symm)).trans (hoff s hs.1 hs.2)
  -- the change when the chord `{p, k}` passes the chord `{i, j}`, for `p` one of `i`, `j`
  have key : ∀ p : Fin m, p ≠ k → (p = i ∨ p = j) →
      L.labelledValue (R := R) N (U ++ (a, i, j) :: (b, p, k) :: V) -
        L.labelledValue N (U ++ (b, p, k) :: (a, i, j) :: V) =
      (L.wordSign (U.map Prod.snd) * L.wordSign (V.map Prod.snd) *
        (L.endSign i * L.endSign j * L.endSign k)) • travel a b (L.orient p (w p)) (G p) := by
    intro p hpk hp
    have hwp : w p = ends U p ++ a :: ends V p := by
      rcases hp with rfl | rfl <;> simp [hw, hpk.symm]
    have hread : ∀ E : List (SplitName A B × (Fin m × Fin m)),
        (∀ s, s ≠ p → ends E s = w s) →
        toCircle N (ChordWord.classOf R N fun _ : Skeleton.circle.Component => L.reading E) =
          G p (L.orient p (ends E p)) := by
      intro E hE
      refine congrArg _ (congrArg _ (funext fun _ => List.flatMap_congr fun s _ => ?_))
      rcases eq_or_ne s p with rfl | hs
      · simp
      · simp [hs, hE s hs]
    have h1 : ends (U ++ (a, i, j) :: (b, p, k) :: V) p = ends U p ++ a :: b :: ends V p := by
      rcases hp with rfl | rfl <;> simp [ends_append, ends_cons]
    have h2 : ends (U ++ (b, p, k) :: (a, i, j) :: V) p = ends U p ++ b :: a :: ends V p := by
      rcases hp with rfl | rfl <;> simp [ends_append, ends_cons]
    have hoth : ∀ s, s ≠ p → ends (U ++ (a, i, j) :: (b, p, k) :: V) s = w s ∧
        ends (U ++ (b, p, k) :: (a, i, j) :: V) s = w s := by
      intro s hs
      simp only [hw, ends_append, ends_cons]
      by_cases hk : k = s
      · subst hk
        simp [hik, hjk]
      · simp [hs.symm, hk]
    have hsign : L.wordSign ((U ++ (b, p, k) :: (a, i, j) :: V).map Prod.snd) =
        L.wordSign ((U ++ (a, i, j) :: (b, p, k) :: V).map Prod.snd) := by
      simp only [wordSign, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      ring
    rw [labelledValue, if_pos (hgood _ _ hij hpk), labelledValue, if_pos (hgood _ _ hpk hij),
      hsign, hread _ fun s hs => (hoth s hs).1, hread _ fun s hs => (hoth s hs).2, h1, h2,
      ← smul_sub, L.travel_orient (haU p) (haV p), ← hwp, smul_smul]
    refine congrArg (· • _) ?_
    simp only [wordSign, List.map_append, List.map_cons, List.map_map, List.prod_append,
      List.prod_cons]
    linear_combination ((U.map ((fun q => L.endSign q.1 * L.endSign q.2) ∘ Prod.snd)).prod *
      (V.map ((fun q => L.endSign q.1 * L.endSign q.2) ∘ Prod.snd)).prod *
        L.endSign i * L.endSign j * L.endSign k) * L.endSign_mul_self p
  rw [key i hik (.inl rfl), key j hjk (.inr rfl), ← smul_add, hzero, smul_zero]

omit [DecidableEq α] in
/-- The order of the two strands of a chord does not matter. -/
theorem wordValue_symm (A B : List (Fin m × Fin m)) (i j : Fin m) :
    L.wordValue (R := R) (A ++ (i, j) :: B) = L.wordValue (A ++ (j, i) :: B) := by
  let u (p : Fin m × Fin m) : List ((Fin A.length ⊕ Unit ⊕ Fin B.length) × (Fin m × Fin m)) :=
    (label A).map (fun x => (.inl x.1, x.2)) ++
      (.inr (.inl ()), p) :: (label B).map fun x => (.inr (.inr x.1), x.2)
  have hfst : ∀ p, (u p).map Prod.fst = (List.finRange A.length).map .inl ++
      .inr (.inl ()) :: (List.finRange B.length).map fun k => .inr (.inr k) := fun p => by
    simp only [u, List.map_append, List.map_cons, List.map_map, Function.comp_def]
    rw [← map_fst_label A, ← map_fst_label B, List.map_map, List.map_map]
    rfl
  have hu : ∀ p, L.wordValue (R := R) (A ++ p :: B) =
      L.labelledValue (Fintype.card (Fin A.length ⊕ Unit ⊕ Fin B.length)) (u p) := fun p => by
    rw [L.labelledValue_eq (u p) ?_ ?_ rfl]
    · congr 1
      simp only [u, List.map_append, List.map_cons, List.map_map, Function.comp_def]
      exact (congrArg₂ (fun x y => x ++ p :: y) (map_snd_label A) (map_snd_label B)).symm
    · rw [hfst]
      simp [List.nodup_append, List.nodup_map_iff Sum.inl_injective,
        List.nodup_map_iff (f := fun k => (Sum.inr (Sum.inr k) : Fin A.length ⊕ Unit ⊕ Fin
            B.length))
          (Sum.inr_injective.comp Sum.inr_injective), List.nodup_finRange]
    · rw [hfst]
      rintro (x | c | x) <;> simp
  rw [hu, hu]
  refine L.labelledValue_congr ?_ ?_ (List.flatMap_congr fun s _ => ?_)
  · simp only [u, List.forall_mem_append, List.forall_mem_cons, ne_comm (a := i)]
  · simp [u, wordSign, mul_comm (L.endSign i)]
  · simp [u, ends_append, ends_cons, or_comm]

omit [DecidableEq α] in
/-- A word with a chord from a strand to itself has value zero. -/
theorem wordValue_diag (A B : List (Fin m × Fin m)) (i : Fin m) :
    L.wordValue (R := R) (A ++ (i, i) :: B) = 0 := by
  rw [wordValue, labelledValue, if_neg]
  intro h
  have hmem : (i, i) ∈ (label (A ++ (i, i) :: B)).map Prod.snd := by simp [map_snd_label]
  obtain ⟨x, hx, hxi⟩ := List.mem_map.1 hmem
  exact h x hx (by rw [hxi])

omit [DecidableEq α] in
/-- The value of a word has as order the length of the word. -/
theorem wordValue_mem (u : List (Fin m × Fin m)) :
    L.wordValue (R := R) u ∈ unframedCircleGrading R u.length := by
  rw [wordValue, labelledValue]
  split_ifs
  · refine zsmul_mem ?_ _
    exact ⟨_, rfl⟩
  · exact zero_mem _

/-! ### Descent to horizontal chord diagrams -/

/-- The values of words, linearly on the free algebra. -/
def freeGlue : FreeAlgebra R (Fin m × Fin m) →ₗ[R] UnframedCircleSum R :=
  Finsupp.linearCombination R (fun u : FreeMonoid (Fin m × Fin m) => L.wordValue u.toList) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R)).toAlgHom.toLinearMap

omit [DecidableEq α] in
/-- On a word of chords `freeGlue` is the value of the word. -/
theorem freeGlue_prod (u : List (Fin m × Fin m)) :
    L.freeGlue (u.map (FreeAlgebra.ι R)).prod = L.wordValue u := by
  have h : FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (u.map (FreeAlgebra.ι R)).prod =
      MonoidAlgebra.single (FreeMonoid.ofList u) 1 := by
    induction u with
    | nil => simp [MonoidAlgebra.one_def]
    | cons p u ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, FreeMonoid.ofList_cons]
      simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.single_mul_single]
  simp [freeGlue, h]

omit L [DecidableEq α] in
/-- The words of chords span the free algebra. -/
theorem span_range_prod_ι :
    Submodule.span R (Set.range fun u : List (Fin m × Fin m) => (u.map (FreeAlgebra.ι R)).prod) =
      ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  clear * - x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | grade1 p => exact Submodule.subset_span ⟨[p], by simp⟩
  | mul x y hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u ++ v, by simp⟩
  | add x y hx hy => exact add_mem hx hy

omit [DecidableEq α] in
/-- `freeGlue` takes the defining relations of horizontal chords to equal values, in any
context. -/
theorem freeGlue_rel {x y : FreeAlgebra R (Fin m × Fin m)}
    (h : RingQuot.Rel (InfinitesimalBraidRel R m) x y) :
    ∀ a b, L.freeGlue (a * x * b) = L.freeGlue (a * y * b) := by
  induction h with
  | @of x y h =>
    intro a b
    have ha : a ∈ (⊤ : Submodule R _) := Submodule.mem_top
    have hb : b ∈ (⊤ : Submodule R _) := Submodule.mem_top
    rw [← span_range_prod_ι] at ha hb
    induction ha using Submodule.span_induction generalizing b with
    | zero => simp
    | add u v _ _ hu hv => simp [add_mul, hu b hb, hv b hb]
    | smul c u _ hu => simp [hu b hb]
    | mem u hu =>
      obtain ⟨A, rfl⟩ := hu
      induction hb using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => simp [mul_add, hu, hv]
      | smul c u _ hu => simp [hu]
      | mem v hv =>
        obtain ⟨B, rfl⟩ := hv
        have key : ∀ W : List (Fin m × Fin m),
            L.freeGlue ((A.map (FreeAlgebra.ι R)).prod * (W.map (FreeAlgebra.ι R)).prod *
              (B.map (FreeAlgebra.ι R)).prod) = L.wordValue (A ++ W ++ B) := fun W => by
          simp only [← List.prod_append, ← List.map_append, freeGlue_prod]
        cases h with
        | symm i j =>
          have h1 := key [(i, j)]
          have h2 := key [(j, i)]
          simp [L.wordValue_symm A B i j] at h1 h2 ⊢
          rw [h1, h2]
        | diag i =>
          have h1 := key [(i, i)]
          simp [L.wordValue_diag] at h1
          simpa using h1
        | @disjoint i j k l hij hkl hik hil hjk hjl =>
          have h1 := key [(i, j), (k, l)]
          have h2 := key [(k, l), (i, j)]
          simp [L.wordValue_disjoint A B hik hil hjk hjl] at h1 h2 ⊢
          rw [h1, h2]
        | @fourTerm i j k hij hik hjk =>
          have h1 := key [(i, j), (i, k)]
          have h2 := key [(i, j), (j, k)]
          have h3 := key [(i, k), (i, j)]
          have h4 := key [(j, k), (i, j)]
          simp [mul_add, add_mul] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h3, h4, L.wordValue_fourTerm A B hij hik hjk]
  | @add_left x y z _ ih => intro a b; simp [mul_add, add_mul, ih a b]
  | @mul_left x y z _ ih => intro a b; simpa [mul_assoc] using ih a (z * b)
  | @mul_right z x y _ ih => intro a b; simpa [mul_assoc] using ih (a * z) b

omit [DecidableEq α] in
/-- `freeGlue` depends only on the horizontal chord diagram. -/
theorem freeGlue_eq_of_mkAlgHom_eq {x y : FreeAlgebra R (Fin m × Fin m)}
    (h : RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) x = RingQuot.mkAlgHom R _ y) :
    L.freeGlue x = L.freeGlue y := by
  have h' : Quot.mk (RingQuot.Rel (InfinitesimalBraidRel R m)) x =
      Quot.mk (RingQuot.Rel (InfinitesimalBraidRel R m)) y := by
    simpa [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def] using h
  have := Quot.eqvGen_exact h'
  clear h h'
  induction this with
  | rel u v huv => simpa using L.freeGlue_rel huv 1 1
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- The gluing map of a loop, from horizontal chord diagrams to diagrams on the circle. -/
def glue : HorizontalChordAlgebra R m →ₗ[R] UnframedCircleSum R where
  toFun x := L.freeGlue (RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) x).choose
  map_add' x y := by
    rw [← map_add]
    refine L.freeGlue_eq_of_mkAlgHom_eq ?_
    rw [map_add]
    iterate 3 rw [Exists.choose_spec (RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) _)]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    refine L.freeGlue_eq_of_mkAlgHom_eq ?_
    rw [map_smul]
    iterate 2 rw [Exists.choose_spec (RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) _)]

omit [DecidableEq α] in
/-- A product of chords, the first on top, is glued to the value of its word. -/
theorem glue_prod (u : List (Fin m × Fin m)) :
    L.glue (u.map fun p => chord (R := R) p.1 p.2).prod = L.wordValue u := by
  have h : (u.map fun p => chord (R := R) p.1 p.2).prod =
      RingQuot.mkAlgHom R _ (u.map (FreeAlgebra.ι R)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [← L.freeGlue_prod u, h]
  exact L.freeGlue_eq_of_mkAlgHom_eq (Exists.choose_spec
    (RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) _))

omit L [DecidableEq α] in
/-- Products of `k` chords span the part of order `k`. -/
theorem degree_eq_span (k : ℕ) :
    HorizontalChordAlgebra.degree R m k = Submodule.span R
      ((fun u : List (Fin m × Fin m) => (u.map fun p => chord (R := R) p.1 p.2).prod) ''
        {u | u.length = k}) := by
  induction k with
  | zero =>
    rw [HorizontalChordAlgebra.degree, pow_zero, Submodule.one_eq_span]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      simp [List.length_eq_zero_iff.1 hu]
  | succ k ih =>
    rw [HorizontalChordAlgebra.degree, pow_succ', ← HorizontalChordAlgebra.degree, ih,
      Submodule.span_mul_span]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨p, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨p :: u, by simp_all, by simp⟩
    · rintro ⟨_ | ⟨p, u⟩, hu, rfl⟩
      · simp at hu
      · exact ⟨_, ⟨p, rfl⟩, _, ⟨u, by simpa using hu, rfl⟩, by simp⟩

omit [DecidableEq α] in
/-- The gluing map preserves the number of chords. -/
theorem glue_mem {k : ℕ} {x : HorizontalChordAlgebra R m}
    (hx : x ∈ HorizontalChordAlgebra.degree R m k) :
    L.glue (R := R) x ∈ unframedCircleGrading R k := by
  rw [degree_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl, rfl⟩ := hy
    rw [glue_prod]
    exact L.wordValue_mem u
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hy

/-- The gluing map on series of horizontal chord diagrams. -/
def glueSeries : gradedCompletion (HorizontalChordAlgebra.degree R m) →ₗ[R]
    UnframedCircleSeries R where
  toFun x := GradedCompletion.mk (fun k => L.glue (GradedCompletion.component k x))
    fun k => L.glue_mem (GradedCompletion.component_mem k x)
  map_add' x y := GradedCompletion.ext fun k => by simp
  map_smul' c x := GradedCompletion.ext fun k => by simp

omit [DecidableEq α] in
/-- The parts of a glued series are the glued parts. -/
@[simp] theorem component_glueSeries (x : gradedCompletion (HorizontalChordAlgebra.degree R m))
    (k : ℕ) : GradedCompletion.component k (L.glueSeries x) =
      L.glue (GradedCompletion.component k x) := by
  simp [glueSeries]

/-! ### Starting point and numbering -/

omit L [DecidableEq α] in
/-- Where the loop starts does not matter. -/
theorem wordValue_of_isRotated {L L' : StrandLoop m} (h : L.strands ~r L'.strands)
    (h' : L.isUp = L'.isUp) (u : List (Fin m × Fin m)) :
    L.wordValue (R := R) u = L'.wordValue u := by
  have he : L.endSign = L'.endSign := funext fun s => by simp only [endSign, h']
  have ho : ∀ (s : Fin m) (l : List (Fin u.length)), L.orient s l = L'.orient s l := fun s l => by
    simp only [orient, h']
  unfold wordValue labelledValue
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  · simp only [wordSign, he]
  · refine congrArg _ (ChordWord.classOf_congr_order fun c => ?_)
    rcases c with c | c
    · simp only [reading, ho]
      obtain ⟨j, hj⟩ := h
      show List.IsRotated _ _
      rw [← hj, List.rotate_eq_drop_append_take_mod, List.flatMap_append]
      refine List.IsRotated.trans ?_ List.isRotated_append
      rw [← List.flatMap_append, List.take_append_drop]
    · exact c.elim0

omit L [DecidableEq α] in
/-- Where the loop starts does not matter for the gluing map. -/
theorem glue_of_isRotated {L L' : StrandLoop m} (h : L.strands ~r L'.strands)
    (h' : L.isUp = L'.isUp) : (L.glue : HorizontalChordAlgebra R m →ₗ[R] _) = L'.glue := by
  refine LinearMap.ext fun x => ?_
  show L.freeGlue _ = L'.freeGlue _
  generalize Exists.choose _ = y
  have hy : y ∈ (⊤ : Submodule R _) := Submodule.mem_top
  rw [← span_range_prod_ι] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    rw [freeGlue_prod, freeGlue_prod, wordValue_of_isRotated h h']
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

omit L [DecidableEq α] in
/-- Where the loop starts does not matter for series. -/
theorem glueSeries_of_isRotated {L L' : StrandLoop m} (h : L.strands ~r L'.strands)
    (h' : L.isUp = L'.isUp)
    (x : gradedCompletion (HorizontalChordAlgebra.degree R m)) :
    L.glueSeries x = L'.glueSeries x :=
  GradedCompletion.ext fun k => by simp [glue_of_isRotated h h']

/-- The loop with the strands renumbered along a permutation. -/
def relabel (e : Equiv.Perm (Fin m)) : StrandLoop m where
  strands := L.strands.map e
  nodup := L.nodup.map e.injective
  mem i := List.mem_map.2 ⟨e.symm i, L.mem _, e.apply_symm_apply i⟩
  isUp := L.isUp ∘ e.symm

omit [DecidableEq α] in
/-- A renumbered loop on a renumbered word. -/
theorem wordValue_relabel (e : Equiv.Perm (Fin m)) (u : List (Fin m × Fin m)) :
    (L.relabel e).wordValue (R := R) (u.map fun p => (e p.1, e p.2)) = L.wordValue u := by
  have hsnd : (((label u).map fun x => (x.1, (e x.2.1, e x.2.2))).map Prod.snd) =
      u.map fun p => (e p.1, e p.2) := by
    rw [List.map_map]
    conv_rhs => rw [← map_snd_label u, List.map_map]
    rfl
  rw [← hsnd, ← (L.relabel e).labelledValue_eq _ (k := u.length) ?_ ?_ (Fintype.card_fin _)]
  · unfold wordValue labelledValue
    refine if_congr ?_ ?_ rfl
    · rw [List.forall_mem_map]
      simp only [ne_eq, e.injective.eq_iff]
    · congr 1
      · simp [wordSign, endSign, relabel, List.map_map, Function.comp_def]
      · refine congrArg _ (congrArg _ (funext fun _ => ?_))
        simp only [reading, relabel, List.flatMap_map, orient, Function.comp_apply,
          Equiv.symm_apply_apply]
        refine List.flatMap_congr fun s _ => ?_
        simp [ends, List.filter_map, Function.comp_def, e.injective.eq_iff]
  · rw [List.map_map, show Prod.fst ∘ (fun x : Fin u.length × (Fin m × Fin m) =>
      (x.1, (e x.2.1, e x.2.2))) = Prod.fst from rfl, map_fst_label]
    exact List.nodup_finRange _
  · intro q
    rw [List.map_map, show Prod.fst ∘ (fun x : Fin u.length × (Fin m × Fin m) =>
      (x.1, (e x.2.1, e x.2.2))) = Prod.fst from rfl, map_fst_label]
    exact List.mem_finRange q

omit [DecidableEq α] in
/-- A renumbered loop on renumbered horizontal chord diagrams. -/
theorem glue_relabel (e : Equiv.Perm (Fin m)) (x : HorizontalChordAlgebra R m) :
    (L.relabel e).glue (HorizontalChordAlgebra.strandMap (fun a => some (e.symm a)) x) =
      L.glue x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) x
  have hy : y ∈ (⊤ : Submodule R _) := Submodule.mem_top
  rw [← span_range_prod_ι] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    rw [map_list_prod (RingQuot.mkAlgHom R _), List.map_map,
      map_list_prod (HorizontalChordAlgebra.strandMap _), List.map_map]
    refine Eq.trans ?_ ((L.wordValue_relabel e u).trans (L.glue_prod u).symm)
    rw [← glue_prod]
    congr 2
    rw [List.map_map]
    exact List.map_congr_left fun p _ => HorizontalChordAlgebra.strandMap_symm_chord e p.1 p.2
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

omit [DecidableEq α] in
/-- A renumbered loop on renumbered series of horizontal chord diagrams. -/
theorem glueSeries_relabel (e : Equiv.Perm (Fin m))
    (x : gradedCompletion (HorizontalChordAlgebra.degree R m)) :
    (L.relabel e).glueSeries (HorizontalChordAlgebra.strandMapSeries
      (fun a => some (e.symm a)) x) = L.glueSeries x :=
  GradedCompletion.ext fun k => by
    simp [HorizontalChordAlgebra.strandMapSeries, GradedCompletion.component_map, glue_relabel]

end StrandLoop

end Canon.FiniteType

end
