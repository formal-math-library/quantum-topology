import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.PartialProducts
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnMoves
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.LiftSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series

/-!
# Folding and doubling joined strands

An element at the top may be folded over a cap of the joined strands, and one at the bottom over a
cup. Doubling the joined strand is joining the doubles of its pieces along two parallel lists.

## Main results

* `Canon.FiniteType.ChordSeries.join_mul_foldTurn`, `join_mul_foldCup`: folding.
* `Canon.FiniteType.ChordSeries.pullStrands_join`: doubling.
-/

noncomputable section

namespace Canon.FiniteType

attribute [local instance 2000] instBEqOfDecidableEq

variable {R : Type*} [CommRing R] {l m m' i j n : ℕ}

namespace Gluing

variable {q : Fin l → List (Fin m × Bool)} {α : Type*}

/-- The list of pieces that joins a piece run downwards and the following one run upwards, in the
place of the second. -/
def foldCup (a b : Fin m) (c : Fin m) : List (Fin m × Bool) :=
  foldTurn (a, false) (b, true) (Equiv.swap a b c)

/-- Folding at a cup uses every strand once. -/
theorem isGluing_foldCup {a b : Fin m} (h : a ≠ b) : IsGluing (foldCup a b) := fun r =>
  (Equiv.sum_comp (Equiv.swap a b) fun c =>
    ((foldTurn (a, false) (b, true) c).map Prod.fst).count r).trans
      (isGluing_foldTurn (s := (a, false)) (t := (b, true)) h r)

/-- A gluing runs each strand once, so in one direction. -/
theorem IsGluing.eq_of_fst_eq (hq : IsGluing q) {c d : Fin l} {x y : Fin m × Bool}
    (hx : x ∈ q c) (hy : y ∈ q d) (e : x.1 = y.1) : c = d ∧ x = y := by
  have hcd : c = d := hq.eq_of_mem (b := x.2) (b' := y.2) hx
    (show (x.1, y.2) ∈ q d from e ▸ hy)
  subst hcd
  exact ⟨rfl, List.inj_on_of_nodup_map (hq.nodup c) hx hy e⟩

/-- The sign depends only on the numbers of ends on downward pieces. -/
theorem glueSign_congr_down {β : Type*} (v : (Skeleton.strands m).Component → List α)
    (v' : (Skeleton.strands m).Component → List β)
    (h : ∀ c, ∀ x ∈ q c, x.2 = false → (v (.inr x.1)).length = (v' (.inr x.1)).length) :
    glueSign q v = glueSign q v' :=
  Finset.prod_congr rfl fun c _ => congrArg List.prod (List.map_congr_left fun x hx => by
    obtain ⟨x, _ | _⟩ := x
    · simp [h c _ hx rfl]
    · simp)

end Gluing

namespace FramedChordSpace

open Gluing ChordWord

variable {q : Fin l → List (Fin m × Bool)} {c : Fin l} {L₁ L₂ : List (Fin m × Bool)} {a b : Fin m}

/-- An element at the top may be folded over a cap. -/
theorem join_stack_foldTurn (hq : IsGluing q)
    (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂) (hab : a ≠ b)
    (x : FramedChordSpace R (Skeleton.strands m) i)
    (y : FramedChordSpace R (Skeleton.strands m) j) :
    join hq (stack (join (isGluing_foldTurn (s := (a, true)) (t := (b, false)) hab) x) y) =
      join hq (stack x y) := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set hf := isGluing_foldTurn (s := (a, true)) (t := (b, false)) hab
      set u' := joinWord (foldTurn (a, true) (b, false)) u.word with hu'
      have hc' : ∀ z, ∑ d, (u' d).count z = 2 := fun z =>
        (count_joinWord hf _ z).trans (u.count_eq_two z)
      rw [join_ofDiagram_mk, joinClass, ← classOf_word_fin w, ← classOf_word_fin u, map_zsmul,
        LinearMap.smul_apply,
        stack_classOf' (Fintype.card_fin i) (Fintype.card_fin j) hc' w.count_eq_two,
        stack_classOf' (Fintype.card_fin i) (Fintype.card_fin j) u.count_eq_two w.count_eq_two,
        map_zsmul]
      erw [join_classOf hq _ (by simp) (u.stack w).count_eq_two,
        join_classOf hq _ (by simp) ((⟨u', hc'⟩ : ChordWord _ (Fin i)).stack w).count_eq_two]
      simp only [joinClass, smul_smul]
      dsimp only [ChordWord.stack]
      have ha' : u' (.inr a) = u.word (.inr a) ++ (u.word (.inr b)).reverse := by
        simp [hu', joinWord, foldTurn, piece]
      have hb' : u' (.inr b) = [] := by simp [hu', joinWord, foldTurn, hab.symm]
      have hr' : ∀ r, r ≠ a → r ≠ b → u' (.inr r) = u.word (.inr r) := fun r h₁ h₂ => by
        simp [hu', joinWord, foldTurn, h₁, h₂, piece]
      let z : (Skeleton.strands m).Component → List (Fin i) := fun d =>
        if d = .inr b then u.word (.inr b) else []
      have hsf : glueSign (foldTurn (a, true) (b, false)) u.word =
          (-1) ^ (u.word (.inr b)).length := by
        rw [glueSign, Finset.prod_eq_single a]
        · simp [foldTurn]
        · intro r _ hr
          by_cases hrb : r = b <;> simp [foldTurn, hr, hrb, hab.symm]
        · simp
      have hz : glueSign q z = (-1) ^ (u.word (.inr b)).length := by
        rw [glueSign_pair hq (a := (a, true)) (b := (b, false)) (isRotated_of_eq_append h) z
          fun r _ hrb => by simp [z, hrb]]
        simp [z]
      have hdown : ∀ d, ∀ x ∈ q d, x.2 = false → x.1 ≠ a := fun d x hx hx2 e => by
        have := (hq.eq_of_fst_eq hx (y := (a, true)) (d := c) (by simp [h]) e).2
        simp [this] at hx2
      have hu : glueSign q u.word = glueSign q u' * glueSign q z := by
        rw [← glueSign_append]
        refine glueSign_congr_down _ _ fun d x hx hx2 => ?_
        by_cases hxb : x.1 = b
        · simp [hxb, hb', z]
        · simp [hr' x.1 (hdown d x hx hx2) hxb, z, hxb]
      refine congrArg₂ (· • ·) ?_ (congrArg _ (joinWord_turn hq h _ _ (fun r h₁ h₂ => ?_) ?_))
      · simp only [glueSign_append, glueSign_map, hsf, hu, hz]
        ring
      · simp [hr' r h₁ h₂]
      · simp [piece, ha', hb', List.map_reverse]
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | smul r u hu => simp only [map_smul, hu]
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | smul r u hu => simp only [map_smul, LinearMap.smul_apply, hu]

/-- An element at the bottom may be folded over a cup. -/
theorem join_stack_foldCup (hq : IsGluing q)
    (h : q c = L₁ ++ (a, false) :: (b, true) :: L₂) (hab : a ≠ b)
    (y : FramedChordSpace R (Skeleton.strands m) j)
    (x : FramedChordSpace R (Skeleton.strands m) i) :
    join hq (stack y (join (isGluing_foldCup hab) x)) = join hq (stack y x) := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set hf := isGluing_foldCup hab
      set u' := joinWord (foldCup a b) u.word with hu'
      have hc' : ∀ z, ∑ d, (u' d).count z = 2 := fun z =>
        (count_joinWord hf _ z).trans (u.count_eq_two z)
      rw [join_ofDiagram_mk, joinClass, ← classOf_word_fin w, ← classOf_word_fin u, map_zsmul,
        stack_classOf' (Fintype.card_fin j) (Fintype.card_fin i) w.count_eq_two hc',
        stack_classOf' (Fintype.card_fin j) (Fintype.card_fin i) w.count_eq_two u.count_eq_two,
        map_zsmul]
      erw [join_classOf hq _ (by simp) (w.stack u).count_eq_two,
        join_classOf hq _ (by simp) (w.stack ⟨u', hc'⟩).count_eq_two]
      simp only [joinClass, smul_smul]
      dsimp only [ChordWord.stack]
      have hb' : u' (.inr b) = (u.word (.inr a)).reverse ++ u.word (.inr b) := by
        simp [hu', joinWord, foldCup, foldTurn, piece]
      have ha' : u' (.inr a) = [] := by simp [hu', joinWord, foldCup, foldTurn, hab.symm]
      have hr' : ∀ r, r ≠ a → r ≠ b → u' (.inr r) = u.word (.inr r) := fun r h₁ h₂ => by
        simp [hu', joinWord, foldCup, foldTurn, Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂, piece]
      let z : (Skeleton.strands m).Component → List (Fin i) := fun d =>
        if d = .inr a then u.word (.inr a) else []
      have hsf : glueSign (foldCup a b) u.word = (-1) ^ (u.word (.inr a)).length := by
        rw [glueSign, Finset.prod_eq_single b]
        · simp [foldCup, foldTurn]
        · intro r _ hr
          by_cases hra : r = a
          · simp [foldCup, foldTurn, hra, hab.symm]
          · simp [foldCup, foldTurn, Equiv.swap_apply_of_ne_of_ne hra hr, hra, hr]
        · simp
      have hz : glueSign q z = (-1) ^ (u.word (.inr a)).length := by
        rw [glueSign_pair hq (a := (a, false)) (b := (b, true)) (isRotated_of_eq_append h) z
          fun r hra _ => by simp [z, hra]]
        simp [z]
      have hdown : ∀ d, ∀ x ∈ q d, x.2 = false → x.1 ≠ b := fun d x hx hx2 e => by
        have := (hq.eq_of_fst_eq hx (y := (b, true)) (d := c) (by simp [h]) e).2
        simp [this] at hx2
      have hu : glueSign q u.word = glueSign q u' * glueSign q z := by
        rw [← glueSign_append]
        refine glueSign_congr_down _ _ fun d x hx hx2 => ?_
        by_cases hxa : x.1 = a
        · simp [hxa, ha', z]
        · simp [hr' x.1 hxa (hdown d x hx hx2), z, hxa]
      refine congrArg₂ (· • ·) ?_ (congrArg _ (joinWord_turn hq h _ _ (fun r h₁ h₂ => ?_) ?_))
      · simp only [glueSign_append, glueSign_map, hsf, hu, hz]
        ring
      · simp [hr' r h₁ h₂]
      · simp [piece, ha', hb', List.map_reverse]
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | smul r u hu => simp only [map_smul, LinearMap.smul_apply, hu]
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul r u hu => simp only [map_smul, hu]

/-- Doubling a joined strand is joining the doubled pieces along two parallel lists. -/
theorem pullStrands_join {q : Fin 1 → List (Fin m × Bool)} (hq : IsGluing q)
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hf : ∀ s, κ s ≠ μ s ∧ ∀ x, f x = s ↔ x = κ s ∨ x = μ s)
    (hq₂ : IsGluing ![(q 0).map (Prod.map κ id), (q 0).map (Prod.map μ id)])
    (x : FramedChordSpace R (Skeleton.strands m) n) :
    pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (join hq x) = join hq₂ (pullStrands f x) := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    let V : ChordWord (Skeleton.strands 1) (Fin n) :=
      ⟨joinWord q w.word, fun a => (count_joinWord hq _ a).trans (w.count_eq_two a)⟩
    have hP : ((q 0).map Prod.fst).Nodup := hq.nodup 0
    have hall : ∀ s, s ∈ (q 0).map Prod.fst := fun s =>
      List.count_pos_iff.1 (by have := hq s; simp at this; omega)
    rw [join_ofDiagram_mk, joinClass, map_zsmul, show classOf R n (joinWord q w.word) =
      ofDiagram R (.mk V) from classOf_word_fin V, pullStrands_ofDiagram, pullStrands_ofDiagram,
      ChordDiagram.pullSum_mk, ChordDiagram.pullSum_mk, map_multiset_sum, Multiset.map_map]
    have hends : ChordWord.ends V.word =
        ((q 0).flatMap (piece w.word)).map fun a => ((0 : Fin 1), a) := by
      simp [ChordWord.ends, V, joinWord, List.finRange_succ]
    let G : List (Fin n) × List (Fin n) → FramedChordSpace R (Skeleton.strands 2) n := fun p =>
      classOf R n (Sum.elim (fun c => c.elim0) ![p.1, p.2] :
        (Skeleton.strands 2).Component → List (Fin n))
    have hL : ((ChordWord.lifts (fun _ : Fin 2 => (0 : Fin 1)) V.word).map (classOf R n)).sum =
        ((twoSplits ((q 0).flatMap (piece w.word))).map G).sum := by
      rw [ChordWord.lifts, hends, liftEnds_doubled (i := (0 : Fin 2)) (j := 1) (by decide)
        (fun x => by revert x; decide), Multiset.map_map, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => congrArg _ (funext fun d => ?_))
      revert d
      rw [Fin.forall_fin_two]
      constructor <;> simp
    rw [hL, ← map_liftEnds_ends w.word (q 0) hP (fun z _ => hf z.1)
      (fun s hs => absurd (hall s) hs), Multiset.map_map, ChordWord.lifts, Multiset.map_map,
      Multiset.smul_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun v hv => ?_)
    simp only [Function.comp_apply, G]
    rw [join_classOf hq₂ _ (Fintype.card_fin n) fun a => (count_lifts
      (Multiset.mem_map_of_mem _ hv) a).trans (w.count_eq_two a), joinClass]
    refine congrArg₂ (· • ·) ?_ (congrArg _ (funext fun d => ?_))
    · have hlen : ∀ s, (v (κ s)).length + (v (μ s)).length = (w.word (.inr s)).length := fun s => by
        have hfib : (Finset.univ.filter fun x => f x = s) = {κ s, μ s} := by
          ext x; simp [(hf s).2 x]
        have := sum_length_of_mem_liftEnds hv s
        rw [hfib, Finset.sum_pair (hf s).1, filter_ends] at this
        simpa using this
      rw [glueSign, glueSign, Fin.prod_univ_one, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.map_map, ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
      obtain ⟨s, _ | _⟩ := z <;> simp [← hlen, pow_add]
    · rcases d with d | d
      · exact d.elim0
      · revert d
        rw [Fin.forall_fin_two]
        constructor <;> simp [readLift, joinWord, List.flatMap_map, Prod.map]
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul r u hu => simp only [map_smul, hu]

end FramedChordSpace

namespace ChordSeries

open Gluing

variable {q : Fin l → List (Fin m × Bool)} {c : Fin l} {L₁ L₂ : List (Fin m × Bool)} {a b : Fin m}

/-- A series at the top may be folded over a cap. -/
theorem join_mul_foldTurn (hq : IsGluing q) (h : q c = L₁ ++ (a, true) :: (b, false) :: L₂)
    (hab : a ≠ b) (u Z : ChordSeries R m) :
    join hq (join (isGluing_foldTurn (s := (a, true)) (t := (b, false)) hab) u * Z) =
      join hq (u * Z) :=
  ChordSeries.ext fun n => by
    rw [component_join, component_join, component_mul_eq_sum, component_mul_eq_sum, map_sum,
      map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [FramedChordSpace.join_degreeCast, FramedChordSpace.join_degreeCast, component_join,
        FramedChordSpace.join_stack_foldTurn hq h hab]

/-- A series at the bottom may be folded over a cup. -/
theorem join_mul_foldCup (hq : IsGluing q) (h : q c = L₁ ++ (a, false) :: (b, true) :: L₂)
    (hab : a ≠ b) (Z u : ChordSeries R m) :
    join hq (Z * join (isGluing_foldCup hab) u) = join hq (Z * u) :=
  ChordSeries.ext fun n => by
    rw [component_join, component_join, component_mul_eq_sum, component_mul_eq_sum, map_sum,
      map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [FramedChordSpace.join_degreeCast, FramedChordSpace.join_degreeCast, component_join,
        FramedChordSpace.join_stack_foldCup hq h hab]

/-- Doubling a joined strand is joining the doubled pieces along two parallel lists. -/
theorem pullStrands_join {q : Fin 1 → List (Fin m × Bool)} (hq : IsGluing q)
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hf : ∀ s, κ s ≠ μ s ∧ ∀ x, f x = s ↔ x = κ s ∨ x = μ s)
    (hq₂ : IsGluing ![(q 0).map (Prod.map κ id), (q 0).map (Prod.map μ id)])
    (x : ChordSeries R m) :
    pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (join hq x) = join hq₂ (pullStrands f x) :=
  ChordSeries.ext fun n => by
    simp only [component_join, component_pullStrands, FramedChordSpace.pullStrands_join hq hf hq₂]

end ChordSeries

end Canon.FiniteType

end
