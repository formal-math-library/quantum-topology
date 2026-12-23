import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Partial
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CircleSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute

/-!
# Beads on the strands of a gluing

A diagram on one strand, stacked above or below a diagram on all of them, glues to the connected
sum of its own circle with the circle through that strand. So under gluing series on one strand
are beads: they commute with everything and act on the component of their strand.

## Main results

* `Canon.FiniteType.FramedChordSpace.glue_strand_stack`, `glue_stack_strand`
* `Canon.FiniteType.ChordSeries.glue_component_strand_mul`, `glue_component_strand_comm`
* `Canon.FiniteType.ChordSeries.glueCircle_single_join`, `glueCircle_single_mul`
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

attribute [local instance 2000] instBEqOfDecidableEq

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Type*} [CommRing R]
  {m k n i j : ℕ} {p : Fin k → List (Fin m × Bool)} {c : Fin k} {y : Fin m × Bool}
  {Q : List (Fin m × Bool)}

namespace Gluing

/-- One strand, run through upwards or downwards. -/
def single (b : Bool) : Fin 1 → List (Fin 1 × Bool) := fun _ => [(0, b)]

/-- One strand is a gluing. -/
theorem isGluing_single (b : Bool) : IsGluing (single b) := fun s => by
  fin_cases s; cases b <;> decide

/-- The pieces of a gluing other than a given one are on other strands. -/
theorem IsGluing.fst_ne_of_cons (hp : IsGluing p) (hc : p c ~r y :: Q) :
    (∀ z ∈ Q, z.1 ≠ y.1) ∧ ∀ d, d ≠ c → ∀ z ∈ p d, z.1 ≠ y.1 := by
  have hnd : ((y :: Q).map Prod.fst).Nodup := (hc.perm.map Prod.fst).nodup_iff.1 (hp.nodup c)
  rw [List.map_cons, List.nodup_cons] at hnd
  refine ⟨fun z hz h => hnd.1 (h ▸ List.mem_map_of_mem hz), fun d hd z hz h => ?_⟩
  have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hz)
  have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst)
    (hc.mem_iff.2 (List.mem_cons_self (a := y) (l := Q))))
  have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count y.1)
    (Finset.subset_univ {d, c})
  rw [Finset.sum_pair hd, hp] at h3
  rw [h] at h1
  omega

omit [DecidableEq α] [DecidableEq β] in
/-- The sign of words on one strand. -/
theorem glueSign_single_strand (hp : IsGluing p) (hc : p c ~r y :: Q)
    (v : (Skeleton.strands m).Component → List α) (hv : ∀ s, s ≠ y.1 → v (.inr s) = []) :
    glueSign p v = if y.2 then 1 else (-1) ^ (v (.inr y.1)).length := by
  obtain ⟨hQ, hd⟩ := hp.fst_ne_of_cons hc
  have one : ∀ z : Fin m × Bool, z.1 ≠ y.1 →
      (if z.2 then (1 : ℤ) else (-1) ^ (v (.inr z.1)).length) = 1 := fun z hz => by
    simp [hv _ hz]
  rw [glueSign, Finset.prod_eq_single c (fun d _ hdc => List.prod_eq_one fun u hu => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
      exact one z (hd d hdc z hz)) (fun h => absurd (Finset.mem_univ c) h),
    (hc.perm.map _).prod_eq]
  simp only [List.map_cons, List.prod_cons]
  rw [List.prod_eq_one (l := Q.map _) fun u hu => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
    exact one z (hQ z hz), mul_one]

omit [DecidableEq α] [DecidableEq β] in
/-- Words added at either end of one strand make a block on its circle. -/
theorem exists_sameOrder_splice_strand (hp : IsGluing p) (hc : p c ~r y :: Q)
    (v : (Skeleton.strands m).Component → List α) (B : List β)
    (V : (Skeleton.strands m).Component → List (α ⊕ β))
    (hV : ∀ s, s ≠ y.1 → V (.inr s) = (v (.inr s)).map .inl)
    (hy : piece V y = (piece v y).map .inl ++ B.map .inr ∨
      piece V y = B.map .inr ++ (piece v y).map .inl) :
    ∃ W : (Skeleton.circles k).Component → List α,
      (∀ d, (Skeleton.circles k).SameOrder d (W d) (glueWord p v d)) ∧
        ∀ d, (Skeleton.circles k).SameOrder d (glueWord p V d)
          (spliceWord (X := Skeleton.circles k) (.inl c) W B d) := by
  obtain ⟨hQ, hd⟩ := hp.fst_ne_of_cons hc
  have other : ∀ z : Fin m × Bool, z.1 ≠ y.1 → piece V z = (piece v z).map .inl := fun z hz => by
    simp only [piece, hV _ hz]
    split_ifs <;> simp
  have hQV : Q.flatMap (piece V) = (Q.flatMap (piece v)).map .inl := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun z hz => other z (hQ z hz)
  obtain ⟨A, hA, hA'⟩ : ∃ A, A ~r piece v y ++ Q.flatMap (piece v) ∧
      A.map Sum.inl ++ B.map Sum.inr ~r piece V y ++ Q.flatMap (piece V) := by
    rcases hy with h | h
    · refine ⟨Q.flatMap (piece v) ++ piece v y, List.isRotated_append, ?_⟩
      rw [h, hQV, List.map_append, List.append_assoc]
      exact List.isRotated_append
    · refine ⟨piece v y ++ Q.flatMap (piece v), .refl _, ?_⟩
      rw [h, hQV, List.map_append, List.append_assoc (B.map Sum.inr)]
      exact List.isRotated_append
  refine ⟨Function.update (glueWord p v) (.inl c) A, fun d => ?_, fun d => ?_⟩
  · rcases d with d | d
    swap; · exact d.elim0
    by_cases hdc : d = c
    · subst hdc
      rw [Function.update_self]
      exact hA.trans (isRotated_flatMap hc (piece v)).symm
    · rw [Function.update_of_ne (by simpa using hdc)]
  · rcases d with d | d
    swap; · exact d.elim0
    by_cases hdc : d = c
    · subst hdc
      show glueWord p V (.inl d) ~r _
      rw [spliceWord, if_pos rfl, Function.update_self]
      refine (isRotated_flatMap hc _).trans ?_
      rw [List.flatMap_cons]
      exact hA'.symm
    · show glueWord p V (.inl d) ~r _
      rw [spliceWord, if_neg (by simpa using hdc), Function.update_of_ne (by simpa using hdc)]
      refine ⟨0, (List.rotate_zero _).trans ?_⟩
      simp only [glueWord, Sum.elim_inl, List.map_flatMap, List.map_nil, List.append_nil]
      exact List.flatMap_congr fun z hz => other z (hd d hdc z hz)

end Gluing

namespace FramedChordSpace

open Gluing

/-- The class of words with a block added on one strand. -/
theorem glueClass_strandBlock (hp : IsGluing p) (hc : p c ~r y :: Q)
    (u : ChordWord (Skeleton.strands m) (Fin j)) (w : ChordWord (Skeleton.strands 1) (Fin i))
    (V : (Skeleton.strands m).Component → List (Fin j ⊕ Fin i))
    (hV : ∀ s, s ≠ y.1 → V (.inr s) = (u.word (.inr s)).map .inl)
    (hVy : V (.inr y.1) = (u.word (.inr y.1)).map .inl ++ (w.word (.inr 0)).map .inr ∨
      V (.inr y.1) = (w.word (.inr 0)).map .inr ++ (u.word (.inr y.1)).map .inl)
    (hn : j + i = n) :
    glueClass R n p V = connectSumAt (.inl c) hn (glueClass R j p u.word)
      (glueClass R i (single y.2) w.word) := by
  set B := piece w.word ((0, y.2) : Fin 1 × Bool) with hBdef
  have hB : glueWord (single y.2) w.word (.inl 0) = B := by simp [glueWord, single, hBdef]
  have hy : piece V y = (piece u.word y).map .inl ++ B.map .inr ∨
      piece V y = B.map .inr ++ (piece u.word y).map .inl := by
    obtain ⟨s, _ | _⟩ := y <;> rcases hVy with h | h <;> simp [piece, hBdef, h]
  obtain ⟨W, hW, hWV⟩ := exists_sameOrder_splice_strand hp hc u.word B V hV hy
  have hu : ∀ a, ∑ d, (glueWord p u.word d).count a = 2 := fun a => by
    rw [count_glueWord hp, u.count_eq_two]
  have hb : ∀ a, B.count a = 2 := fun a => by
    have h := (count_glueWord (isGluing_single y.2) w.word a).trans (w.count_eq_two a)
    rw [← hB]
    simpa [Fintype.sum_sum_type] using h
  have hsign : glueSign p V = glueSign p u.word * glueSign (single y.2) w.word := by
    rw [glueSign_single_strand (isGluing_single y.2) (c := 0) (.refl _) w.word
      fun s hs => absurd (Subsingleton.elim s 0) hs]
    let z : (Skeleton.strands m).Component → List (Fin i) :=
      Sum.elim (fun e => e.elim0) fun s => if s = y.1 then w.word (.inr 0) else []
    have hlen : ∀ s, (V (.inr s)).length =
        (u.word (.inr s)).length + (z (.inr s)).length := fun s => by
      by_cases hs : s = y.1
      · subst hs
        rcases hVy with h | h <;> simp [z, h, add_comm]
      · simp [z, hs, hV s hs]
    have hz := glueSign_single_strand hp hc z fun s hs => by simp [z, hs]
    simp only [z, Sum.elim_inr, if_true] at hz
    rw [← hz]
    simp only [glueSign, hlen, ← Finset.prod_mul_distrib, ← List.prod_map_mul]
    refine Finset.prod_congr rfl fun d _ => congrArg _ (List.map_congr_left fun x _ => ?_)
    split_ifs <;> simp [z, pow_add]
  simp only [glueClass, map_zsmul, LinearMap.smul_apply, smul_smul, hsign]
  refine congrArg₂ (· • ·) (mul_comm _ _) ?_
  rw [classOf_congr_order hWV,
    classOf_splice_sameOrder _ (by simpa using hn) (fun a => (Finset.sum_congr rfl fun d _ =>
      (hW d).perm.count_eq a).trans (hu a)) hb hW,
    classOf_word_fin ⟨glueWord p u.word, hu⟩,
    classOf_word_fin ⟨glueWord (single y.2) w.word, fun a =>
      (count_glueWord (isGluing_single y.2) w.word a).trans (w.count_eq_two a)⟩,
    connectSumAt_mk]
  show _ = classOf R n (spliceWord _ _ (glueWord (single y.2) w.word (.inl 0)))
  rw [hB]

variable {ι : Fin 1 ↪ Fin m}

/-- A diagram on one strand above another glues to the connected sum. -/
theorem glue_strand_stack (hp : IsGluing p) {b : Bool} (hc : p c ~r (ι 0, b) :: Q)
    (z : FramedChordSpace R (Skeleton.strands 1) i)
    (x : FramedChordSpace R (Skeleton.strands m) j) :
    glue hp (stack (extendStrands ι z) x) =
      connectSumAt (.inl c) (add_comm j i) (glue hp x) (glue (isGluing_single b) z) := by
  induction x using induction_on with
  | diagram D =>
    induction z using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set V : (Skeleton.strands m).Component → List (Fin i ⊕ Fin j) :=
        fun d => (u.word d).map .inr ++ ((w.extendStrands ι).word d).map .inl with hVdef
      have hV : ∀ a, ∑ d, (V d).count a = 2 := ((w.extendStrands ι).stack u).count_eq_two
      rw [extendStrands_ofDiagram, ChordDiagram.extendStrands_mk, ← classOf_word_fin,
        ← classOf_word_fin u, stack_classOf (w.extendStrands ι).count_eq_two u.count_eq_two,
        glue_classOf hp V (by simp) hV, ← glueClass_map (Equiv.sumComm (Fin i) (Fin j)) V,
        classOf_word_fin, glue_ofDiagram_mk, glue_ofDiagram_mk]
      refine glueClass_strandBlock hp hc u w _ (fun s hs => ?_) (Or.inl ?_) _
      · simp [hVdef, ChordWord.extendStrands, extendWord, Function.comp_def,
          Function.extend_apply' _ _ _ fun ⟨t, ht⟩ =>
            hs ((Subsingleton.elim t (0 : Fin 1)) ▸ ht.symm)]
      · simp [hVdef, ChordWord.extendStrands, extendWord, Function.comp_def,
          ι.injective.extend_apply]
    | zero => simp
    | add a e ha he => simp only [map_add, LinearMap.add_apply, ha, he]
    | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | zero => simp
  | add a e ha he => simp only [map_add, LinearMap.add_apply, ha, he]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- A diagram on one strand below another glues to the connected sum. -/
theorem glue_stack_strand (hp : IsGluing p) {b : Bool} (hc : p c ~r (ι 0, b) :: Q)
    (x : FramedChordSpace R (Skeleton.strands m) j)
    (z : FramedChordSpace R (Skeleton.strands 1) i) :
    glue hp (stack x (extendStrands ι z)) =
      connectSumAt (.inl c) rfl (glue hp x) (glue (isGluing_single b) z) := by
  induction x using induction_on with
  | diagram D =>
    induction z using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set V : (Skeleton.strands m).Component → List (Fin j ⊕ Fin i) :=
        fun d => ((w.extendStrands ι).word d).map .inr ++ (u.word d).map .inl with hVdef
      have hV : ∀ a, ∑ d, (V d).count a = 2 := (u.stack (w.extendStrands ι)).count_eq_two
      rw [extendStrands_ofDiagram, ChordDiagram.extendStrands_mk, ← classOf_word_fin u,
        ← classOf_word_fin, stack_classOf u.count_eq_two (w.extendStrands ι).count_eq_two,
        glue_classOf hp V (by simp) hV, classOf_word_fin, glue_ofDiagram_mk, glue_ofDiagram_mk]
      refine glueClass_strandBlock hp hc u w _ (fun s hs => ?_) (Or.inr ?_) _
      · simp [hVdef, ChordWord.extendStrands, extendWord,
          Function.extend_apply' _ _ _ fun ⟨t, ht⟩ =>
            hs ((Subsingleton.elim t (0 : Fin 1)) ▸ ht.symm)]
      · simp [hVdef, ChordWord.extendStrands, extendWord, ι.injective.extend_apply]
    | zero => simp
    | add a e ha he => simp only [map_add, ha, he]
    | smul r a ha => simp only [map_smul, ha]
  | zero => simp
  | add a e ha he => simp only [map_add, LinearMap.add_apply, ha, he]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end FramedChordSpace

namespace ChordSeries

open Gluing FramedChordSpace

variable {ι : Fin 1 ↪ Fin m} {b : Bool}

/-- A series on one strand below another glues to a bead on the circle of its strand. -/
theorem glue_component_mul_strand (hp : IsGluing p) (hc : p c ~r (ι 0, b) :: Q)
    (z : ChordSeries R 1) (x : ChordSeries R m) (n : ℕ) :
    glue hp (component R m n (x * extendStrands ι z)) =
      CircleChordSeries.connectSumAt (.inl c) (glueCircle (isGluing_single b) z)
        (fun e => glue hp (component R m e x)) n := by
  rw [component_mul_eq_sum, map_sum, CircleChordSeries.connectSumAt]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [glue_degreeCast, component_extendStrands, glue_stack_strand hp hc, degreeCast_connectSumAt]
  simp [CircleChordSeries.component, gradedComponent_glueCircle,
    ← lof_component, ChordSum.glueCircle_lof]

/-- A series on one strand above another glues to a bead on the circle of its strand. -/
theorem glue_component_strand_mul (hp : IsGluing p) (hc : p c ~r (ι 0, b) :: Q)
    (z : ChordSeries R 1) (x : ChordSeries R m) (n : ℕ) :
    glue hp (component R m n (extendStrands ι z * x)) =
      CircleChordSeries.connectSumAt (.inl c) (glueCircle (isGluing_single b) z)
        (fun e => glue hp (component R m e x)) n := by
  rw [← glue_component_mul_strand hp hc, component_mul_eq_sum, component_mul_eq_sum, map_sum,
    map_sum]
  refine Finset.sum_bij (fun q _ => ⟨q.1.swap, Finset.mem_antidiagonal.2
      ((add_comm _ _).trans (Finset.mem_antidiagonal.1 q.2))⟩)
    (fun q _ => Finset.mem_attach _ _) (fun q _ q' _ h => ?_)
    (fun q _ => ⟨⟨q.1.swap, Finset.mem_antidiagonal.2
      ((add_comm _ _).trans (Finset.mem_antidiagonal.1 q.2))⟩, Finset.mem_attach _ _, ?_⟩)
    fun q _ => ?_
  · exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))
  · exact Subtype.ext q.1.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, glue_degreeCast, component_extendStrands]
    rw [glue_strand_stack hp hc, glue_stack_strand hp hc, degreeCast_connectSumAt,
      degreeCast_connectSumAt]

/-- Under gluing a series on one strand is central. -/
theorem glue_component_strand_comm (hp : IsGluing p) (hc : p c ~r (ι 0, b) :: Q)
    (z : ChordSeries R 1) (x : ChordSeries R m) (n : ℕ) :
    glue hp (component R m n (extendStrands ι z * x)) =
      glue hp (component R m n (x * extendStrands ι z)) := by
  rw [glue_component_strand_mul hp hc, glue_component_mul_strand hp hc]

/-- Pieces joined into one strand and closed glue along the pieces. -/
theorem glueCircle_single_join {q : Fin 1 → List (Fin m × Bool)} (hq : IsGluing q)
    (x : ChordSeries R m) :
    glueCircle (isGluing_single true) (join hq x) = glueCircle hq x :=
  CircleChordSeries.ext fun n => by
    rw [component_glueCircle, component_join, glue_join, component_glueCircle]
    exact glue_eq_of_forall_isRotated _ hq
      (fun d => by simp [Gluing.comp, single, substPieces, Subsingleton.elim d 0]; exact .refl _) _

/-- Closing a strand turns products into products. -/
theorem glueCircle_single_mul (z z' : ChordSeries R 1) :
    glueCircle (isGluing_single true) (z' * z) =
      glueCircle (isGluing_single true) z' * glueCircle (isGluing_single true) z := by
  refine CircleChordSeries.ext fun n => ?_
  rw [component_glueCircle]
  conv_lhs => rw [← extendStrands_refl z]
  rw [glue_component_mul_strand (isGluing_single true) (c := 0) (b := true) (Q := []) (.refl _),
    CircleChordSeries.connectSumAt_circle]
  rfl

end ChordSeries

end Canon.FiniteType
