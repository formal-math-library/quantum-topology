import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueMap
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Deletion
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Turn
import Mathlib.Algebra.DualNumber

/-!
# Horizontal chords glued along a loop

Horizontal chords glued along a loop with their framing lift the values of the loop, and deleting
a chord from them is a derivation of the horizontal word. Hence it kills every glued group-like
series without linear term.

## Main results

* `Canon.FiniteType.ChordSum.glueUnframed_toChordAlgebra`: gluing agrees with the loop.
* `Canon.FiniteType.ChordSeries.glueUnframed_toChordSeries`: the same for series.
* `Canon.FiniteType.ChordSum.chordDeletion_glueCircle_eq_zero`: the deletion of a chord.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks StrandLoop HorizontalChordAlgebra
open scoped TensorProduct

variable {R : Type*} [CommRing R] {m : ℕ} {α : Type*}

namespace StrandLoop

/-- The gluing of a loop: its strands in order, with their directions. -/
def path (L : StrandLoop m) : Fin 1 → List (Fin m × Bool) :=
  fun _ => L.strands.map fun s => (s, L.isUp s)

theorem isGluing_path (L : StrandLoop m) : IsGluing L.path := fun s => by
  rw [Fin.sum_univ_one, path, List.map_map]
  exact (congrArg (List.count s) (List.map_id _)).trans
    (List.count_eq_one_of_mem L.nodup (L.mem s))

/-- The upward words on the strands of a word of chords read from the top. -/
def strandsWord (u : List (α × (Fin m × Fin m))) : (Skeleton.strands m).Component → List α :=
  Sum.elim (fun c => c.elim0) fun s => (ends u s).reverse

theorem flatMap_piece_strandsWord (L : StrandLoop m) (u : List (α × (Fin m × Fin m))) :
    (L.path 0).flatMap (piece (strandsWord u)) = L.reading u := by
  rw [path, List.flatMap_map, reading]
  refine List.flatMap_congr fun s _ => ?_
  unfold piece orient
  cases L.isUp s <;> simp [strandsWord]

/-- The sign of the glued word is the sign of the loop. -/
theorem glueSign_strandsWord (L : StrandLoop m) (u : List (α × (Fin m × Fin m)))
    (hd : ∀ x ∈ u, x.2.1 ≠ x.2.2) :
    glueSign L.path (strandsWord u) = L.wordSign (u.map Prod.snd) := by
  rw [glueSign_circle, path, List.map_map, ← List.prod_toFinset _ L.nodup]
  rw [Finset.eq_univ_of_forall fun s => List.mem_toFinset.2 (L.mem s)]
  simp only [Function.comp_apply, strandsWord, Sum.elim_inr, List.length_reverse]
  induction u with
  | nil => simp [ends, wordSign]
  | cons e u ih =>
    obtain ⟨he, hu⟩ := List.forall_mem_cons.1 hd
    have key : ∀ s, (if L.isUp s then (1 : ℤ) else (-1) ^ (ends (e :: u) s).length) =
        ((if s = e.2.1 then -L.endSign s else 1) * (if s = e.2.2 then -L.endSign s else 1)) *
          if L.isUp s then 1 else (-1) ^ (ends u s).length := fun s => by
      rcases eq_or_ne s e.2.1 with rfl | h1
      · cases h : L.isUp e.2.1 <;> simp [ends_cons, endSign, h, he, pow_succ']
      · by_cases h2 : s = e.2.2
        · cases h : L.isUp s <;> simp [ends_cons, endSign, h, h1, h2.symm, pow_succ']
        · simp [ends_cons, h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.prod_congr rfl fun s _ => key s, Finset.prod_mul_distrib, ih hu,
      Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [wordSign]

end StrandLoop

namespace ChordSum

open FramedChordSpace ChordWord

variable [DecidableEq α]

/-- Horizontal chords with any names as a diagram on the strands. -/
theorem toChordAlgebra_chordWordProd (v : List (α × (Fin m × Fin m))) (J : Finset α)
    (hnd : (v.map Prod.fst).Nodup) (hJ : ∀ a, a ∈ J ↔ a ∈ v.map Prod.fst)
    (hd : ∀ x ∈ v, x.2.1 ≠ x.2.2) :
    toChordAlgebra (chordWordProd R (v.map Prod.snd)) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) J.card
        (classOf R J.card fun c => subList J (strandsWord v c)) := by
  have hcount : ∀ (v : List (α × (Fin m × Fin m))) (J : Finset α), (v.map Prod.fst).Nodup →
      (∀ a, a ∈ J ↔ a ∈ v.map Prod.fst) → (∀ x ∈ v, x.2.1 ≠ x.2.2) → ∀ a : {a // a ∈ J},
      ∑ c, @List.count _ instBEqOfDecidableEq a (subList J (strandsWord v c)) = 2 := by
    intro v J hnd hJ hd a
    simp only [count_subList, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, strandsWord, Sum.elim_inr, List.count_reverse]
    rw [StrandLoop.sum_count_ends hd, List.count_eq_one_of_mem hnd ((hJ a).1 a.2)]
  induction v generalizing J with
  | nil =>
    obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by simpa using (hJ a).1 ha
    rw [List.map_nil, chordWordProd, List.map_nil, List.prod_nil, map_one]
    simp only [Finset.card_empty]
    let e : {a // a ∈ (∅ : Finset α)} ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
    rw [classOf_congr e (w' := (ChordWord.empty (Skeleton.strands m)).word) fun c => .of_eq (by
      rcases c with c | c
      · exact c.elim0
      · simp [strandsWord, StrandLoop.ends, ChordWord.empty]), classOf_word_fin]
    rfl
  | cons x v ih =>
    obtain ⟨a, e⟩ := x
    obtain ⟨he, hd'⟩ := List.forall_mem_cons.1 hd
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha : a ∈ J := (hJ a).2 (by simp)
    have hJ' : ∀ b, b ∈ J.erase a ↔ b ∈ v.map Prod.fst := fun b => by
      rw [Finset.mem_erase, hJ, List.map_cons, List.mem_cons]
      exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨fun e => hnd.1 (e ▸ h), .inr h⟩⟩
    rw [List.map_cons, chordWordProd, List.map_cons, List.prod_cons, map_mul, ← chordWordProd,
      toChordAlgebra_chord he, ih _ hnd.2 hJ' hd']
    refine (DirectSum.of_mul_of _ _).trans ?_
    show DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (1 + (J.erase a).card)
      (FramedChordSpace.stack _ _) = _
    rw [stack_classOf' (Fintype.card_fin 1) (Fintype.card_coe _)
      (singleChord e.1 e.2).count_eq_two (hcount v _ hnd.2 hJ' hd')]
    have hcard : 1 + (J.erase a).card = J.card := by
      rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega
    have hlof : ∀ (k : ℕ), k = J.card → ∀ w : (Skeleton.strands m).Component → List {a // a ∈ J},
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k w) =
          DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) J.card (classOf R J.card w) := by
      rintro k rfl w; rfl
    let g : Fin 1 ⊕ {b // b ∈ J.erase a} → {b // b ∈ J} :=
      Sum.elim (fun _ => ⟨a, ha⟩) fun b => ⟨b, Finset.mem_of_mem_erase b.2⟩
    have hg : Function.Bijective g := by
      refine ⟨?_, fun b => ?_⟩
      · rintro (i | i) (j | j) h
        · rw [Subsingleton.elim i j]
        · exact absurd (congrArg Subtype.val h).symm (Finset.ne_of_mem_erase j.2)
        · exact absurd (congrArg Subtype.val h) (Finset.ne_of_mem_erase i.2)
        · exact congrArg _ (Subtype.ext (congrArg Subtype.val h :))
      · rcases eq_or_ne b.1 a with h | h
        · exact ⟨.inl 0, Subtype.ext h.symm⟩
        · exact ⟨.inr ⟨b, Finset.mem_erase.2 ⟨h, b.2⟩⟩, rfl⟩
    refine Eq.trans (congrArg _ (classOf_congr (Equiv.ofBijective g hg)
      (w' := fun c => subList J (strandsWord ((a, e) :: v) c)) fun c => .of_eq ?_)) (hlof _ hcard _)
    rcases c with c | s
    · exact c.elim0
    have hsub : ∀ r : List α, a ∉ r →
        (subList (J.erase a) r).map (g ∘ Sum.inr) = subList J r := fun r hr => by
      induction r with
      | nil => rfl
      | cons y r ihr =>
        simp only [List.mem_cons, not_or] at hr
        by_cases hy : y ∈ J
        · rw [subList_cons_of_mem (Finset.mem_erase.2 ⟨Ne.symm hr.1, hy⟩),
            subList_cons_of_mem hy, List.map_cons, ihr hr.2]
          rfl
        · rw [subList_cons_of_notMem fun h => hy (Finset.mem_of_mem_erase h),
            subList_cons_of_notMem hy, ihr hr.2]
    have hr : a ∉ (StrandLoop.ends v s).reverse := fun h => hnd.1 (mem_ends (List.mem_reverse.1 h))
    simp only [strandsWord, Sum.elim_inr, ends_cons, List.reverse_append, subList_append,
      List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (hsub _ hr) ?_
    by_cases h1 : s = e.1
    · subst h1
      simp [singleChord, he, subList_cons_of_mem ha, g]
    · by_cases h2 : s = e.2
      · subst h2
        simp [singleChord, he.symm, he, subList_cons_of_mem ha, g]
      · simp [singleChord, h1, h2, Ne.symm h1, Ne.symm h2]

/-- Products of chords inside a set of strands are zero or diagrams with all ends in the set. -/
theorem exists_word_of_inside {S : Finset (Fin m)} {u : List (Fin m × Fin m)}
    (hu : ∀ e ∈ u, e.1 ∈ S ∧ e.2 ∈ S) :
    toChordAlgebra (chordWordProd R u) = 0 ∨ ∃ (i : ℕ) (w : ChordWord (Skeleton.strands m) (Fin i)),
      (∀ c, w.word (.inr c) ≠ [] → c ∈ S) ∧ toChordAlgebra (chordWordProd R u) =
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) i (classOf R i w.word) := by
  by_cases hd : ∀ e ∈ u, e.1 ≠ e.2
  · have hmem : ∀ x ∈ label u, x.2 ∈ u := fun x hx => by
      have := List.mem_map_of_mem (f := Prod.snd) hx
      rwa [map_snd_label] at this
    have hd' : ∀ x ∈ label u, x.2.1 ≠ x.2.2 := fun x hx => hd _ (hmem x hx)
    have hnd : ((label u).map Prod.fst).Nodup := by
      rw [map_fst_label]; exact List.nodup_finRange _
    refine .inr ⟨u.length, ⟨strandsWord (label u), fun a => ?_⟩, fun c hc => ?_, ?_⟩
    · simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        strandsWord, Sum.elim_inr, List.count_reverse]
      rw [StrandLoop.sum_count_ends hd',
        List.count_eq_one_of_mem hnd (by simp [map_fst_label])]
    · by_contra hcS
      refine hc (List.reverse_eq_nil_iff.2 (List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2
        fun x hx => ?_)))
      have h := hu _ (hmem x hx)
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun e => hcS (e ▸ h.1), fun e => hcS (e ▸ h.2)⟩
    · conv_lhs => rw [← map_snd_label u]
      rw [toChordAlgebra_chordWordProd _ Finset.univ hnd (fun a => by simp [map_fst_label]) hd']
      have hlof : ∀ (k : ℕ), k = u.length →
          ∀ w : (Skeleton.strands m).Component → List (Fin u.length),
          DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k w) =
            DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) u.length
              (classOf R u.length w) := by
        rintro k rfl w; rfl
      refine Eq.trans (congrArg _ (classOf_congr (Equiv.subtypeUnivEquiv Finset.mem_univ)
        fun c => .of_eq ?_)) (hlof _ (by simp) _)
      exact (map_subtype_subList _ _).trans (by simp)
  · obtain ⟨e, he, h⟩ := not_forall₂.1 hd
    obtain ⟨A, B, rfl⟩ := List.append_of_mem he
    exact .inl (by rw [chordWordProd, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, of_not_not h, chord_self, zero_mul, mul_zero, map_zero])

/-- Horizontal chords glued along a loop, with their framing. -/
theorem glueCircle_chordWordProd (L : StrandLoop m) (v : List (α × (Fin m × Fin m)))
    (J : Finset α) (hnd : (v.map Prod.fst).Nodup) (hJ : ∀ a, a ∈ J ↔ a ∈ v.map Prod.fst)
    (hd : ∀ x ∈ v, x.2.1 ≠ x.2.2) :
    glueCircle L.isGluing_path (toChordAlgebra (chordWordProd R (v.map Prod.snd))) =
      L.wordSign (v.map Prod.snd) • subElem R (L.reading v) J := by
  let W : (Skeleton.strands m).Component → List {a // a ∈ J} :=
    fun c => subList J (strandsWord v c)
  have hlen : ∀ s, (W (.inr s)).length = (strandsWord v (.inr s)).length := fun s => by
    rw [← List.length_map (f := Subtype.val), map_subtype_subList, List.filter_eq_self.2]
    intro a ha
    simpa [strandsWord] using (hJ a).2 (mem_ends (List.mem_reverse.1 ha))
  have hsign : glueSign L.path W = L.wordSign (v.map Prod.snd) := by
    rw [← glueSign_strandsWord L v hd, glueSign_circle, glueSign_circle]
    simp only [hlen]
  have hpiece : ∀ z, piece W z = subList J (piece (strandsWord v) z) := fun z => by
    simp only [piece, W]; split_ifs
    · rfl
    · exact (List.filterMap_reverse).symm
  rw [toChordAlgebra_chordWordProd v J hnd hJ hd, glueCircle_lof,
    glue_classOf L.isGluing_path W (Fintype.card_coe J) fun a => ?_, glueClass_circle,
    map_zsmul, hsign, subElem]
  · refine congrArg _ (congrArg _ (congrArg _ (funext fun _ => ?_)))
    rw [← flatMap_piece_strandsWord]
    generalize L.path 0 = l
    induction l with
    | nil => rfl
    | cons z l ihl => rw [List.flatMap_cons, List.flatMap_cons, subList_append, hpiece, ihl]
  · simp only [W, count_subList, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, strandsWord, Sum.elim_inr, List.count_reverse]
    rw [StrandLoop.sum_count_ends hd, List.count_eq_one_of_mem hnd ((hJ a).1 a.2)]

/-- Gluing horizontal chords agrees with the loop. -/
theorem glueUnframed_toChordAlgebra (L : StrandLoop m) (x : HorizontalChordAlgebra R m) :
    glueUnframed L.isGluing_path (toChordAlgebra x) = L.glue x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R m) x
  have hy : y ∈ (⊤ : Submodule R _) := Submodule.mem_top
  rw [← span_range_prod_ι] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    have hu : RingQuot.mkAlgHom R (InfinitesimalBraidRel R m) (u.map (FreeAlgebra.ι R)).prod =
        chordWordProd R u := by
      rw [map_list_prod, List.map_map]; rfl
    rw [hu, chordWordProd, glue_prod, ← chordWordProd, wordValue, labelledValue]
    by_cases hd : ∀ x ∈ label u, x.2.1 ≠ x.2.2
    · rw [if_pos hd, glueUnframed, LinearMap.comp_apply]
      conv_lhs => rw [← map_snd_label u]
      rw [glueCircle_chordWordProd L _ Finset.univ (by rw [map_fst_label]; exact List.nodup_finRange _)
          (fun a => by simp [map_fst_label]) hd,
        map_zsmul, subElem_univ (n := u.length) (Fintype.card_fin _), CircleChordSum.unframe_lof]
    · rw [if_neg hd]
      obtain ⟨x, hx, he⟩ := not_forall₂.1 hd
      obtain ⟨A, B, hu'⟩ := List.append_of_mem
        ((map_snd_label u) ▸ List.mem_map_of_mem (f := Prod.snd) hx)
      rw [hu', chordWordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        of_not_not he, chord_self, zero_mul, mul_zero, map_zero, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The deletion of a chord kills a glued group-like series without linear term, in every
order. -/
theorem chordDeletion_glueCircle_eq_zero (L : StrandLoop m) {X : Type*} [Fintype X]
    (f : X → Fin m × Fin m) (hf : ∀ x, (f x).1 ≠ (f x).2) {a : FreeSeries R X}
    (ha : FreeSeries.IsGroupLike a) (h1 : GradedCompletion.component 1 a = 0) (n : ℕ) :
    CircleChordSum.chordDeletion (glueCircle L.isGluing_path (toChordAlgebra
      (FreeAlgebra.lift R (fun x => chord (R := R) (f x).1 (f x).2) (GradedCompletion.component n a)))) =
      0 := by
  classical
  let σ : X → R := fun x => ((L.endSign (f x).1 * L.endSign (f x).2 : ℤ) : R)
  let c : FreeAlgebra R X →ₐ[R] DualNumber R :=
    FreeAlgebra.lift R fun x => σ x • DualNumber.eps
  let Δ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⊗[R] FreeAlgebra R X := FreeSeries.freeCoproduct
  let P : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
    (Algebra.TensorProduct.rid R R (FreeAlgebra R X)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R _) ((TrivSqZeroExt.fstHom R R R).comp c))
  let S : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
    (TensorProduct.rid R _).toLinearMap ∘ₗ
      (TrivSqZeroExt.sndHom R R ∘ₗ c.toLinearMap).lTensor _
  let ev : FreeAlgebra R X →ₐ[R] HorizontalChordAlgebra R m :=
    FreeAlgebra.lift R fun x => chord (f x).1 (f x).2
  let G : HorizontalChordAlgebra R m →ₗ[R] CircleChordSum R :=
    glueCircle L.isGluing_path ∘ₗ toChordAlgebra.toLinearMap
  have hP : ∀ y, P (Δ y) = y := fun y => AlgHom.congr_fun (show P.comp Δ = AlgHom.id R _ from
    FreeAlgebra.hom_ext (funext fun x => by simp [P, Δ, c, FreeSeries.freeCoproduct])) y
  have hS : ∀ x y, S (Δ (FreeAlgebra.ι R x * y)) =
      σ x • y + FreeAlgebra.ι R x * S (Δ y) := fun x y => by
    conv_rhs => arg 1; rw [← hP y]
    rw [map_mul, show Δ (FreeAlgebra.ι R x) = FreeAlgebra.ι R x ⊗ₜ 1 + 1 ⊗ₜ FreeAlgebra.ι R x
      by simp [Δ, FreeSeries.freeCoproduct]]
    generalize Δ y = t
    induction t with
    | zero => simp
    | tmul b d => simp [S, P, c, add_mul, TrivSqZeroExt.snd_mul, smul_smul, add_comm]
    | add p q hp hq => simp only [mul_add, map_add, smul_add, hp, hq]; abel
  have hzero : S (Δ (GradedCompletion.component n a)) = 0 := by
    simp only [Δ, ha.2 n, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hq : (c (GradedCompletion.component p.2 a)).snd = 0 := by
      generalize p.2 = q
      match q with
      | 0 => rw [ha.1, map_one]; rfl
      | 1 => rw [h1, map_zero]; rfl
      | k + 2 =>
        rw [FreeSeries.component_eq_sum, map_sum]
        refine (TrivSqZeroExt.sndHom R R).congr_arg ?_ |>.trans (map_zero _)
        refine Finset.sum_eq_zero fun g _ => ?_
        simp [c, FreeSeries.wordProd, List.ofFn_succ, ← mul_assoc,
          DualNumber.eps_mul_eps]
    simp [S, hq]
  have key : ∀ v : List (Fin n × X), (v.map Prod.fst).Nodup →
      ev (S (Δ (FreeSeries.wordProd (v.map Prod.snd)))) = (v.map fun z => σ z.2 • chordWordProd R
        ((v.filter fun y => y.1 ≠ z.1).map fun y => f y.2)).sum := by
    intro v hv
    induction v with
    | nil => simp [S, Δ, FreeSeries.wordProd, Algebra.TensorProduct.one_def]
    | cons x v ih =>
      rw [List.map_cons, List.nodup_cons] at hv
      have hne : ∀ y ∈ v, y.1 ≠ x.1 := fun y hy e => hv.1 (e ▸ List.mem_map_of_mem hy)
      have hw : ev (FreeSeries.wordProd (v.map Prod.snd)) =
          chordWordProd R (v.map fun y => f y.2) := by
        simp [ev, FreeSeries.wordProd, chordWordProd, map_list_prod, Function.comp_def]
      rw [List.map_cons, FreeSeries.wordProd, List.map_cons, List.prod_cons,
        ← FreeSeries.wordProd, hS, map_add, map_smul, map_mul, ih hv.2, hw, List.map_cons,
        List.sum_cons, ← List.sum_map_mul_left]
      refine congrArg₂ (· + ·) ?_ (congrArg List.sum (List.map_congr_left fun z hz => ?_))
      · rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2 (by simpa using hne)]
      · rw [List.filter_cons_of_pos (by simpa using Ne.symm (hne z hz)), mul_smul_comm]
        simp [ev, chordWordProd]
  have hsign : ∀ (v : List (Fin n × X)) (z : Fin n × X), (v.map Prod.fst).Nodup → z ∈ v →
      L.endSign (f z.2).1 * L.endSign (f z.2).2 * L.wordSign ((v.filter fun y => y.1 ≠ z.1).map
        fun y => f y.2) = L.wordSign (v.map fun y => f y.2) := fun v z hv hz => by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hz
    simp only [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
      List.mem_append, not_or] at hv
    obtain ⟨⟨hA, hB⟩, -⟩ := hv
    rw [List.filter_append, List.filter_cons_of_neg (by simp),
      List.filter_eq_self.2 (fun y hy =>
        decide_eq_true (p := y.1 ≠ z.1) fun e => hA (e ▸ List.mem_map_of_mem hy)),
      List.filter_eq_self.2 (fun y hy =>
        decide_eq_true (p := y.1 ≠ z.1) fun e => hB (e ▸ List.mem_map_of_mem hy))]
    simp [wordSign]; ring
  suffices h : ∀ g : Fin n → X,
      CircleChordSum.chordDeletion (G (ev (FreeSeries.wordProd (List.ofFn g)))) =
        G (ev (S (Δ (FreeSeries.wordProd (List.ofFn g))))) by
    show CircleChordSum.chordDeletion (G (ev _)) = 0
    refine Eq.trans ?_ ((congrArg (fun y => G (ev y)) hzero).trans (by simp))
    simp only [FreeSeries.component_eq_sum, map_sum, map_smul, h]
  intro g
  let v : List (Fin n × X) := List.ofFn fun i => (i, g i)
  let u : List (Fin n × (Fin m × Fin m)) := v.map fun y => (y.1, f y.2)
  have hv : v.map Prod.fst = List.finRange n := List.map_ofFn.trans rfl
  have hv' : v.map Prod.snd = List.ofFn g := by simp [v, List.map_ofFn, Function.comp_def]
  have hu : u.map Prod.snd = v.map fun y => f y.2 := by simp [u, Function.comp_def]
  have hud : ∀ x ∈ u, x.2.1 ≠ x.2.2 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact hf y.2
  have hword : ev (FreeSeries.wordProd (List.ofFn g)) = chordWordProd R (u.map Prod.snd) := by
    rw [← hv', hu]
    simp [ev, FreeSeries.wordProd, chordWordProd, map_list_prod, Function.comp_def]
  have hun : u.map Prod.fst = List.finRange n := by rw [← hv]; simp [u, Function.comp_def]
  rw [hword, ← hv', key v (hv ▸ List.nodup_finRange n)]
  simp only [G, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [glueCircle_chordWordProd L u Finset.univ (hun ▸ List.nodup_finRange n)
      (fun b => by simp [hun]) hud, map_zsmul,
    CircleChordSum.chordDeletion_subElem_univ _ fun b => ?_, deletionSum, hu,
    map_list_sum, map_list_sum, List.map_map, List.map_map, Finset.smul_sum,
    ← List.sum_ofFn]
  · refine congrArg List.sum (Eq.trans (congrArg List.ofFn (funext fun i => ?_))
      List.map_ofFn.symm)
    simp only [Function.comp_apply, map_smul]
    let v' := v.filter fun y => y.1 ≠ i
    let u' : List (Fin n × (Fin m × Fin m)) := v'.map fun y => (y.1, f y.2)
    have hu' : u'.map Prod.snd = v'.map fun y => f y.2 := by simp [u', Function.comp_def]
    have hmem : (i, g i) ∈ v := List.mem_ofFn.2 ⟨i, rfl⟩
    rw [show ((v.filter fun y => y.1 ≠ (i, g i).1).map fun y => f y.2) = u'.map Prod.snd from
      hu'.symm, glueCircle_chordWordProd L u' (Finset.univ.erase i) ?_ ?_ ?_,
      ← hsign v (i, g i) (hv ▸ List.nodup_finRange n) hmem, Int.cast_smul_eq_zsmul R,
      smul_smul, hu']
    · refine congrArg _ (congrArg _ (congrArg _ (funext fun _ => ?_)))
      rw [reading, reading]
      generalize L.strands = l
      induction l with
      | nil => rfl
      | cons s l ihl =>
        rw [List.flatMap_cons, List.flatMap_cons, subList_append, subList_append, ihl]
        refine congrArg (· ++ _) ?_
        have hf' : ∀ r : List (Fin n), subList (Finset.univ.erase i) r =
            subList (Finset.univ.erase i) (r.filter fun b => b ≠ i) := fun r => by
          induction r with
          | nil => rfl
          | cons b r ihr =>
            by_cases hb : b = i
            · rw [subList_cons_of_notMem (by simp [hb]), List.filter_cons_of_neg (by simp [hb]),
                ihr]
            · rw [subList_cons_of_mem (by simp [hb]), List.filter_cons_of_pos (by simp [hb]),
                subList_cons_of_mem (by simp [hb]), ihr]
        rw [hf' (L.orient s (StrandLoop.ends u s))]
        refine congrArg _ ?_
        unfold orient
        cases L.isUp s <;>
          simp [StrandLoop.ends, u, u', v', List.filter_map, List.filter_filter, List.filter_reverse,
            Function.comp_def, Bool.and_comm]
    · refine List.Nodup.sublist ?_ (hv ▸ List.nodup_finRange n)
      simpa [u', Function.comp_def] using (List.filter_sublist).map Prod.fst
    · intro b
      simp [u', v', v, List.mem_ofFn]
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact hf y.2
  · rw [reading, count_flatMap_orient, sum_count_ends hud,
      List.count_eq_one_of_mem (hun ▸ List.nodup_finRange n) (by simp [hun])]

end ChordSum

namespace ChordSeries

/-- Gluing a horizontal series agrees with the loop. -/
theorem glueUnframed_toChordSeries (L : StrandLoop m)
    (x : gradedCompletion (degree R m)) :
    glueUnframed L.isGluing_path (toChordSeries x) = L.glueSeries x :=
  GradedCompletion.ext fun n => by
    rw [gradedComponent_glueUnframed, toChordSeries, GradedCompletion.component_map,
      component_glueSeries, ChordSum.glueUnframed_toChordAlgebra]

end ChordSeries

end Canon.FiniteType
