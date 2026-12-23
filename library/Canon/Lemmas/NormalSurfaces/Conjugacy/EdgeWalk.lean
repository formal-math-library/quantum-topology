/-
The label walk of the image of an edge under an encoded piecewise linear homeomorphism.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Real.Basic

/-!
# The walk of an edge image

A piecewise linear homeomorphism of the space of a finite complex is given by two lists of
rational points with one list of simplices.  The numbers of the first points that lie on the edge
from the label `v` to the label `w`, taken in the order of that edge, are carried to a sequence of
the second points; replacing each of these by a label of its support gives the walk of the image
of the edge.  All this is primitive recursive in the data.

* `NormalSurfaces.Conjugacy.edgeNumbers`: the numbers of the points used on an edge, in order.
* `NormalSurfaces.Conjugacy.edgeWalk`: the labels of their partners.
* `NormalSurfaces.Conjugacy.primrec_edgeWalk`: the walk is primitive recursive.
-/

namespace NormalSurfaces.Conjugacy

/-- The numerators `a` give a point of the edge between the labels `v` and `w`. -/
def OnEdge (v w : ℕ) (a : List ℕ) : Prop :=
  ∀ i < a.length, i = v ∨ i = w ∨ a.getD i 0 = 0

instance (v w : ℕ) (a : List ℕ) : Decidable (OnEdge v w a) :=
  inferInstanceAs (Decidable (∀ i < a.length, _))

/-- Among the members of `C`, how many have a smaller `w`-coordinate than the point `j`. -/
def edgeRank (P : List (List ℕ)) (w : ℕ) (C : List ℕ) (j : ℕ) : ℕ :=
  (C.filter fun k => (P.getD k []).getD w 0 * (P.getD j []).sum <
    (P.getD j []).getD w 0 * (P.getD k []).sum).length

/-- The numbers of the points of `P` used by `L` that lie on the edge from `v` to `w`. -/
def edgeCandidates (P L : List (List ℕ)) (v w : ℕ) : List ℕ :=
  (List.range P.length).filter fun j => (∃ l ∈ L, j ∈ l) ∧ OnEdge v w (P.getD j [])

/-- These numbers in the order of the edge from `v` to `w`. -/
def edgeNumbers (P L : List (List ℕ)) (v w : ℕ) : List ℕ :=
  (List.range (edgeCandidates P L v w).length).flatMap fun r =>
    (edgeCandidates P L v w).filter fun j => edgeRank P w (edgeCandidates P L v w) j = r

/-- The least label in the support of the numerators `a`. -/
def supportLabel (a : List ℕ) : ℕ :=
  a.findIdx fun x => decide (x ≠ 0)

/-- The walk of labels of the image of the edge from `v` to `w` under the data `e = (P, Q, L)`. -/
def edgeWalk (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) (v w : ℕ) : List ℕ :=
  (edgeNumbers e.1 e.2.2 v w).map fun j => supportLabel (e.2.1.getD j [])

section Order

variable {P L : List (List ℕ)} {v w : ℕ}

theorem mem_edgeCandidates {j : ℕ} : j ∈ edgeCandidates P L v w ↔
    j < P.length ∧ (∃ l ∈ L, j ∈ l) ∧ OnEdge v w (P.getD j []) := by
  simp [edgeCandidates]

theorem mem_edgeNumbers {j : ℕ} : j ∈ edgeNumbers P L v w ↔ j ∈ edgeCandidates P L v w := by
  simp only [edgeNumbers, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, ?_, h, rfl⟩⟩
  exact List.length_filter_lt_length_iff_exists.2 ⟨j, h, by simp⟩

/-- If different candidates have different `w`-coordinates, `edgeNumbers` lists them by
increasing coordinate. -/
theorem pairwise_edgeNumbers (hpos : ∀ j ∈ edgeCandidates P L v w, (P.getD j []).sum ≠ 0)
    (hinj : ∀ i ∈ edgeCandidates P L v w, ∀ j ∈ edgeCandidates P L v w,
      ((P.getD i []).getD w 0 : ℝ) / (P.getD i []).sum =
        ((P.getD j []).getD w 0 : ℝ) / (P.getD j []).sum → i = j) :
    (edgeNumbers P L v w).Pairwise fun i j => ((P.getD i []).getD w 0 : ℝ) / (P.getD i []).sum <
      ((P.getD j []).getD w 0 : ℝ) / (P.getD j []).sum := by
  set C := edgeCandidates P L v w with hC
  let t : ℕ → ℝ := fun j => ((P.getD j []).getD w 0 : ℝ) / (P.getD j []).sum
  have hlt : ∀ i ∈ C, ∀ j ∈ C, (P.getD i []).getD w 0 * (P.getD j []).sum <
      (P.getD j []).getD w 0 * (P.getD i []).sum ↔ t i < t j := fun i hi j hj => by
    have hi' : (0 : ℝ) < (P.getD i []).sum := by exact_mod_cast Nat.pos_of_ne_zero (hpos i hi)
    have hj' : (0 : ℝ) < (P.getD j []).sum := by exact_mod_cast Nat.pos_of_ne_zero (hpos j hj)
    rw [div_lt_div_iff₀ hi' hj']
    exact_mod_cast Iff.rfl
  have hrank : ∀ i ∈ C, ∀ j ∈ C, t i < t j → edgeRank P w C i < edgeRank P w C j :=
    fun i hi j hj h => by
      have hnd : C.Nodup := (List.nodup_range).filter _
      simp only [edgeRank]
      rw [← List.toFinset_card_of_nodup (hnd.filter _),
        ← List.toFinset_card_of_nodup (hnd.filter _)]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩)
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk ⊢
        exact ⟨hk.1, (hlt k hk.1 j hj).2 (((hlt k hk.1 i hi).1 hk.2).trans h)⟩
      · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hi, (hlt i hi j hj).2 h⟩
      · simp
  have hcross : ∀ i ∈ C, ∀ j ∈ C, edgeRank P w C i ≤ edgeRank P w C j → i ≠ j → t i < t j :=
    fun i hi j hj h hne => by
      rcases lt_trichotomy (t i) (t j) with h' | h' | h'
      · exact h'
      · exact absurd (hinj i hi j hj h') hne
      · exact absurd h (hrank j hj i hi h').not_ge
  refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, ?_⟩
  · refine List.Nodup.pairwise_of_forall_ne ((List.nodup_range).filter _ |>.filter _) ?_
    intro i hi j hj hne
    simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    exact hcross i hi.1 j hj.1 (hi.2.trans hj.2.symm).le hne
  · refine List.pairwise_lt_range.imp fun {r r'} hr i hi j hj => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    refine hcross i hi.1 j hj.1 ((hi.2.trans_lt hr).trans_eq hj.2.symm).le ?_
    rintro rfl
    exact hr.ne (hi.2.symm.trans hj.2)

end Order

section Primrec

open Primrec

private theorem primrec_getD {α β : Type*} [Primcodable α] [Primcodable β] {d : β}
    {l : α → List β} {k : α → ℕ} (hl : Primrec l) (hk : Primrec k) :
    Primrec fun a => (l a).getD (k a) d :=
  (list_getD d).comp hl hk

private theorem primrec_sum {α : Type*} [Primcodable α] {l : α → List ℕ} (hl : Primrec l) :
    Primrec fun a => (l a).sum :=
  (list_foldr hl (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun a => by induction l a <;> simp_all

private theorem primrecPred_onEdge {α : Type*} [Primcodable α] {v w : α → ℕ} {a : α → List ℕ}
    (hv : Primrec v) (hw : Primrec w) (ha : Primrec a) :
    PrimrecPred fun x => OnEdge (v x) (w x) (a x) := by
  have h : PrimrecRel fun (i : ℕ) (x : α) => i = v x ∨ i = w x ∨ (a x).getD i 0 = 0 :=
    (Primrec.eq.comp Primrec.fst (hv.comp Primrec.snd)).or
      ((Primrec.eq.comp Primrec.fst (hw.comp Primrec.snd)).or
        (Primrec.eq.comp (primrec_getD (ha.comp Primrec.snd) Primrec.fst) (Primrec.const 0)))
  exact ((PrimrecRel.forall_mem_list h).comp (list_range.comp (list_length.comp ha))
    Primrec.id).of_eq fun x => by simp [OnEdge]

theorem primrec_edgeCandidates : Primrec fun d : (List (List ℕ) × List (List ℕ)) × ℕ × ℕ =>
    edgeCandidates d.1.1 d.1.2 d.2.1 d.2.2 := by
  let D := (List (List ℕ) × List (List ℕ)) × ℕ × ℕ
  have h : PrimrecRel fun (j : ℕ) (d : D) =>
      (∃ l ∈ d.1.2, j ∈ l) ∧ OnEdge d.2.1 d.2.2 (d.1.1.getD j []) := by
    have hm : PrimrecRel fun (l : List ℕ) (p : ℕ × D) => p.1 ∈ l :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)).of_eq fun p => by simp
    exact ((PrimrecRel.exists_mem_list hm).comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) Primrec.id).and
      (primrecPred_onEdge (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (primrec_getD (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst))
  classical
  exact ((h.listFilter).comp (list_range.comp (list_length.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.id).of_eq fun d => List.filter_congr fun j _ => by simp

theorem primrec_edgeNumbers : Primrec fun d : (List (List ℕ) × List (List ℕ)) × ℕ × ℕ =>
    edgeNumbers d.1.1 d.1.2 d.2.1 d.2.2 := by
  classical
  let D := (List (List ℕ) × List (List ℕ)) × ℕ × ℕ
  have hC : Primrec fun d : D => edgeCandidates d.1.1 d.1.2 d.2.1 d.2.2 := primrec_edgeCandidates
  have hbefore : PrimrecRel fun (k : ℕ) (p : ℕ × D) =>
      (p.2.1.1.getD k []).getD p.2.2.2 0 * (p.2.1.1.getD p.1 []).sum <
        (p.2.1.1.getD p.1 []).getD p.2.2.2 0 * (p.2.1.1.getD k []).sum := by
    have hP : Primrec fun q : ℕ × ℕ × D => q.2.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hw : Primrec fun q : ℕ × ℕ × D => q.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hk := primrec_getD (d := ([] : List ℕ)) hP Primrec.fst
    have hj := primrec_getD (d := ([] : List ℕ)) hP (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (primrec_getD hk hw) (primrec_sum hj))
      (Primrec.nat_mul.comp (primrec_getD hj hw) (primrec_sum hk))
  have hrank : Primrec₂ fun (j : ℕ) (d : D) =>
      edgeRank d.1.1 d.2.2 (edgeCandidates d.1.1 d.1.2 d.2.1 d.2.2) j :=
    (list_length.comp ((hbefore.listFilter).comp (hC.comp Primrec.snd) Primrec.id)).of_eq
      fun p => congrArg List.length (List.filter_congr fun k _ => by simp)
  have hgroup : PrimrecRel fun (j : ℕ) (p : D × ℕ) =>
      edgeRank p.1.1.1 p.1.2.2 (edgeCandidates p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) j = p.2 :=
    Primrec.eq.comp (hrank.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (list_flatMap (list_range.comp (list_length.comp hC))
    ((hgroup.listFilter).comp (hC.comp Primrec.fst) Primrec.id).to₂).of_eq fun d =>
      congrArg (List.flatMap · _) (funext fun r => List.filter_congr fun j _ => by simp)

/-- The walk of an edge image is primitive recursive. -/
theorem primrec_edgeWalk :
    Primrec fun d : (List (List ℕ) × List (List ℕ) × List (List ℕ)) × ℕ × ℕ =>
      edgeWalk d.1 d.2.1 d.2.2 := by
  let E := (List (List ℕ) × List (List ℕ) × List (List ℕ)) × ℕ × ℕ
  have hd : Primrec fun d : E => ((d.1.1, d.1.2.2), d.2) :=
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
      Primrec.snd
  have hn := primrec_edgeNumbers.comp hd
  refine list_map hn ?_
  exact list_findIdx (primrec_getD (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
    Primrec.fst))) Primrec.snd) (PrimrecPred.not (Primrec.eq.comp Primrec.snd
    (Primrec.const 0))).decide.to₂

end Primrec

end NormalSurfaces.Conjugacy
