/-
Colourings of a graph summed with a weight that glues.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Abel

/-!
# Counting the colourings of a graph

A weight `N` on multisets of labels glues when `∑ j, N (j ::ₘ A) * N (j† ::ₘ B) = N (A + B)`.
For a graph with external labels at its vertices, the sum over the labellings of the edges of the
product of the weights at the vertices is then the weight of all external labels in the genus of
the graph: every edge between two vertices can be contracted and every loop adds one to the genus.

## Main definitions

* `SkeinStructure.GraphBasis.genusWeight`: the weight in a genus.
* `SkeinStructure.GraphBasis.graphCount`: the sum over the labellings of the edges.

## Main results

* `SkeinStructure.GraphBasis.graphCount_eq_genusWeight`: the count of a connected graph.
-/

open Finset

namespace SkeinStructure.GraphBasis

variable {ι : Type*} [Fintype ι] (dual : ι → ι) (N : Multiset ι → ℕ)

/-- The weight of a multiset of labels in genus `g`: `g` pairs of dual labels are summed over. -/
def genusWeight : ℕ → Multiset ι → ℕ
  | 0, A => N A
  | g + 1, A => ∑ j, genusWeight g (j ::ₘ dual j ::ₘ A)

/-- The multiset of labels at the vertex `v` of the edges of a graph: an edge labelled `j` gives
`j` at its source and the dual of `j` at its target. -/
def edgeLabels {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V) (c : E → ι) (v : V) :
    Multiset ι :=
  ∑ e, ((if src e = v then {c e} else 0) + if tgt e = v then {dual (c e)} else 0)

/-- The sum over the labellings of the edges of the product of the weights at the vertices. -/
def graphCount {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (ext : V → Multiset ι) : ℕ :=
  ∑ c : E → ι, ∏ v, N (ext v + edgeLabels dual src tgt c v)

/-- A graph is connected when every set of vertices other than the empty and the whole set is
left by some edge. -/
def IsConnectedGraph {V E : Type*} (src tgt : E → V) : Prop :=
  ∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ e, ¬(src e ∈ S ↔ tgt e ∈ S)

variable {dual N}

/-- A graph with one vertex has the weight of the genus that is its number of loops. -/
theorem graphCount_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (v₀ : V) : ∀ {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E], Fintype.card E = n →
      ∀ (src tgt : E → V) (ext : V → Multiset ι),
        graphCount dual N src tgt ext = genusWeight dual N n (ext v₀)
  | 0, E, _, _, hE, src, tgt, ext => by
    have : IsEmpty E := Fintype.card_eq_zero_iff.1 hE
    rw [graphCount, Fintype.sum_unique, Fintype.prod_subsingleton _ v₀]
    simp [edgeLabels, genusWeight]
  | n + 1, E, _, _, hE, src, tgt, ext => by
    obtain ⟨e₀⟩ : Nonempty E := Fintype.card_pos_iff.1 (by omega)
    have hcard : Fintype.card {e // e ≠ e₀} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE, Nat.add_sub_cancel]
    rw [graphCount, ← (Equiv.piSplitAt e₀ fun _ => ι).symm.sum_comp, Fintype.sum_prod_type,
      genusWeight]
    refine sum_congr rfl fun j _ => ?_
    rw [← graphCount_of_subsingleton v₀ hcard (fun e => src e.1) (fun e => tgt e.1)
      (fun _ => j ::ₘ dual j ::ₘ ext v₀), graphCount]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.prod_subsingleton _ v₀, Fintype.prod_subsingleton _ v₀, edgeLabels, edgeLabels,
      ← Fintype.sum_subtype_add_sum_subtype (· ≠ e₀), Fintype.sum_eq_single
        (⟨e₀, fun h => h rfl⟩ : {e // ¬e ≠ e₀}) fun e h => absurd (Subtype.ext (not_not.1 e.2)) h]
    simp only [Subsingleton.elim _ v₀, if_true, Equiv.piSplitAt_symm_apply, dite_true]
    rw [show (j ::ₘ dual j ::ₘ ext v₀) = {j} + ({dual j} + ext v₀) by
      rw [Multiset.singleton_add, Multiset.singleton_add]]
    rw [Finset.sum_congr rfl fun (e : {e // e ≠ e₀}) _ => by rw [dif_neg e.2]]
    congr 1
    simp only [Subtype.coe_eta]
    abel

/-- **Contraction of an edge between two vertices.** -/
theorem graphCount_contract {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hglue : ∀ A B, ∑ j, N (j ::ₘ A) * N (dual j ::ₘ B) = N (A + B)) (src tgt : E → V)
    (ext : V → Multiset ι) (e₀ : E) (h : src e₀ ≠ tgt e₀) :
    graphCount dual N src tgt ext =
      graphCount dual N
        (fun e : {e // e ≠ e₀} => (if hv : src e.1 = tgt e₀ then ⟨src e₀, h⟩ else ⟨src e.1, hv⟩ :
          {v // v ≠ tgt e₀}))
        (fun e => if hv : tgt e.1 = tgt e₀ then ⟨src e₀, h⟩ else ⟨tgt e.1, hv⟩)
        (fun v => ext v.1 + if v.1 = src e₀ then ext (tgt e₀) else 0) := by
  rw [graphCount, ← (Equiv.piSplitAt e₀ fun _ => ι).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm, graphCount]
  refine sum_congr rfl fun c _ => ?_
  let L : V → Multiset ι := fun v => ext v + ∑ e : {e // e ≠ e₀},
    ((if src e.1 = v then {c e} else 0) + if tgt e.1 = v then {dual (c e)} else 0)
  have hL : ∀ (j : ι) (v : V), ext v + edgeLabels dual src tgt
      ((Equiv.piSplitAt e₀ fun _ => ι).symm (j, c)) v =
      L v + ((if src e₀ = v then {j} else 0) + if tgt e₀ = v then {dual j} else 0) := fun j v => by
    rw [edgeLabels, ← Fintype.sum_subtype_add_sum_subtype (· ≠ e₀), Fintype.sum_eq_single
      (⟨e₀, fun h => h rfl⟩ : {e // ¬e ≠ e₀}) fun e h => absurd (Subtype.ext (not_not.1 e.2)) h]
    simp only [Equiv.piSplitAt_symm_apply, dite_true, L]
    rw [Finset.sum_congr rfl fun (e : {e // e ≠ e₀}) _ => by rw [dif_neg e.2], add_assoc]
  simp only [hL]
  let a : {v // v ≠ tgt e₀} := ⟨src e₀, h⟩
  have hrest : ∀ j : ι, ∏ v, N (L v + ((if src e₀ = v then {j} else 0) +
      if tgt e₀ = v then {dual j} else 0)) = N (dual j ::ₘ L (tgt e₀)) *
      (N (j ::ₘ L (src e₀)) * ∏ v ∈ univ.erase a, N (L v.1)) := fun j => by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (tgt e₀), ← mul_prod_erase univ _ (mem_univ a)]
    congr 1
    · rw [if_neg h, if_pos rfl, zero_add, add_comm, Multiset.singleton_add]
    congr 1
    · simp only [a]
      rw [if_neg h.symm, if_pos trivial, add_zero, add_comm, Multiset.singleton_add]
    · refine prod_congr rfl fun v hv => ?_
      rw [if_neg fun hv' => (Finset.ne_of_mem_erase hv) (Subtype.ext hv'.symm),
        if_neg fun hv' => v.2 hv'.symm, add_zero, add_zero]
  simp only [hrest]
  rw [← mul_prod_erase univ _ (mem_univ a)]
  simp only [mul_left_comm (N (dual _ ::ₘ L (tgt e₀)))]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, hglue]
  have hM : ∀ v : {v // v ≠ tgt e₀}, ext v.1 + (if v.1 = src e₀ then ext (tgt e₀) else 0) +
      edgeLabels dual (fun e : {e // e ≠ e₀} =>
          if hv : src e.1 = tgt e₀ then a else ⟨src e.1, hv⟩)
        (fun e => if hv : tgt e.1 = tgt e₀ then a else ⟨tgt e.1, hv⟩) c v =
      L v.1 + if v = a then L (tgt e₀) else 0 := fun v => by
    have key : ∀ (w : V) (m : Multiset ι),
        (if (if hw : w = tgt e₀ then a else ⟨w, hw⟩ : {v // v ≠ tgt e₀}) = v then m else 0) =
          (if w = v.1 then m else 0) + if v = a then (if w = tgt e₀ then m else 0) else 0 := by
      intro w m
      by_cases hw : w = tgt e₀
      · subst hw
        simp [v.2.symm, eq_comm]
      · simp [hw, Subtype.ext_iff]
    by_cases hv : v = a
    · subst hv
      simp only [edgeLabels, key, L, a, if_true]
      simp only [Finset.sum_add_distrib]
      abel
    · have hv' : v.1 ≠ src e₀ := fun h' => hv (Subtype.ext h')
      simp only [edgeLabels, key, L, hv, hv', if_false, add_zero]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun v hv => ?_)
  · rw [hM, if_pos rfl]
  · rw [hM, if_neg (Finset.ne_of_mem_erase hv), add_zero]

/-- **The count of a connected graph.**  Over a weight that glues, the sum over the labellings of
the edges is the weight of all external labels in the genus `g = |E| - |V| + 1`. -/
theorem graphCount_eq_genusWeight
    (hglue : ∀ A B, ∑ j, N (j ::ₘ A) * N (dual j ::ₘ B) = N (A + B)) :
    ∀ {n : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E],
      Fintype.card V = n + 1 → ∀ (src tgt : E → V) (ext : V → Multiset ι),
        IsConnectedGraph src tgt → ∀ {g : ℕ}, Fintype.card E = g + n →
          graphCount dual N src tgt ext = genusWeight dual N g (∑ v, ext v)
  | 0, V, E, _, _, _, _, hV, src, tgt, ext, _, g, hE => by
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hV.le
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_subsingleton _ v₀]
    exact graphCount_of_subsingleton v₀ hE src tgt ext
  | n + 1, V, E, _, _, _, _, hV, src, tgt, ext, hconn, g, hE => by
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨e₀, he₀⟩ := hconn {v₀} (Set.singleton_nonempty v₀) fun h => by
      have : Subsingleton V := ⟨fun u v => by
        have hu : u ∈ ({v₀} : Set V) := h ▸ trivial
        have hv : v ∈ ({v₀} : Set V) := h ▸ trivial
        rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]⟩
      have := Fintype.card_le_one_iff_subsingleton.2 this
      omega
    have h : src e₀ ≠ tgt e₀ := fun h' => he₀ (by rw [h'])
    have hV' : Fintype.card {v // v ≠ tgt e₀} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hV, Nat.add_sub_cancel]
    have hE' : Fintype.card {e // e ≠ e₀} = g + n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]
      omega
    rw [graphCount_contract hglue src tgt ext e₀ h,
      graphCount_eq_genusWeight hglue hV' _ _ _ ?_ hE']
    · congr 1
      rw [Finset.sum_add_distrib, Fintype.sum_eq_add_sum_subtype_ne ext (tgt e₀)]
      rw [Fintype.sum_eq_single (⟨src e₀, h⟩ : {v // v ≠ tgt e₀}) fun v hv => if_neg fun h' =>
        hv (Subtype.ext h'), if_pos rfl, add_comm]
    · intro S hne huniv
      let T : Set V :=
        {v | (if hv : v = tgt e₀ then ⟨src e₀, h⟩ else ⟨v, hv⟩ : {v // v ≠ tgt e₀}) ∈ S}
      have hT : ∀ v : {v // v ≠ tgt e₀}, v.1 ∈ T ↔ v ∈ S := fun v => by
        simp [T, v.2]
      obtain ⟨e, he⟩ := hconn T (let ⟨v, hv⟩ := hne; ⟨v.1, (hT v).2 hv⟩) fun hTu => huniv
        (Set.eq_univ_of_forall fun v => (hT v).1 (hTu ▸ trivial))
      refine ⟨⟨e, fun hee => he ?_⟩, he⟩
      subst hee
      simp [T, h]

end SkeinStructure.GraphBasis
