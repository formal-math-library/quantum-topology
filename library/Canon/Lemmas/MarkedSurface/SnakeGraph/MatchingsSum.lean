/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.Expansion
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripDarts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# The sum over the perfect matchings of a snake graph as the sum of its strip

The edges of the matching of a height vector are one on the first triangle and one for each
crossing: the crossed arc of the next crossing when the vector joins the two tiles, and otherwise
the outer edge of the second triangle of the tile.  So the sum of the coefficients times the
weights over the perfect matchings is the sum of the strip of the path.

## Main results

* `MarkedSurface.CrossingPath.sum_perfectMatchings_eq_stripSum`: the two sums agree.
-/

open Cluster.Snake Cluster.Farey
open scoped Classical

noncomputable section

namespace Cluster.Farey

/-- The allowed vectors, by positions. -/
theorem isStripPath_iff (l : List Bool) (g : Bool) (h : List Bool) :
    IsStripPath l g h ↔ h.length = l.length ∧ ∀ j < l.length,
      (g :: h).getD (j + 1) false = (g :: h).getD j false ∨
        (g :: h).getD j false = l.getD j false := by
  induction l generalizing g h with
  | nil => simp [IsStripPath]
  | cons b l ih =>
    cases h with
    | nil => simp [IsStripPath]
    | cons g' h =>
      simp only [IsStripPath, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨h0, hl, hr⟩
        refine ⟨hl, fun j hj => ?_⟩
        rcases j with _ | j
        · simpa using h0
        · simpa using hr j (by omega)
      · rintro ⟨hl, hr⟩
        exact ⟨by simpa using hr 0 (by omega), hl, fun j hj => by
          simpa using hr (j + 1) (by omega)⟩

end Cluster.Farey

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The next side of the triangle of a side. -/
abbrev nextSide (a : F × Fin 3) : F × Fin 3 :=
  (a.1, a.2 + 1)

/-- The list of turns, by positions. -/
theorem getD_turnBits {j : ℕ} (hj : j + 1 < d) : c.turnBits.getD j false = c.turn j := by
  rw [List.getD_eq_getElem _ _ (by simpa [turnBits] using (by omega : j < d - 1))]
  simp [turnBits, turn, hj]

/-- The edge of a height vector on the first triangle, or at a crossing. -/
def slotEdge (hd : 0 < d) (h : ℕ → Bool) : Option (Fin d) → c.SnakeEdge
  | none => ⟨(⟨0, hd⟩, bif h 0 then 0 else 1), (c.owned_iff _).2 trivial⟩
  | some j =>
    if hJ : Joins c.turn d h j then
      ⟨(⟨j + 1, hJ.1⟩, crossSide c.turn (j + 1)), (c.owned_iff _).2 (by
        show Owned c.turn ((j : ℕ) + 1) (crossSide c.turn (j + 1))
        cases t : c.turn j <;> simp [Owned, crossSide, inSide, t])⟩
    else ⟨(j, bif h j then 2 else 3), (c.owned_iff _).2 (by
        rcases j with ⟨_ | i, hi⟩
        · trivial
        · cases t : c.turn i <;> cases h (i + 1) <;> simp [Owned, inSide, t])⟩

/-- The product over the edges of a height vector, one factor for each slot. -/
theorem prod_heightMatching {A : Type*} [CommMonoid A] (hd : 0 < d) (h : ℕ → Bool)
    (f : c.SnakeEdge → A) :
    ∏ e ∈ c.heightMatching h, f e =
      f (c.slotEdge hd h none) * ∏ j : Fin d, f (c.slotEdge hd h (some j)) := by
  rw [← Fintype.prod_option (fun o => f (c.slotEdge hd h o))]
  refine (Finset.prod_bij (fun o _ => c.slotEdge hd h o) (fun o _ => ?_) (fun o _ o' _ hoo => ?_)
    (fun e he => ?_) fun o _ => rfl).symm
  · simp only [heightMatching, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases o with _ | j
    · cases t : h 0 <;> simp [slotEdge, ofHeight_first_zero, ofHeight_first_one, hd, t]
    · by_cases hJ : Joins c.turn d h j
      · obtain ⟨h1, h2, h3⟩ := hJ
        cases t : c.turn j <;> simp_all [slotEdge, Joins, crossSide, ofHeight_succ_zero,
          ofHeight_succ_one]
      · cases t : h j <;> simp [slotEdge, hJ, ofHeight_two, ofHeight_three, t]
  · have e1 : ((c.slotEdge hd h o).1.1 : ℕ) = (c.slotEdge hd h o').1.1 := by rw [hoo]
    have e2 : (c.slotEdge hd h o).1.2 = (c.slotEdge hd h o').1.2 := by rw [hoo]
    clear hoo
    have cr : ∀ j, crossSide c.turn (j + 1) = 0 ∨ crossSide c.turn (j + 1) = 1 := fun j => by
      cases t : c.turn j <;> simp [crossSide, t]
    rcases o with _ | j <;> rcases o' with _ | j'
    · rfl
    · revert e1 e2
      by_cases hJ : Joins c.turn d h j' <;> rcases cr j' with t | t <;> cases u : h 0 <;>
        cases u' : h j' <;> simp [slotEdge, hJ, t, u, u']
    · revert e1 e2
      by_cases hJ : Joins c.turn d h j <;> rcases cr j with t | t <;> cases u : h 0 <;>
        cases u' : h j <;> simp [slotEdge, hJ, t, u, u']
    · congr 1
      revert e1 e2
      by_cases hJ : Joins c.turn d h j <;> by_cases hJ' : Joins c.turn d h j' <;>
        rcases cr j with t | t <;> rcases cr j' with t' | t' <;> cases u : h j <;>
        cases u' : h j' <;> simp [slotEdge, hJ, hJ', t, t', u, u', Fin.ext_iff]
  · simp only [heightMatching, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨⟨j, hj⟩, k⟩, ho⟩ := e
    simp only at he
    fin_cases k
    · rcases j with _ | j
      · exact ⟨none, Finset.mem_univ _, c.edge_ext (by simp [slotEdge]) (by
          simp [ofHeight_first_zero] at he; simp [slotEdge, he])⟩
      · simp [ofHeight_succ_zero] at he
        have hJ : Joins c.turn d h j := ⟨hj, by simp [he], by simp [he]⟩
        exact ⟨some ⟨j, by omega⟩, Finset.mem_univ _, c.edge_ext (by simp [slotEdge, hJ]) (by
          simp [slotEdge, hJ, crossSide, he])⟩
    · rcases j with _ | j
      · exact ⟨none, Finset.mem_univ _, c.edge_ext (by simp [slotEdge]) (by
          simp [ofHeight_first_one] at he; simp [slotEdge, he])⟩
      · simp [ofHeight_succ_one] at he
        have hJ : Joins c.turn d h j := ⟨hj, by simp [he], by simp [he]⟩
        exact ⟨some ⟨j, by omega⟩, Finset.mem_univ _, c.edge_ext (by simp [slotEdge, hJ]) (by
          simp [slotEdge, hJ, crossSide, he])⟩
    · simp [ofHeight_two] at he
      exact ⟨some ⟨j, hj⟩, Finset.mem_univ _, c.edge_ext (by simp [slotEdge, he]) (by
        simp [slotEdge, he])⟩
    · simp [ofHeight_three] at he
      exact ⟨some ⟨j, hj⟩, Finset.mem_univ _, c.edge_ext (by simp [slotEdge, he]) (by
        simp [slotEdge, he])⟩

section Monoid

variable {A : Type*} [CommMonoid A] (w v : ι → A)

/-- The weight of the side of a dart, a boundary segment weighing `1`. -/
def sideWeight (side : F → Fin 3 → ι ⊕ E) (w : ι → A) (a : F × Fin 3) : A :=
  Sum.elim w (fun _ => 1) (side a.1 a.2)

/-- The factor of a crossing in the weight of a height vector, for weights `W` of all labels. -/
def slotWeight (W : ι ⊕ E → A) (h : ℕ → Bool) (j : ℕ) : A :=
  if hj : j < d then
    if Joins c.turn d h j then W (Sum.inl (c.label ⟨j, hj⟩))
    else stripOuter nextSide (fun a => W (side a.1 a.2))
      (c.entryDart ⟨j, hj⟩) (h j)
  else 1

/-- The coefficient of a tile in the weight of a height vector. -/
def tileWeight (h : ℕ → Bool) (j : ℕ) : A :=
  if hj : j < d then bif h j then v (c.label ⟨j, hj⟩) else 1 else 1

/-- The coefficient of a dart that is an entry side is that of the crossed arc. -/
theorem sideWeight_entryDart (j : Fin d) : sideWeight side w (c.entryDart j) = w (c.label j) := by
  simp [sideWeight, entryDart, c.side_entry j]

/-- The product of weights of all labels over the matching of a height vector. -/
theorem prod_edgeLabel_heightMatching (W : ι ⊕ E → A) (hd : 0 < d)
    (h : ℕ → Bool) :
    ∏ e ∈ c.heightMatching h, W (c.edgeLabel e) =
      (bif h 0 then W (side (c.exitDart ⟨0, hd⟩).1
          ((c.exitDart ⟨0, hd⟩).2 + 1))
        else W (side (c.exitDart ⟨0, hd⟩).1
          ((c.exitDart ⟨0, hd⟩).2 + 1 + 1))) *
        ∏ j ∈ Finset.range d, c.slotWeight W h j := by
  have hnone : W (c.edgeLabel (c.slotEdge hd h none)) =
      bif h 0 then W (side (c.exitDart ⟨0, hd⟩).1 ((c.exitDart ⟨0, hd⟩).2 + 1))
      else W (side (c.exitDart ⟨0, hd⟩).1
        ((c.exitDart ⟨0, hd⟩).2 + 1 + 1)) := by
    cases h0 : h 0 <;> simp [slotEdge, edgeLabel, exitDart, h0, add_assoc]
  have hsome : ∀ j : Fin d,
      W (c.edgeLabel (c.slotEdge hd h (some j))) = c.slotWeight W h j := fun j => by
    by_cases hJ : Joins c.turn d h j
    · have hf : (⟨(j : ℕ) + 1, hJ.1⟩ : Fin d).castSucc = j.succ := Fin.ext rfl
      have he := c.exit_succ_eq j hJ.1
      have ht : c.turn j = decide (c.exit ⟨j + 1, hJ.1⟩ ≠ c.entry j + 1) := by simp [turn, hJ.1]
      rw [← ht] at he
      cases t : c.turn j <;> simp only [t, cond_true, cond_false, Fin.eta] at he <;>
        simp [slotEdge, slotWeight, hJ, edgeLabel, crossSide, t, hf, he, c.side_entry, add_assoc]
    · cases h0 : h j <;>
        simp [slotEdge, slotWeight, hJ, edgeLabel, stripOuter, entryDart, h0, add_assoc]
  rw [c.prod_heightMatching hd h fun e => W (c.edgeLabel e), ← Fin.prod_univ_eq_prod_range, hnone]
  simp only [hsome]

/-- The weight of the matching of a height vector. -/
theorem matchingWeight_heightMatching (hd : 0 < d) (h : ℕ → Bool) :
    c.matchingWeight w (c.heightMatching h) =
      (bif h 0 then sideWeight side w ((c.exitDart ⟨0, hd⟩).1, (c.exitDart ⟨0, hd⟩).2 + 1)
        else sideWeight side w ((c.exitDart ⟨0, hd⟩).1, (c.exitDart ⟨0, hd⟩).2 + 1 + 1)) *
        ∏ j ∈ Finset.range d, c.slotWeight (Sum.elim w fun _ => 1) h j :=
  c.prod_edgeLabel_heightMatching (Sum.elim w fun _ => 1) hd h

end Monoid

variable {A : Type*} [CommSemiring A] (w v : ι → A)

/-- The weight of a vector along the strip of the path, from a crossing on. -/
theorem stripWeight_drop {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (H : List Bool) (hH : H.length = d) :
    ∀ i j (hj : j < d), i + j + 1 = d →
      stripWeight nextSide glue (sideWeight side w) (sideWeight side v) (c.entryDart ⟨j, hj⟩)
          (c.turnBits.drop j) (H.getD j false) (H.drop (j + 1)) =
        (∏ k ∈ Finset.Ico j d, c.slotWeight (Sum.elim w fun _ => 1) (H.getD · false) k) *
          ∏ k ∈ Finset.Ico (j + 1) d, c.tileWeight v (H.getD · false) k := by
  intro i
  induction i with
  | zero =>
    intro j hj h
    rw [List.drop_eq_nil_of_le (as := c.turnBits) (by simp [turnBits]; omega),
      List.drop_eq_nil_of_le (by omega), Finset.prod_eq_prod_Ico_succ_bot hj,
      Finset.Ico_eq_empty (by omega : ¬ j + 1 < d)]
    simp [stripWeight, slotWeight, Joins, hj, show ¬ j + 1 < d by omega, sideWeight, stripOuter]
  | succ i ih =>
    intro j hj h
    have hb : decide (c.exit ⟨j + 1, by omega⟩ ≠ c.entry ⟨j, by omega⟩ + 1) = c.turn j := by
      simp [turn, show j + 1 < d by omega]
    rw [c.turnBits_drop j (by omega),
      List.drop_eq_getElem_cons (i := j + 1) (l := H) (by omega), ← List.getD_eq_getElem H false,
      stripWeight, c.stripNext_entryDart hglue j (by omega), ih (j + 1) (by omega) (by omega),
      Finset.prod_eq_prod_Ico_succ_bot hj,
      Finset.prod_eq_prod_Ico_succ_bot (a := j + 1) (by omega)
        (c.slotWeight (Sum.elim w fun _ => 1) _),
      Finset.prod_eq_prod_Ico_succ_bot (a := j + 1) (by omega) (c.tileWeight v _),
      sideWeight_entryDart, hb]
    rw [show c.tileWeight v (H.getD · false) (j + 1) =
      bif H.getD (j + 1) false then v (c.label ⟨j + 1, by omega⟩) else 1 by
        simp [tileWeight, show j + 1 < d by omega]]
    rw [show c.slotWeight (Sum.elim w fun _ => 1) (H.getD · false) j =
      if H.getD (j + 1) false = H.getD j false ∧ H.getD j false = c.turn j then w (c.label ⟨j, hj⟩)
      else stripOuter nextSide (sideWeight side w) (c.entryDart ⟨j, hj⟩) (H.getD j false) by
        simp [slotWeight, hj, Joins, show j + 1 < d by omega, sideWeight, stripOuter]]
    rw [c.sideWeight_entryDart]
    ring

/-- The lists of heights of the allowed vectors. -/
def heightLists : List (List Bool) :=
  (stripPaths c.turnBits false).map (false :: ·) ++ (stripPaths c.turnBits true).map (true :: ·)

/-- Which lists of heights are allowed. -/
theorem mem_heightLists (hd : 0 < d) (H : List Bool) :
    H ∈ c.heightLists ↔ H.length = d ∧ Allowed c.turn d (H.getD · false) := by
  have hl : c.turnBits.length = d - 1 := by simp [turnBits]
  cases H with
  | nil => simp [heightLists]; omega
  | cons g t =>
    have : (g :: t) ∈ c.heightLists ↔ t ∈ stripPaths c.turnBits g := by
      cases g <;> simp [heightLists]
    rw [this, mem_stripPaths, isStripPath_iff, hl, List.length_cons]
    refine and_congr (by omega) ⟨fun h j hj => ?_, fun h j hj => ?_⟩
    · have := h j (by omega)
      rwa [c.getD_turnBits hj] at this
    · rw [c.getD_turnBits (show j + 1 < d by omega)]
      exact h j (by omega)

/-- The lists are different. -/
theorem nodup_heightLists : c.heightLists.Nodup := by
  refine List.nodup_append.2 ⟨(nodup_stripPaths _ _).map fun a b h => (List.cons.inj h).2,
    (nodup_stripPaths _ _).map fun a b h => (List.cons.inj h).2, ?_⟩
  simp

/-- A sum over the perfect matchings is a sum over the lists of heights. -/
theorem sum_perfectMatchings {B : Type*} [AddCommMonoid B] (hd : 0 < d)
    (F : Finset c.SnakeEdge → B) :
    ∑ P ∈ c.perfectMatchings, F P =
      (c.heightLists.map fun H => F (c.heightMatching (H.getD · false))).sum := by
  rw [← List.sum_toFinset _ c.nodup_heightLists]
  symm
  refine Finset.sum_bij (fun H _ => c.heightMatching (H.getD · false)) (fun H hH => ?_)
    (fun H hH H' hH' e => ?_) (fun P hP => ?_) fun H _ => rfl
  · rw [List.mem_toFinset, c.mem_heightLists hd] at hH
    simpa [perfectMatchings] using c.isPerfectMatching_heightMatching hH.2
  · rw [List.mem_toFinset, c.mem_heightLists hd] at hH hH'
    refine List.ext_getElem (by omega) fun j hj hj' => ?_
    have := congrArg (fun P => heightOf c.turn (c.tileEdges P) j) e
    simp only [tileEdges_heightMatching, heightOf_ofHeight hH.2 (show j < d by omega),
      heightOf_ofHeight hH'.2 (show j < d by omega)] at this
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
  · have hP' : c.IsPerfectMatching P := by simpa [perfectMatchings] using hP
    have hA := ((c.isPerfectMatching_iff P).1 hP').allowed
    set h := heightOf c.turn (c.tileEdges P) with hdef
    have hH : ∀ j < d, (List.ofFn fun j : Fin d => h j).getD j false = h j := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
    refine ⟨List.ofFn fun j : Fin d => h j, ?_, ?_⟩
    · rw [List.mem_toFinset, c.mem_heightLists hd]
      exact ⟨by simp, fun j hj => by simpa only [hH j (by omega), hH (j + 1) hj] using hA j hj⟩
    · rw [show c.heightMatching ((List.ofFn fun j : Fin d => h j).getD · false) = c.heightMatching h
        by simp only [heightMatching, ofHeight_congr hH], hdef, c.heightMatching_heightOf hP']

/-- The coefficient times the weight of the matching of an allowed vector, along the strip. -/
theorem coeff_mul_matchingWeight (hd : 0 < d)
    {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) {J : Finset (Fin d)} {g : Bool} {t : List Bool}
    (ht : t ∈ stripPaths c.turnBits g)
    (hJ : c.IsHeightSet Pmin (c.heightMatching ((g :: t).getD · false)) J) :
    (∏ j ∈ J, v (c.label j)) * c.matchingWeight w (c.heightMatching ((g :: t).getD · false)) =
      (bif g then
          (stripStart nextSide glue (sideWeight side w) (sideWeight side v) (c.exitDart ⟨0, hd⟩)).2
        else
          (stripStart nextSide glue (sideWeight side w) (sideWeight side v)
            (c.exitDart ⟨0, hd⟩)).1) *
        stripWeight nextSide glue (sideWeight side w) (sideWeight side v)
          (glue (c.exitDart ⟨0, hd⟩)) c.turnBits g t := by
  obtain ⟨hlen, hA⟩ := (c.mem_heightLists hd (g :: t)).1 (by cases g <;> simp [heightLists, ht])
  have hP := c.isPerfectMatching_heightMatching hA
  rw [(c.isHeightSet_iff hmin hP _).1 hJ, c.matchingWeight_heightMatching w hd,
    c.tileEdges_heightMatching, Finset.prod_filter, hglue]
  have hy : ∀ j : Fin d,
      (if heightOf c.turn (ofHeight c.turn d ((g :: t).getD · false)) j = true
        then v (c.label j) else 1) = c.tileWeight v ((g :: t).getD · false) j := fun j => by
    rw [heightOf_ofHeight hA j.2]
    simp [tileWeight, Bool.cond_eq_ite]
  simp only [hy]
  rw [Fin.prod_univ_eq_prod_range (c.tileWeight v ((g :: t).getD · false)),
    Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hd (c.tileWeight v _)]
  have h0 := c.stripWeight_drop w v hglue (g :: t) hlen (d - 1) 0 hd (by omega)
  simp only [List.drop_zero, List.getD_cons_zero, Nat.zero_add, List.drop_succ_cons] at h0
  rw [h0]
  cases g <;> simp [tileWeight, hd, stripStart, hglue, c.sideWeight_entryDart] <;> ring

/-- **The sum over the perfect matchings is the sum of the strip.** -/
theorem sum_perfectMatchings_eq_stripSum (hd : 0 < d)
    {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.perfectMatchings, (∏ j ∈ J Q, v (c.label j)) * c.matchingWeight w Q =
      stripSum (fun a => (a.1, a.2 + 1)) glue
        (fun a => Sum.elim w (fun _ => 1) (side a.1 a.2))
        (fun a => Sum.elim v (fun _ => 1) (side a.1 a.2))
        (glue (c.exitDart ⟨0, hd⟩)) c.turnBits
        (stripStart (fun a => (a.1, a.2 + 1)) glue
          (fun a => Sum.elim w (fun _ => 1) (side a.1 a.2))
          (fun a => Sum.elim v (fun _ => 1) (side a.1 a.2))
          (c.exitDart ⟨0, hd⟩)) := by
  change _ = stripSum nextSide glue (sideWeight side w) (sideWeight side v) _ _
    (stripStart nextSide glue (sideWeight side w) (sideWeight side v) _)
  rw [c.sum_perfectMatchings hd, stripSum_eq_sum_paths, heightLists, List.map_append,
    List.sum_append, List.map_map, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t ht => ?_))
    (congrArg List.sum (List.map_congr_left fun t ht => ?_)) <;>
    exact (c.coeff_mul_matchingWeight w v hd hglue hmin ht (hJ _
      (c.isPerfectMatching_heightMatching ((c.mem_heightLists hd _).1
        (by simp [heightLists, ht])).2))).trans (by simp)

end MarkedSurface.CrossingPath
