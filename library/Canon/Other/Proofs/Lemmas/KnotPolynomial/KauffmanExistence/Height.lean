import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Orientation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Heights that climb and fall once on every circle

A height of the passages of a resolution is unimodal when the passages below any level meet the
others in at most two edges. The heights that grow along the circles from base points are of this
kind, and so are their reverses and stacks; unlike these the wider class is kept by the exchanges
of neighbouring passages which change base points and directions.
-/

open Finset

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The number of edges that join `S` to its complement. -/
def cutCard (S : Finset (Fin D.numCrossings × Fin 4)) : ℕ :=
  (S.filter fun x => D.edge x ∉ S).card

/-- A set of slots made up of whole circles. -/
def IsCircleUnion (π : Fin D.numCrossings → Fin 3) (S : Finset (Fin D.numCrossings × Fin 4)) :
    Prop :=
  ∀ x ∈ S, D.edge x ∈ S ∧ D.resolve π x ∈ S

/-- A height of the passages in `W` whose sublevel sets meet the rest in at most two edges. -/
structure IsUnimodalOn (π : Fin D.numCrossings → Fin 3) (W : Finset (Fin D.numCrossings × Fin 4))
    (h : Fin D.numCrossings × Fin 4 → ℕ) : Prop where
  resolve : ∀ x ∈ W, h (D.resolve π x) = h x
  eq_or : ∀ x ∈ W, ∀ y ∈ W, h x = h y → y = x ∨ y = D.resolve π x
  cut : ∀ m, D.cutCard (W.filter (h · < m)) ≤ 2

/-- The height `h₁` on `W` and, above it, the height `h₂` elsewhere. -/
def stack (W : Finset (Fin D.numCrossings × Fin 4)) (h₁ h₂ : Fin D.numCrossings × Fin 4 → ℕ)
    (x : Fin D.numCrossings × Fin 4) : ℕ :=
  if x ∈ W then h₁ x else W.sup h₁ + 1 + h₂ x

/-- The pattern in which the passage of smaller height is the lower one. -/
def heightPattern (h : Fin D.numCrossings × Fin 4 → ℕ) (c : Fin D.numCrossings) : Bool :=
  decide (h (c, 1) < h (c, 0))

variable {D} {π : Fin D.numCrossings → Fin 3} {S T W W₂ : Finset (Fin D.numCrossings × Fin 4)}
  {h h₁ h₂ : Fin D.numCrossings × Fin 4 → ℕ}

/-- The number of cut edges is submodular. -/
theorem cutCard_union_add_inter_le (S T : Finset (Fin D.numCrossings × Fin 4)) :
    D.cutCard (S ∪ T) + D.cutCard (S ∩ T) ≤ D.cutCard S + D.cutCard T := by
  have e : ∀ U, D.cutCard U = ∑ x, if x ∈ U ∧ D.edge x ∉ U then 1 else 0 := fun U => by
    rw [cutCard, card_filter]
    simp [ite_and]
  simp only [e, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [mem_union, mem_inter]
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> by_cases hS' : D.edge x ∈ S <;>
    by_cases hT' : D.edge x ∈ T <;> simp [hS, hT, hS', hT']

/-- No edge is cut exactly when the set is closed under edges. -/
theorem cutCard_eq_zero : D.cutCard S = 0 ↔ ∀ x ∈ S, D.edge x ∈ S := by
  simp [cutCard, filter_eq_empty_iff]

/-- A set cuts at most as many edges as it has slots. -/
theorem cutCard_le_card (S : Finset (Fin D.numCrossings × Fin 4)) : D.cutCard S ≤ S.card :=
  card_filter_le _ _

/-- Two slots cut at most two edges. -/
theorem cutCard_pair (x y : Fin D.numCrossings × Fin 4) : D.cutCard {x, y} ≤ 2 :=
  (cutCard_le_card _).trans card_le_two

/-- Cuts add for disjoint sets that no edge joins. -/
theorem cutCard_union (hST : Disjoint S T) (he : ∀ x ∈ S, D.edge x ∉ T) :
    D.cutCard (S ∪ T) = D.cutCard S + D.cutCard T := by
  have hTS : ∀ x ∈ T, D.edge x ∉ S := fun x hx h => he _ h (by rwa [D.edge_edge])
  have hS : S.filter (fun x => D.edge x ∉ S ∪ T) = S.filter fun x => D.edge x ∉ S :=
    filter_congr fun x hx => by simp [he x hx]
  have hT : T.filter (fun x => D.edge x ∉ S ∪ T) = T.filter fun x => D.edge x ∉ T :=
    filter_congr fun x hx => by simp [hTS x hx]
  rw [cutCard, filter_union, hS, hT, card_union_of_disjoint (disjoint_filter_filter hST)]
  rfl

/-- Adding a set closed under edges leaves the cut unchanged. -/
theorem cutCard_union_of_closed (hST : Disjoint S T) (hS : ∀ x ∈ S, D.edge x ∈ S) :
    D.cutCard (S ∪ T) = D.cutCard T := by
  rw [cutCard_union hST fun x hx => disjoint_left.1 hST (hS x hx), cutCard_eq_zero.2 hS, zero_add]

/-- An edge between two disjoint sets is counted by both cuts and not by that of their union. -/
theorem cutCard_union_add_two_le (hST : Disjoint S T) {x : Fin D.numCrossings × Fin 4}
    (hx : x ∈ S) (hx' : D.edge x ∈ T) : D.cutCard (S ∪ T) + 2 ≤ D.cutCard S + D.cutCard T := by
  have hxS : D.edge x ∉ S := disjoint_right.1 hST hx'
  have h1 : (S.filter fun z => D.edge z ∉ S ∪ T).card + 1 ≤ D.cutCard S := by
    refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_union, not_or] at hz ⊢
      exact ⟨hz.1, hz.2.1⟩
    · have := h (mem_filter.2 ⟨hx, hxS⟩)
      simp [hx'] at this
  have h2 : (T.filter fun z => D.edge z ∉ S ∪ T).card + 1 ≤ D.cutCard T := by
    refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_union, not_or] at hz ⊢
      exact ⟨hz.1, hz.2.2⟩
    · have := h (mem_filter.2 ⟨hx', by rw [D.edge_edge]; exact disjoint_left.1 hST hx⟩)
      simp [D.edge_edge, hx] at this
  rw [cutCard, filter_union, card_union_of_disjoint (disjoint_filter_filter hST)]
  omega

/-- Inside a set closed under edges a subset and its complement have the same cut. -/
theorem cutCard_sdiff_of_closed (hW : ∀ x ∈ W, D.edge x ∈ W) (hS : S ⊆ W) :
    D.cutCard (W \ S) = D.cutCard S := by
  refine card_nbij' D.edge D.edge (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => D.edge_edge x) fun x _ => D.edge_edge x
  all_goals
    simp only [coe_filter, Set.mem_ofPred_eq, mem_sdiff, D.edge_edge] at hx ⊢
  · have : D.edge x ∈ S := not_not.1 fun h => hx.2 ⟨hW x hx.1.1, h⟩
    exact ⟨this, hx.1.2⟩
  · exact ⟨⟨hW x (hS hx.1), hx.2⟩, fun h => h.2 hx.1⟩

/-- A cut splits into the parts inside and outside a set closed under edges. -/
theorem cutCard_inter_add_sdiff {P : Finset (Fin D.numCrossings × Fin 4)}
    (hP : ∀ x ∈ P, D.edge x ∈ P) (S : Finset (Fin D.numCrossings × Fin 4)) :
    D.cutCard S = D.cutCard (S ∩ P) + D.cutCard (S \ P) := by
  rw [← cutCard_union (disjoint_sdiff_inter S P).symm fun x hx h =>
    (mem_sdiff.1 h).2 (hP x (mem_inter.1 hx).2), union_comm, sdiff_union_inter]

/-- Passages leave as many ends of one colour as of the other, so at least two if any. -/
theorem two_le_cutCard (hS : ∀ x ∈ S, D.resolve π x ∈ S) {a b : Fin D.numCrossings × Fin 4}
    (ha : a ∈ S) (hb : b ∉ S) (hab : D.resolveSetoid π a b) : 2 ≤ D.cutCard S := by
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  let w : Fin D.numCrossings × Fin 4 → ℤ := fun x => if col x then 1 else -1
  have hall : ∑ x ∈ S, w x = 0 :=
    sum_involution (fun x _ => D.resolve π x)
      (fun x _ => by simp only [w, hcol.resolve]; cases col x <;> rfl)
      (fun x _ _ => D.resolve_ne π x) (fun x hx => hS x hx) fun x _ => D.resolve_involutive π x
  have hin : ∑ x ∈ S.filter (fun x => D.edge x ∈ S), w x = 0 :=
    sum_involution (fun x _ => D.edge x)
      (fun x _ => by simp only [w, hcol.edge]; cases col x <;> rfl)
      (fun x _ _ => D.edge_ne x)
      (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).2, by
        rw [D.edge_edge]; exact (mem_filter.1 hx).1⟩)
      fun x _ => D.edge_edge x
  rw [← sum_filter_add_sum_filter_not S (fun x => D.edge x ∈ S), hin, zero_add] at hall
  by_contra hlt
  rcases Nat.lt_or_ge (D.cutCard S) 1 with h0 | h1
  · have hcl := cutCard_eq_zero.1 (Nat.lt_one_iff.1 h0)
    have : D.resolveSetoid π ≤ Setoid.ker fun x => x ∈ S := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl) <;> refine propext ⟨fun hx => ?_, fun hx => ?_⟩
      exacts [hcl x hx, D.edge_edge x ▸ hcl _ hx, hS x hx, D.resolve_involutive π x ▸ hS _ hx]
    have e : (a ∈ S) = (b ∈ S) := this hab
    exact hb (e ▸ ha)
  · obtain ⟨x, hx⟩ := card_eq_one.1 (show (S.filter fun x => D.edge x ∉ S).card = 1 by
      rw [cutCard] at hlt h1; omega)
    rw [hx, sum_singleton] at hall
    simp only [w] at hall
    split at hall <;> simp at hall

namespace IsCircleUnion

/-- A union of circles contains a slot exactly when it contains the other end of its passage. -/
theorem resolve_mem (hW : D.IsCircleUnion π W) {x : Fin D.numCrossings × Fin 4} :
    D.resolve π x ∈ W ↔ x ∈ W :=
  ⟨fun h => D.resolve_involutive π x ▸ (hW _ h).2, fun h => (hW x h).2⟩

/-- A union of circles contains a slot exactly when it contains the other end of its edge. -/
theorem edge_mem (hW : D.IsCircleUnion π W) {x : Fin D.numCrossings × Fin 4} :
    D.edge x ∈ W ↔ x ∈ W :=
  ⟨fun h => D.edge_edge x ▸ (hW _ h).1, fun h => (hW x h).1⟩

/-- The union of two unions of circles is one. -/
theorem union (hW : D.IsCircleUnion π W) (hW₂ : D.IsCircleUnion π W₂) :
    D.IsCircleUnion π (W ∪ W₂) := fun x hx => by
  rcases mem_union.1 hx with h | h
  · exact ⟨mem_union_left _ (hW x h).1, mem_union_left _ (hW x h).2⟩
  · exact ⟨mem_union_right _ (hW₂ x h).1, mem_union_right _ (hW₂ x h).2⟩

/-- The difference of two unions of circles is one. -/
theorem sdiff (hW : D.IsCircleUnion π W) (hW₂ : D.IsCircleUnion π W₂) :
    D.IsCircleUnion π (W \ W₂) := fun x hx => by
  obtain ⟨h, h'⟩ := mem_sdiff.1 hx
  exact ⟨mem_sdiff.2 ⟨(hW x h).1, fun e => h' (hW₂.edge_mem.1 e)⟩,
    mem_sdiff.2 ⟨(hW x h).2, fun e => h' (hW₂.resolve_mem.1 e)⟩⟩

/-- A union of circles contains all or none of the slots of each circle. -/
theorem mem_iff_of_rel (hW : D.IsCircleUnion π W) {x y : Fin D.numCrossings × Fin 4}
    (hxy : D.resolveSetoid π x y) : x ∈ W ↔ y ∈ W := by
  have : D.resolveSetoid π ≤ Setoid.ker fun x => x ∈ W := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    exacts [propext hW.edge_mem.symm, propext hW.resolve_mem.symm]
  exact iff_of_eq (this hxy)

/-- All slots together form a union of circles. -/
theorem univ (π : Fin D.numCrossings → Fin 3) : D.IsCircleUnion π Finset.univ :=
  fun _ _ => ⟨mem_univ _, mem_univ _⟩

end IsCircleUnion

/-- Inside `W` the stacked height is the first height. -/
theorem stack_of_mem {x : Fin D.numCrossings × Fin 4} (hx : x ∈ W) :
    D.stack W h₁ h₂ x = h₁ x := if_pos hx

/-- Outside `W` the stacked height is the second one, raised above all of the first. -/
theorem stack_of_notMem {x : Fin D.numCrossings × Fin 4} (hx : x ∉ W) :
    D.stack W h₁ h₂ x = W.sup h₁ + 1 + h₂ x := if_neg hx

/-- Every slot of `W` lies below every slot outside it in the stacked height. -/
theorem stack_lt {x y : Fin D.numCrossings × Fin 4} (hx : x ∈ W) (hy : y ∉ W) :
    D.stack W h₁ h₂ x < D.stack W h₁ h₂ y := by
  rw [stack_of_mem hx, stack_of_notMem hy]
  have := le_sup (f := h₁) hx
  omega

/-- A part `W` lowest in the first height stays below everything else after stacking. -/
theorem stack_lt_of_subset {M : Finset (Fin D.numCrossings × Fin 4)} (hWM : W ⊆ M)
    (h : ∀ y ∈ W, ∀ w ∈ M, w ∉ W → h₁ y < h₁ w) {y w : Fin D.numCrossings × Fin 4} (hy : y ∈ W)
    (hw : w ∉ W) : D.stack M h₁ h₂ y < D.stack M h₁ h₂ w := by
  by_cases hwM : w ∈ M
  · rw [stack_of_mem (hWM hy), stack_of_mem hwM]; exact h y hy w hwM hw
  · exact stack_lt (hWM hy) hwM

/-- A slot of `M` not above the rest of `M` outside `W` is not above any slot outside `W` after
stacking. -/
theorem stack_le_of_mem {M : Finset (Fin D.numCrossings × Fin 4)}
    {x : Fin D.numCrossings × Fin 4} (hx : x ∈ M) (h : ∀ w ∈ M, w ∉ W → h₁ x ≤ h₁ w)
    {w : Fin D.numCrossings × Fin 4} (hw : w ∉ W) : D.stack M h₁ h₂ x ≤ D.stack M h₁ h₂ w := by
  by_cases hwM : w ∈ M
  · rw [stack_of_mem hx, stack_of_mem hwM]; exact h w hwM hw
  · exact (stack_lt hx hwM).le

namespace IsUnimodalOn

/-- Stacking two unimodal heights on disjoint unions of circles gives a unimodal height. -/
theorem union (h₁' : D.IsUnimodalOn π W h₁) (h₂' : D.IsUnimodalOn π W₂ h₂)
    (hW : D.IsCircleUnion π W) (hW₂ : D.IsCircleUnion π W₂) (hd : Disjoint W W₂) :
    D.IsUnimodalOn π (W ∪ W₂) (D.stack W h₁ h₂) where
  resolve x hx := by
    rcases mem_union.1 hx with h | h
    · rw [stack_of_mem h, stack_of_mem (hW x h).2, h₁'.resolve x h]
    · rw [stack_of_notMem (disjoint_right.1 hd h),
        stack_of_notMem (disjoint_right.1 hd (hW₂ x h).2), h₂'.resolve x h]
  eq_or x hx y hy he := by
    rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with h' | h'
    · rw [stack_of_mem h, stack_of_mem h'] at he
      exact h₁'.eq_or x h y h' he
    · exact absurd he (stack_lt h (disjoint_right.1 hd h')).ne
    · exact absurd he (stack_lt h' (disjoint_right.1 hd h)).ne'
    · rw [stack_of_notMem (disjoint_right.1 hd h), stack_of_notMem (disjoint_right.1 hd h')] at he
      exact h₂'.eq_or x h y h' (by omega)
  cut m := by
    rw [filter_union]
    have e₁ : W.filter (D.stack W h₁ h₂ · < m) = W.filter (h₁ · < m) :=
      filter_congr fun x hx => by rw [stack_of_mem hx]
    have e₂ : W₂.filter (D.stack W h₁ h₂ · < m) = W₂.filter (h₂ · < m - (W.sup h₁ + 1)) :=
      filter_congr fun x hx => by rw [stack_of_notMem (disjoint_right.1 hd hx)]; omega
    rw [e₁, e₂]
    rcases le_or_gt m (W.sup h₁ + 1) with hm | hm
    · rw [Nat.sub_eq_zero_of_le hm]
      simpa using h₁'.cut m
    · have hall : W.filter (h₁ · < m) = W := filter_true_of_mem fun x hx => by
        have := le_sup (f := h₁) hx; omega
      rw [hall, cutCard_union_of_closed (hd.mono_right (filter_subset _ _)) fun x hx => (hW x hx).1]
      exact h₂'.cut _

/-- Turning a unimodal height upside down gives a unimodal height. -/
theorem reverse (hh : D.IsUnimodalOn π W h) (hW : D.IsCircleUnion π W) :
    D.IsUnimodalOn π W fun x => W.sup h - h x where
  resolve x hx := by simp only [hh.resolve x hx]
  eq_or x hx y hy he := hh.eq_or x hx y hy (by
    have := le_sup (f := h) hx; have := le_sup (f := h) hy; omega)
  cut m := by
    by_cases hm : m ≤ W.sup h
    · have e : W.filter (fun x => W.sup h - h x < m) = W \ W.filter (h · < W.sup h - m + 1) := by
        ext x
        simp only [mem_filter, mem_sdiff, not_and, not_lt]
        refine ⟨fun ⟨hx, h'⟩ => ⟨hx, fun _ => by omega⟩, fun ⟨hx, h'⟩ => ⟨hx, ?_⟩⟩
        have := h' hx
        have := le_sup (f := h) hx
        omega
      rw [e, cutCard_sdiff_of_closed (fun x hx => (hW x hx).1) (filter_subset _ _)]
      exact hh.cut _
    · rw [filter_true_of_mem fun x _ => by omega, cutCard_eq_zero.2 fun x hx => (hW x hx).1]
      omega

/-- A unimodal height restricts to every smaller union of circles. -/
theorem mono (hh : D.IsUnimodalOn π W h) {P : Finset (Fin D.numCrossings × Fin 4)}
    (hP : D.IsCircleUnion π P) (hPW : P ⊆ W) : D.IsUnimodalOn π P h where
  resolve x hx := hh.resolve x (hPW hx)
  eq_or x hx y hy he := hh.eq_or x (hPW hx) y (hPW hy) he
  cut m := by
    have e : P.filter (h · < m) = W.filter (h · < m) ∩ P := by
      ext x
      simp only [mem_filter, mem_inter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hPW h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    have h1 := cutCard_inter_add_sdiff (fun x hx => (hP x hx).1) (W.filter (h · < m))
    have h2 := hh.cut m
    rw [e]
    omega

/-- The sublevel sets of a unimodal height consist of whole passages. -/
theorem resolve_mem_filter (hh : D.IsUnimodalOn π W h) (hW : ∀ x ∈ W, D.resolve π x ∈ W) (m : ℕ) :
    ∀ x ∈ W.filter (h · < m), D.resolve π x ∈ W.filter (h · < m) := fun x hx => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hW x h1, by rwa [hh.resolve x h1]⟩

/-- Two circles are never interleaved in height. -/
theorem not_interleave (hh : D.IsUnimodalOn π Finset.univ h)
    {p p' q q' : Fin D.numCrossings × Fin 4} (hp : D.resolveSetoid π p p')
    (hq : D.resolveSetoid π q q') (hpq : ¬ D.resolveSetoid π p q)
    (h₁ : h p < h q') (h₂ : h q < h p') (h₃ : h p < h p') (h₄ : h q < h q') : False := by
  classical
  set P := Finset.univ.filter fun x => D.resolveSetoid π p x with hP
  have hPc : D.IsCircleUnion π P := fun x hx => by
    simp only [hP, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨.trans _ _ _ hx (.rel _ _ (Or.inl rfl)), .trans _ _ _ hx (.rel _ _ (Or.inr rfl))⟩
  have hmem : ∀ x, x ∈ P ↔ D.resolveSetoid π p x := fun x => by simp [hP]
  set S := Finset.univ.filter (h · < max (h p) (h q) + 1) with hS
  have hSr := hh.resolve_mem_filter (fun _ _ => mem_univ _) (max (h p) (h q) + 1)
  have hin : ∀ x, h x ≤ max (h p) (h q) → x ∈ S := fun x hx => by simp [hS]; omega
  have hout : ∀ x, max (h p) (h q) < h x → x ∉ S := fun x hx => by simp [hS]; omega
  have h1 : 2 ≤ D.cutCard (S ∩ P) := two_le_cutCard (π := π)
    (fun x hx => mem_inter.2 ⟨hSr x (mem_inter.1 hx).1, (hPc x (mem_inter.1 hx).2).2⟩)
    (mem_inter.2 ⟨hin p (le_max_left _ _), (hmem p).2 (.refl _)⟩)
    (fun hx => hout p' (max_lt h₃ h₂) (mem_inter.1 hx).1) hp
  have h2 : 2 ≤ D.cutCard (S \ P) := two_le_cutCard (π := π)
    (fun x hx => mem_sdiff.2 ⟨hSr x (mem_sdiff.1 hx).1,
      fun e => (mem_sdiff.1 hx).2 (hPc.resolve_mem.1 e)⟩)
    (mem_sdiff.2 ⟨hin q (le_max_right _ _), fun e => hpq ((hmem q).1 e)⟩)
    (fun hx => hout q' (max_lt h₁ h₄) (mem_sdiff.1 hx).1) hq
  have := cutCard_inter_add_sdiff (fun x hx => (hPc x hx).1) S
  have := hh.cut (max (h p) (h q) + 1)
  rw [← hS] at this
  omega

end IsUnimodalOn

/-- A circle climbed from any of its passages, leaving it by either end; the climb comes back
last along the other edge of its first passage. -/
theorem exists_isUnimodalOn_circle (π : Fin D.numCrossings → Fin 3)
    (x : Fin D.numCrossings × Fin 4) :
    ∃ P h, D.IsCircleUnion π P ∧ x ∈ P ∧ (∀ y ∈ P, D.resolveSetoid π x y) ∧
      D.IsUnimodalOn π P h ∧ (∀ y ∈ P, h x ≤ h y) ∧
      (∀ y ∈ P, h y ≤ h (D.edge x)) ∧
      (∀ y ∈ P, y ≠ x → y ≠ D.resolve π x → h (D.edge (D.resolve π x)) ≤ h y) ∧
      ∀ y ∈ P, y ≠ x → h (D.edge y) ≤ h y + 1 := by
  classical
  set σ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun y => D.edge (D.resolve π y) with hσ
  have hr := D.resolve_involutive π
  have hpred : ∀ i, D.edge (σ^[i + 1] x) = D.resolve π (σ^[i] x) := fun i => by
    rw [Function.iterate_succ_apply']; exact D.edge_edge _
  set p := Function.minimalPeriod σ x
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts (D.edge_injective.comp hr.injective) x)
  have hp : σ^[p] x = x := Function.iterate_minimalPeriod
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  have hσcol : ∀ i, col (σ^[i] x) = col x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change col (D.edge (D.resolve π (σ^[i] x))) = col x
      rw [hcol.edge, hcol.resolve, Bool.not_not, ih]
  let K : Fin D.numCrossings × Fin 4 → Set ℕ := fun y =>
    {i | y = σ^[i] x ∨ D.resolve π y = σ^[i] x}
  let h : Fin D.numCrossings × Fin 4 → ℕ := fun y => sInf (K y)
  refine ⟨Finset.univ.filter fun y => (K y).Nonempty, h, ?_⟩
  have hKr : ∀ y, K (D.resolve π y) = K y := fun y => by
    ext i; simp only [K, Set.mem_ofPred_eq, hr y]; exact or_comm
  have hmem : ∀ {y}, (K y).Nonempty → y = σ^[h y] x ∨ D.resolve π y = σ^[h y] x :=
    fun hy => Nat.sInf_mem hy
  have hle : ∀ {y i}, (y = σ^[i] x ∨ D.resolve π y = σ^[i] x) → h y ≤ i := fun hy => Nat.sInf_le hy
  have hnext : ∀ {y i}, D.resolve π y = σ^[i] x → D.edge y = σ^[i + 1] x := fun {y i} hy => by
    rw [Function.iterate_succ_apply', ← hy]; simp [hσ, hr y]
  have hclosed : D.IsCircleUnion π (Finset.univ.filter fun y => (K y).Nonempty) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨?_, by rwa [hKr]⟩
    obtain ⟨i, rfl | hi⟩ := hy
    · have : σ^[i] x = σ^[i + (p - 1) + 1] x := by
        rw [show i + (p - 1) + 1 = i + p by omega, Function.iterate_add_apply, hp]
      exact ⟨i + (p - 1), Or.inr (by rw [this, hpred, hr])⟩
    · exact ⟨i + 1, Or.inl (hnext hi)⟩
  have hx : x ∈ Finset.univ.filter fun y => (K y).Nonempty :=
    mem_filter.2 ⟨mem_univ _, ⟨0, Or.inl rfl⟩⟩
  have hrel : ∀ i, D.resolveSetoid π x (σ^[i] x) := by
    intro i
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl)))
  refine ⟨hclosed, hx, fun y hy => ?_, ⟨fun y _ => ?_, fun y hy z hz he => ?_, fun m => ?_⟩,
    fun y _ => (hle (Or.inl rfl)).trans (Nat.zero_le _), fun y hy => ?_, fun y hy h1 h2 => ?_,
    fun y hy h1 => ?_⟩
  · obtain ⟨i, rfl | hi⟩ := (mem_filter.1 hy).2
    · exact hrel i
    · exact .trans _ _ _ (hrel i) (.symm _ _ (.rel _ _ (Or.inr hi)))
  · simp only [h, hKr]
  · have ey := hmem (mem_filter.1 hy).2
    have ez := hmem (mem_filter.1 hz).2
    rw [← he] at ez
    rcases ey with ey | ey <;> rcases ez with ez | ez
    · exact Or.inl (ez.trans ey.symm)
    · exact Or.inr (hr.injective ((ez.trans ey.symm).trans (hr y).symm))
    · exact Or.inr (ez.trans ey.symm)
    · exact Or.inl (hr.injective (ez.trans ey.symm))
  · refine le_trans (card_le_card (t := {x, D.resolve π (σ^[m - 1] x)}) ?_) card_le_two
    intro y hy
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt] at hy
    obtain ⟨⟨hyK, hym⟩, hyE⟩ := hy
    simp only [mem_insert, mem_singleton]
    rcases hmem hyK with ey | ey
    · cases hn : h y with
      | zero => rw [hn] at ey; exact Or.inl ey
      | succ i =>
        rw [hn] at ey hym
        have he : D.resolve π (D.edge y) = σ^[i] x := by rw [ey, hpred, hr]
        have := hyE ⟨i, Or.inr he⟩
        have := hle (Or.inr he)
        omega
    · have he := hnext ey
      have := hyE ⟨_, Or.inl he⟩
      have := hle (Or.inl he)
      refine Or.inr ?_
      rw [show m - 1 = h y by omega, ← ey, hr]
  · have hEx : (K (D.edge x)).Nonempty := (mem_filter.1 (hclosed x hx).1).2
    have hp1 : D.resolve π (D.edge x) = σ^[p - 1] x := by
      have := hpred (p - 1)
      rw [show p - 1 + 1 = p by omega, hp] at this
      rw [this, hr]
    have hlast : p - 1 ≤ h (D.edge x) := by
      rcases hmem hEx with e | e
      · have := congrArg col e
        simp [hcol.edge, hσcol] at this
      · by_contra hlt
        have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := σ) (x := x)
          (m := h (D.edge x)) (n := p - 1) (show h (D.edge x) < p by omega)
          (show p - 1 < p by omega)).1 (e.symm.trans hp1)
        omega
    obtain ⟨i, hi : y = σ^[i] x ∨ D.resolve π y = σ^[i] x⟩ := (mem_filter.1 hy).2
    have hper : σ^[i] x = σ^[i % p] x := (Function.iterate_mod_minimalPeriod_eq).symm
    rw [hper] at hi
    have := hle hi
    have := Nat.mod_lt i hp0
    omega
  · have hy0 : h y ≠ 0 := fun h0 => by
      rcases hmem (mem_filter.1 hy).2 with ey | ey <;>
        rw [h0, Function.iterate_zero, id] at ey
      exacts [h1 ey, h2 (by rw [← ey, hr])]
    have := hle (y := σ x) (i := 1) (Or.inl rfl)
    change h (σ x) ≤ h y
    omega
  · rcases hmem (mem_filter.1 hy).2 with ey | ey
    · obtain ⟨i, hi⟩ : ∃ i, h y = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => h1 (by
        rwa [h0] at ey)
      rw [hi] at ey
      have := hle (y := D.edge y) (i := i) (Or.inr (by rw [ey, hpred, hr]))
      omega
    · exact hle (Or.inl (hnext ey))

/-- Every union of circles has a unimodal height, which may start at any passage outside a set
`E` of edges, no two of which meet in a passage, and which is steady along the edges in `E`. -/
theorem exists_isUnimodalOn_steady (hW : D.IsCircleUnion π W)
    {E : Finset (Fin D.numCrossings × Fin 4)} (hE' : ∀ y ∈ E, D.resolve π y ∉ E)
    {x : Fin D.numCrossings × Fin 4} (hx : x ∈ W) (hxE : x ∉ E) :
    ∃ h, D.IsUnimodalOn π W h ∧ (∀ y ∈ W, h x ≤ h y) ∧
      (∀ y ∈ W, y ≠ x → y ≠ D.resolve π x → h (D.edge (D.resolve π x)) ≤ h y) ∧
      ∀ y ∈ W, y ∈ E → h (D.edge y) ≤ h y + 1 := by
  induction hn : W.card using Nat.strong_induction_on generalizing W x with
  | _ n ih =>
    obtain ⟨P, h, hP, hxP, hrel, hh, hfirst, -, hsecond, hsteady⟩ :=
      exists_isUnimodalOn_circle π x
    have hPW : P ⊆ W := fun y hy => (hW.mem_iff_of_rel (hrel y hy)).1 hx
    have hW' := hW.sdiff hP
    obtain ⟨h', hh', hs'⟩ : ∃ h', D.IsUnimodalOn π (W \ P) h' ∧
        ∀ y ∈ W \ P, y ∈ E → h' (D.edge y) ≤ h' y + 1 := by
      rcases (W \ P).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · exact ⟨fun _ => 0, ⟨by simp [he], by simp [he], fun m => by simp [he, cutCard]⟩, by simp⟩
      · obtain ⟨w, hw, hwE⟩ : ∃ w ∈ W \ P, w ∉ E := by
          by_cases hyE : y ∈ E
          exacts [⟨_, (hW' y hy).2, hE' y hyE⟩, ⟨y, hy, hyE⟩]
        obtain ⟨h', hh', -, -, hs'⟩ := ih (W \ P).card (hn ▸ card_lt_card
          ⟨sdiff_subset, fun hs => (mem_sdiff.1 (hs hx)).2 hxP⟩) hW' hw hwE rfl
        exact ⟨h', hh', hs'⟩
    refine ⟨D.stack P h h', ?_, fun y hy => ?_, fun y hy h1 h2 => ?_, fun y hy hyE => ?_⟩
    · have := hh.union hh' hP hW' disjoint_sdiff
      rwa [union_sdiff_of_subset hPW] at this
    · by_cases hyP : y ∈ P
      · rw [stack_of_mem hxP, stack_of_mem hyP]; exact hfirst y hyP
      · exact (stack_lt hxP hyP).le
    · have hz : D.edge (D.resolve π x) ∈ P := (hP _ (hP x hxP).2).1
      by_cases hyP : y ∈ P
      · rw [stack_of_mem hz, stack_of_mem hyP]; exact hsecond y hyP h1 h2
      · exact (stack_lt hz hyP).le
    · by_cases hyP : y ∈ P
      · rw [stack_of_mem hyP, stack_of_mem (hP y hyP).1]
        exact hsteady y hyP fun e => hxE (e ▸ hyE)
      · rw [stack_of_notMem hyP, stack_of_notMem fun e => hyP (hP.edge_mem.1 e)]
        have := hs' y (mem_sdiff.2 ⟨hy, hyP⟩) hyE
        omega

/-- Every union of circles has a unimodal height, which may start at any of its passages and
leave it by either end. -/
theorem exists_isUnimodalOn_start (hW : D.IsCircleUnion π W) {x : Fin D.numCrossings × Fin 4}
    (hx : x ∈ W) :
    ∃ h, D.IsUnimodalOn π W h ∧ (∀ y ∈ W, h x ≤ h y) ∧
      ∀ y ∈ W, y ≠ x → y ≠ D.resolve π x → h (D.edge (D.resolve π x)) ≤ h y :=
  (exists_isUnimodalOn_steady hW (E := ∅) (by simp) hx (notMem_empty x)).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- A unimodal height may also end at such a passage. -/
theorem exists_isUnimodalOn_finish (hW : D.IsCircleUnion π W)
    {E : Finset (Fin D.numCrossings × Fin 4)} (hE : ∀ y ∈ E, D.edge y ∈ E)
    (hE' : ∀ y ∈ E, D.resolve π y ∉ E) {x : Fin D.numCrossings × Fin 4} (hx : x ∈ W)
    (hxE : x ∉ E) :
    ∃ h, D.IsUnimodalOn π W h ∧ (∀ y ∈ W, h y ≤ h x) ∧
      (∀ y ∈ W, y ≠ x → y ≠ D.resolve π x → h y ≤ h (D.edge (D.resolve π x))) ∧
      ∀ y ∈ W, y ∈ E → h (D.edge y) ≤ h y + 1 := by
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := exists_isUnimodalOn_steady hW hE' hx hxE
  refine ⟨_, hh.reverse hW, fun y hy => Nat.sub_le_sub_left (h₁ y hy) _,
    fun y hy n₁ n₂ => Nat.sub_le_sub_left (h₂ y hy n₁ n₂) _, fun y hy hyE => ?_⟩
  have := h₃ (D.edge y) (hW y hy).1 (hE y hyE)
  rw [D.edge_edge] at this
  omega

/-- Every union of circles has a unimodal height. -/
theorem exists_isUnimodalOn (hW : D.IsCircleUnion π W) : ∃ h, D.IsUnimodalOn π W h := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨fun _ => 0, by simp, by simp, fun m => by simp [cutCard]⟩
  · obtain ⟨h, hh, -⟩ := exists_isUnimodalOn_start hW hx
    exact ⟨h, hh⟩

end UnorientedDiagram

end Canon
