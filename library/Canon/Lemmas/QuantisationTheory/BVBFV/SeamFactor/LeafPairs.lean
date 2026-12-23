/-
The components of one boundary vertex and its leaf in a sum over graphs with marked variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.PairSplit

/-!
# The leaves at boundary vertices of one field

A component of a boundary vertex of one field and a residual coordinate carried by it pairs two
variables.  In a sum over graphs the first free variable either lies in no such component or is
paired with another one.

## Main definitions

* `QuantisationTheory.BVBFV.leafPairing`: the value of a component on two variables.
* `QuantisationTheory.BVBFV.markedSum`: the sum over graphs with given variables in no component.

## Main results

* `QuantisationTheory.BVBFV.markedSum_cons`: the first free variable single or paired.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

universe u w

section Formal

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- A functional of one entry times a functional: one entry is taken out of the list. -/
theorem mul_entry_apply {φ : List W.Point → R} (h0 : φ [] = 0)
    (h2 : ∀ y y' m, φ (y :: y' :: m) = 0) (g : List W.Point → R) (l : List W.Point) :
    mul φ g l = ∑ j : Fin l.length,
      koszulSign R (W.listDegree (l.take j.1)) (W.degree (l.get j).1) *
        (φ [l.get j] * g (l.eraseIdx j.1)) := by
  induction l generalizing φ g with
  | nil => simp [h0]
  | cons a m ih =>
    rw [mul_cons, ih (φ := twist (W.degree a.1) φ) (by simp [twist, h0])
      (fun y y' m => by simp [twist, h2]) (insertion a g)]
    have h1 : insertion a φ = φ [a] • one := funext fun k => by
      rcases k with _ | ⟨y, k⟩
      · simp [insertion, one]
      · simp [insertion, one, h2]
    rw [h1, BVBFV.smul_mul', Pi.smul_apply, one_mul', smul_eq_mul]
    show _ = ∑ j : Fin (m.length + 1), _
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [GradedSpace.listDegree]) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [twist, insertion, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
      List.take_succ_cons, List.eraseIdx_cons_succ, GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, koszulSign_add_left]
    ring

end Formal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- The value of a component, the boundary field first. -/
def frontPairing (x z : (G.variables ι).Point) : StateRing :=
  match CompositeIndex.block? x.1, CompositeIndex.block? z.1 with
  | some (inA, [i]), none =>
      if CanPair inA i z then PowerSeries.C (pairWeight oN inA x z) else 0
  | _, _ => 0

/-- The value of a component on two variables in either order. -/
def leafPairing (x z : (G.variables ι).Point) : StateRing :=
  frontPairing oN x z +
    koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree z.1) *
      frontPairing oN z x

/-- The variables with the marks, as a sum over graphs. -/
def seamMarked (V : Interaction n M ι) (L : List ((G.variables ι).Point × PairMark)) : StateRing :=
  markedState V G oM oN (L.map Prod.fst)
    fun a => (L.get (Fin.cast (List.length_map _) a)).2

/-- The sum over the graphs in which the variables `ys` lie in no component. -/
def markedSum (V : Interaction n M ι) (ys l : List (G.variables ι).Point) : StateRing :=
  seamMarked oM oN V (ys.map (·, PairMark.single) ++ l.map (·, PairMark.free))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The two parameters of a component have total degree zero. -/
theorem frontPairing_parity (hdeg : ∀ r, G.deg r ≤ n + 1) (b : ℤ) (x z : (G.variables ι).Point) :
    koszulSign StateRing b ((G.variables ι).degree x.1 + (G.variables ι).degree z.1) *
      frontPairing oN x z = frontPairing oN x z := by
  unfold frontPairing
  split
  next inA i hx hz =>
    split_ifs with hc
    swap
    · rw [mul_zero]
    by_cases hq : variableFormDegree G x.1 + variableFormDegree G z.1 = n
    · suffices h : (G.variables ι).degree x.1 + (G.variables ι).degree z.1 = 0 by
        rw [h, koszulSign_zero_right, one_mul]
      obtain ⟨r, hr⟩ := hc
      have hr' := hdeg r
      obtain ⟨⟨b', i', r'⟩ | ⟨a, I, q⟩, v⟩ := x
      · simp [CompositeIndex.block?] at hx
      obtain ⟨j, v'⟩ := z
      obtain rfl : j = Sum.inl (!inA, i, r) := hr
      simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, hI⟩ := hx
      have e1 : (G.variables ι).degree (Sum.inr (a, I, q)) =
        compositeDegree n a I.1.length - (q : ℤ) := rfl
      cases a
      · have e2 : (G.variables ι).degree (Sum.inl (true, i, r)) = 1 - (G.deg r : ℤ) := rfl
        simp [variableFormDegree] at hq
        simp [e1, e2, hI, compositeDegree]
        omega
      · have e2 : (G.variables ι).degree (Sum.inl (false, i, r)) = (G.deg r : ℤ) - 2 := rfl
        simp [variableFormDegree] at hq
        simp [e1, e2, hI, compositeDegree]
        omega
    · have h0 : pairWeight oN inA x z = 0 := by
        rw [pairWeight, integral_pairTopForm_eq_zero hx hz oN hq, Complex.ofReal_zero, mul_zero,
          hbarMonomial_zero]
      rw [h0, map_zero, mul_zero]
  next => rw [mul_zero]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The two parameters of a component in either order have total degree zero. -/
theorem leafPairing_parity (hdeg : ∀ r, G.deg r ≤ n + 1) (b : ℤ) (x z : (G.variables ι).Point) :
    koszulSign StateRing b ((G.variables ι).degree x.1 + (G.variables ι).degree z.1) *
      leafPairing oN x z = leafPairing oN x z := by
  rw [leafPairing, mul_add, frontPairing_parity oN hdeg, mul_left_comm,
    add_comm ((G.variables ι).degree x.1) ((G.variables ι).degree z.1),
    frontPairing_parity oN hdeg]

variable {oM oN}

/-- The sums see the marked list alone. -/
theorem markedState_eq_seamMarked {l : List (G.variables ι).Point} {m : Fin l.length → PairMark}
    {L : List ((G.variables ι).Point × PairMark)} (h : L = (List.finRange l.length).map
      fun a => (l.get a, m a)) :
    markedState V G oM oN l m = seamMarked oM oN V L := by
  subst h
  refine (markedState_congr ?_ fun a => ?_).symm
  · rw [List.map_map]
    exact (List.map_get_finRange l).symm
  · simp

/-- The marks of a marked list. -/
def listMarks (L : List ((G.variables ι).Point × PairMark)) :
    Fin (L.map Prod.fst).length → PairMark :=
  fun a => (L.get (Fin.cast (List.length_map _) a)).2

/-- A marked list with one mark changed. -/
theorem markedState_update (L : List ((G.variables ι).Point × PairMark))
    (a : Fin (L.map Prod.fst).length) (c : PairMark) :
    markedState V G oM oN (L.map Prod.fst) (Function.update (listMarks L) a c) =
      seamMarked oM oN V (L.set a.1 ((L.map Prod.fst).get a, c)) := by
  refine markedState_eq_seamMarked (List.ext_getElem (by simp) fun j h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_set,
    Function.update_apply, Fin.ext_iff, listMarks, List.get_eq_getElem]
  split_ifs with e1 e2
  all_goals first | exact absurd e1.symm ‹_› | skip
  all_goals subst_vars
  all_goals simp_all

/-- A marked list with two marks changed. -/
theorem markedState_update_update (L : List ((G.variables ι).Point × PairMark))
    (a a' : Fin (L.map Prod.fst).length) (c : PairMark) :
    markedState V G oM oN (L.map Prod.fst)
        (Function.update (Function.update (listMarks L) a c) a' c) =
      seamMarked oM oN V ((L.set a.1 ((L.map Prod.fst).get a, c)).set a'.1
        ((L.map Prod.fst).get a', c)) := by
  refine markedState_eq_seamMarked (List.ext_getElem (by simp) fun j h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_set,
    Function.update_apply, Fin.ext_iff, listMarks, List.get_eq_getElem]
  split_ifs
  all_goals subst_vars
  all_goals simp_all

/-- **Exchanging two neighbours of a marked list.** -/
theorem seamMarked_swap (hdeg : ∀ r, G.deg r ≤ n + 1)
    (A B : List ((G.variables ι).Point × PairMark)) (u v : (G.variables ι).Point × PairMark) :
    seamMarked oM oN V (A ++ u :: v :: B) =
      koszulSign StateRing ((G.variables ι).degree u.1.1) ((G.variables ι).degree v.1.1) *
        seamMarked oM oN V (A ++ v :: u :: B) := by
  set e := swapPositions A B u v
  set e' := swapPositions (A.map Prod.fst) (B.map Prod.fst) u.1 v.1
  have hval : ∀ (a : Fin (A ++ u :: v :: B).length)
      (a' : Fin (A.map Prod.fst ++ u.1 :: v.1 :: B.map Prod.fst).length),
      a.1 = a'.1 → (e a).1 = (e' a').1 := fun a a' h => by
    simp only [e, e', swapPositions, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      Equiv.swap_apply_def, firstPlace, secondPlace, Fin.ext_iff, List.length_map, h]
    split_ifs <;> simp_all
  let m : Fin (A.map Prod.fst ++ u.1 :: v.1 :: B.map Prod.fst).length → PairMark := fun a =>
    ((A ++ u :: v :: B).get (Fin.cast (by simp) a)).2
  rw [show seamMarked oM oN V (A ++ u :: v :: B) = markedState V G oM oN
      (A.map Prod.fst ++ u.1 :: v.1 :: B.map Prod.fst) m from
        markedState_congr (by simp) fun a => rfl,
    markedState_append_swap hdeg]
  refine congrArg (_ * ·) ?_
  refine (markedState_congr (by simp) fun b => ?_).symm
  obtain ⟨b, rfl⟩ := e'.surjective b
  simp only [e', Equiv.symm_apply_apply, m]
  rw [← get_swapPositions A B u v (Fin.cast (by simp) b)]
  refine congrArg (fun c => ((A ++ v :: u :: B).get c).2) (Fin.ext ?_)
  exact (hval (Fin.cast (by simp) b) b rfl).symm

/-- An entry moves to the front. -/
theorem seamMarked_move_front (hdeg : ∀ r, G.deg r ≤ n + 1)
    (p A B : List ((G.variables ι).Point × PairMark)) (u : (G.variables ι).Point × PairMark) :
    seamMarked oM oN V (p ++ A ++ u :: B) =
      koszulSign StateRing ((G.variables ι).listDegree (A.map Prod.fst))
          ((G.variables ι).degree u.1.1) *
        seamMarked oM oN V (p ++ u :: (A ++ B)) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => simp [GradedSpace.listDegree]
  | append_singleton A a ih =>
    rw [show p ++ (A ++ [a]) ++ u :: B = (p ++ A) ++ a :: u :: B by simp,
      seamMarked_swap hdeg (p ++ A) B a u, ih (a :: B), ← mul_assoc,
      show A ++ [a] ++ B = A ++ a :: B by simp]
    congr 1
    simp only [GradedSpace.listDegree, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, koszulSign_add_left]
    ring

variable (hn : n ≠ 0) (hdeg : ∀ r, G.deg r ≤ n + 1) (hconv : FeynmanStateConverges V G oM oN)
include hn hdeg hconv

/-- The component of a boundary field first and a residual coordinate second. -/
theorem seamMarked_front_pair {inA : Bool} {i : ι} {x z : (G.variables ι).Point}
    (hx : CompositeIndex.block? x.1 = some (inA, [i])) (hz : CompositeIndex.block? z.1 = none)
    (L : List ((G.variables ι).Point × PairMark)) (hL : ∀ u ∈ L, u.2 ≠ PairMark.paired) :
    seamMarked oM oN V ((x, PairMark.paired) :: (z, PairMark.paired) :: L) =
      leafPairing oN x z * seamMarked oM oN V L := by
  classical
  have h : seamMarked oM oN V ((x, PairMark.paired) :: (z, PairMark.paired) :: L) =
      markedState V G oM oN (x :: z :: L.map Prod.fst)
        (pairMarks (x := x) (z := z) fun a => (L.get (Fin.cast (List.length_map _) a)).2) := by
    refine markedState_congr rfl fun a => ?_
    induction a using Fin.cases with
    | zero => rfl
    | succ a =>
      induction a using Fin.cases with
      | zero => rfl
      | succ a => rfl
  rw [h, markedState_pair_cons hx hz hn hdeg hconv fun a => hL _ (List.get_mem ..)]
  refine congrArg (· * _) ?_
  simp [leafPairing, frontPairing, hx, hz]

/-- **Two paired variables in front split off.** -/
theorem seamMarked_pair (x z : (G.variables ι).Point)
    (L : List ((G.variables ι).Point × PairMark)) (hL : ∀ u ∈ L, u.2 ≠ PairMark.paired) :
    seamMarked oM oN V ((x, PairMark.paired) :: (z, PairMark.paired) :: L) =
      leafPairing oN x z * seamMarked oM oN V L := by
  classical
  by_cases h1 : ∃ inA i, CompositeIndex.block? x.1 = some (inA, [i]) ∧
      CompositeIndex.block? z.1 = none
  · obtain ⟨inA, i, hx, hz⟩ := h1
    exact seamMarked_front_pair hn hdeg hconv hx hz L hL
  by_cases h2 : ∃ inA i, CompositeIndex.block? z.1 = some (inA, [i]) ∧
      CompositeIndex.block? x.1 = none
  · obtain ⟨inA, i, hz, hx⟩ := h2
    have hs := seamMarked_swap (V := V) (oM := oM) (oN := oN) hdeg [] L (x, PairMark.paired)
      (z, PairMark.paired)
    simp only [List.nil_append] at hs
    rw [hs, seamMarked_front_pair hn hdeg hconv hz hx L hL, ← mul_assoc]
    congr 1
    simp [leafPairing, frontPairing, hx, hz]
  have h0 : ∀ x z : (G.variables ι).Point, (¬ ∃ inA i, CompositeIndex.block? x.1 =
      some (inA, [i]) ∧ CompositeIndex.block? z.1 = none) → frontPairing oN x z = 0 :=
    fun x z h => by
      unfold frontPairing
      split
      next inA i hx hz => exact absurd ⟨inA, i, hx, hz⟩ h
      next => rfl
  rw [leafPairing, h0 x z h1, h0 z x h2, mul_zero, add_zero, zero_mul]
  ext1 K
  rw [seamMarked, markedState, PowerSeries.coeff_mk, map_zero]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  exfalso
  obtain ⟨hP, hR⟩ := (Finset.mem_filter.1 hP).2
  obtain ⟨c, hc, hlp⟩ := (hR (⟨0, by simp⟩ : Fin _)).2 (by simp)
  obtain rfl : c = (⟨1, by simp⟩ : Fin _) := by
    rcases c with ⟨_ | _ | c, hcl⟩
    · exact absurd hlp (not_isLeafPair_self hP _)
    · rfl
    · exact absurd hc (hL _ (List.get_mem L ⟨c, by simpa using hcl⟩))
  have hword : ∀ {u v : Fin (((x, PairMark.paired) :: (z, PairMark.paired) :: L).map
      Prod.fst).length}, IsLeafAt P u v → ∃ inA i,
        CompositeIndex.block? ((((x, PairMark.paired) :: (z, PairMark.paired) :: L).map
          Prod.fst).get v).1 = some (inA, [i]) ∧
        CompositeIndex.block? ((((x, PairMark.paired) :: (z, PairMark.paired) :: L).map
          Prod.fst).get u).1 = none := by
    rintro u v ⟨b, p, h1, hb, hpos⟩
    obtain ⟨⟨inA, I⟩, hI⟩ := Option.isSome_iff_exists.1 (isSome_block_boundaryPositions b)
    have hbl : blockAt G _ b = (inA, I) := by
      unfold blockAt
      rw [hI]
      rfl
    rw [hbl] at h1
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 h1
    exact ⟨inA, i, hpos ▸ hI, block_eq_none_of_isGraph hP _ _ hb⟩
  rcases hlp with h | h
  · exact h2 (hword h)
  · exact h1 (hword h)

/-- **The first free variable is single or in a component with a later one.** -/
theorem markedSum_cons (ys : List (G.variables ι).Point) (x : (G.variables ι).Point)
    (l : List (G.variables ι).Point) :
    markedSum oM oN V ys (x :: l) =
      markedSum oM oN V (ys ++ [x]) l +
        ∑ j : Fin l.length,
          koszulSign StateRing ((G.variables ι).listDegree (l.take j.1))
              ((G.variables ι).degree (l.get j).1) *
            (leafPairing oN x (l.get j) * markedSum oM oN V ys (l.eraseIdx j.1)) := by
  classical
  set A := ys.map (·, PairMark.single) with hA
  set B := l.map (·, PairMark.free) with hB
  set L := A ++ (x, PairMark.free) :: B with hLdef
  have hlA : A.length = ys.length := by simp [hA]
  have hlB : B.length = l.length := by simp [hB]
  have hlen : (L.map Prod.fst).length = ys.length + (l.length + 1) := by
    simp [hLdef, hlA, hlB]
  set a₀ : Fin (L.map Prod.fst).length := ⟨ys.length, by omega⟩
  have hm₀ : ∀ a : Fin (L.map Prod.fst).length,
      listMarks L a = if a.1 < ys.length then PairMark.single else PairMark.free := fun a => by
    simp only [listMarks, List.get_eq_getElem, Fin.val_cast, hLdef, List.getElem_append, hlA]
    split_ifs with h
    · simp [hA]
    · have hall : ∀ y ∈ (x, PairMark.free) :: B, y.2 = PairMark.free := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · rfl
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 (hB ▸ hy)
          rfl
      exact hall _ (List.getElem_mem _)
  have hget : ∀ a : Fin (L.map Prod.fst).length, (L.map Prod.fst).get a =
      if h : a.1 < ys.length then ys[a.1] else (x :: l)[a.1 - ys.length]'(by
        simp only [List.length_cons]; have := a.2; omega) := fun a => by
    simp only [List.get_eq_getElem, List.getElem_map, hLdef, List.getElem_append, hlA]
    split_ifs with h
    · simp [hA]
    · have hmap : ((x, PairMark.free) :: B).map Prod.fst = x :: l := by
        simp [hB, Function.comp_def]
      exact (List.getElem_map _).symm.trans (List.getElem_of_eq hmap (by
        have := a.2
        simp only [List.length_map, List.length_cons, hlB]
        omega))
  rw [show markedSum oM oN V ys (x :: l) = markedState V G oM oN (L.map Prod.fst) (listMarks L)
      from rfl,
    markedState_split (listMarks L) (fun a => by rw [hm₀]; split_ifs <;> simp) a₀
      (by simp [hm₀, a₀])]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [markedState_update, markedSum]
    refine congrArg _ ?_
    rw [hget, dif_neg (by simp [a₀])]
    simp only [a₀, Nat.sub_self, List.getElem_cons_zero]
    rw [show ys.length = A.length from hlA.symm, hLdef, List.set_append_right _ _ le_rfl]
    simp [hA, hB]
  · symm
    refine Finset.sum_bij (fun j _ => (⟨ys.length + 1 + j.1, by omega⟩ : Fin (L.map Prod.fst).length))
      (fun j _ => ?_) (fun j _ j' _ e => Fin.ext (by simpa [Fin.ext_iff] using e)) (fun c hc => ?_)
      fun j _ => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [a₀, Fin.ext_iff]; omega, ?_⟩
      rw [hm₀, if_neg (by simp; omega)]
    · obtain ⟨hne, hfree⟩ := (Finset.mem_filter.1 hc).2
      rw [hm₀] at hfree
      have h1 : ys.length ≤ c.1 := by
        by_contra h
        simp [not_le.1 h] at hfree
      have h2 : c.1 ≠ ys.length := fun e => hne (Fin.ext e)
      exact ⟨⟨c.1 - (ys.length + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · have hj : j.1 < l.length := j.2
      set z := l.get j
      set pre := (l.take j.1).map (·, PairMark.free) with hpre
      set post := (l.drop (j.1 + 1)).map (·, PairMark.free) with hpost
      have hBsplit : B = pre ++ (z, PairMark.free) :: post := by
        have hlsplit : l = l.take j.1 ++ z :: l.drop (j.1 + 1) := by
          rw [show z = l[j.1] from rfl, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
        rw [hB, hpre, hpost, ← List.map_cons (f := fun y => (y, PairMark.free)), ← List.map_append,
          ← hlsplit]
      have hlpre : pre.length = j.1 := by simp [hpre, hj.le]
      rw [markedState_update_update, hget, hget, dif_neg (by simp [a₀]), dif_neg (by simp; omega)]
      simp only [a₀, Nat.sub_self, List.getElem_cons_zero,
        show ys.length + 1 + j.1 - ys.length = j.1 + 1 by omega, List.getElem_cons_succ]
      rw [show l[j.1] = z from rfl, hLdef, show ys.length = A.length from hlA.symm,
        List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
        List.set_append_right _ _ (by omega), show A.length + 1 + j.1 - A.length = j.1 + 1 by omega,
        List.set_cons_succ, hBsplit, List.set_append_right _ _ (by omega), hlpre, Nat.sub_self,
        List.set_cons_zero,
        show A ++ (x, PairMark.paired) :: (pre ++ (z, PairMark.paired) :: post) =
          [] ++ A ++ (x, PairMark.paired) :: (pre ++ (z, PairMark.paired) :: post) from rfl,
        seamMarked_move_front hdeg [] A (pre ++ (z, PairMark.paired) :: post) (x, PairMark.paired),
        List.nil_append,
        show (x, PairMark.paired) :: (A ++ (pre ++ (z, PairMark.paired) :: post)) =
          [(x, PairMark.paired)] ++ (A ++ pre) ++ (z, PairMark.paired) :: post by simp,
        seamMarked_move_front hdeg [(x, PairMark.paired)] (A ++ pre) post (z, PairMark.paired),
        show [(x, PairMark.paired)] ++ (z, PairMark.paired) :: (A ++ pre ++ post) =
          (x, PairMark.paired) :: (z, PairMark.paired) :: (A ++ pre ++ post) from rfl,
        seamMarked_pair hn hdeg hconv x z _ (by
          simp only [hA, hpre, hpost, List.mem_append, List.mem_map]
          rintro u ((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> simp)]
      have hlist : seamMarked oM oN V (A ++ pre ++ post) =
          markedSum oM oN V ys (l.eraseIdx j.1) := by
        rw [markedSum, List.eraseIdx_eq_take_drop_succ, List.map_append, ← hA, ← hpre, ← hpost,
          List.append_assoc]
      have hsplit : (G.variables ι).listDegree ((A ++ pre).map Prod.fst) =
          (G.variables ι).listDegree ys + (G.variables ι).listDegree (l.take j.1) := by
        simp [hA, hpre, GradedSpace.listDegree, Function.comp_def]
      have hAdeg : (G.variables ι).listDegree (A.map Prod.fst) = (G.variables ι).listDegree ys := by
        simp [hA, Function.comp_def]
      rw [hlist, hsplit, hAdeg, koszulSign_add_left]
      set E := koszulSign StateRing ((G.variables ι).listDegree ys) ((G.variables ι).degree x.1)
      set E' := koszulSign StateRing ((G.variables ι).listDegree ys) ((G.variables ι).degree z.1)
      set C := koszulSign StateRing ((G.variables ι).listDegree (l.take j.1))
        ((G.variables ι).degree z.1)
      set T := markedSum oM oN V ys (l.eraseIdx j.1)
      have hp : E * E' * leafPairing oN x z = leafPairing oN x z := by
        rw [← koszulSign_add_right]
        exact leafPairing_parity oN hdeg _ x z
      linear_combination -(C * T) * hp

end QuantisationTheory.BVBFV
