/-
Products of factors with items and the sign of contracting crossings.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphContraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Products of factors with items, and crossings

A product of forms with the items of the action that make them up, signed by the sorting of the
action and by the parameters, does not depend on the order of the factors.  Where pairs of seam
insertions stand first in the action and each joins two neighbouring factors at the end, replacing
all these pairs of factors changes the sign by an explicit exponent.

## Main definitions

* `QuantisationTheory.BVBFV.itemValue`: the signed product.
* `QuantisationTheory.BVBFV.Crossing`: two factors joined by a pair of seam insertions, with what
  replaces them.
* `QuantisationTheory.BVBFV.crossingExponent`: the exponent.

## Main results

* `QuantisationTheory.BVBFV.itemSign_trans`, `QuantisationTheory.BVBFV.itemSign_append`
* `QuantisationTheory.BVBFV.itemValue_perm`
* `QuantisationTheory.BVBFV.itemSign_mul_dataSign_crossings`
* `QuantisationTheory.BVBFV.crossingExponent_ofFn`

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {J : Type*} [DecidableEq J]

/-- Sorting the items of the factors themselves costs nothing. -/
theorem itemSign_factorsItems (deg : J → ℤ) (F : List (ItemFactor J))
    (hnd : (factorsItems F).Nodup) : itemSign deg F (factorsItems F) = 1 :=
  sortingSign_eq_one (List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp only [hnd.idxOf_getElem]
    omega))

/-- **Sorting in two steps** through the order of other factors with the same items. -/
theorem itemSign_trans (deg : J → ℤ) {F G : List (ItemFactor J)} {act : List J}
    (hF : (factorsItems F).Nodup) (hG : (factorsItems G).Perm (factorsItems F))
    (hact : act.Perm (factorsItems F)) :
    itemSign deg F act = itemSign deg G act * itemSign deg F (factorsItems G) := by
  have hnd : act.Nodup := hact.nodup_iff.2 hF
  have hGn : (factorsItems G).Nodup := hG.nodup_iff.2 hF
  refine sortingSign_perm deg (hact.trans hG.symm)
    (hnd.map_on fun x hx y _ e => (List.idxOf_inj (hact.mem_iff.1 hx)).1 e)
    (hnd.map_on fun x hx y _ e =>
      (List.idxOf_inj ((hact.trans hG.symm).mem_iff.1 hx)).1 e)
    (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
  simp only [hGn.idxOf_getElem]
  omega

/-- **Two products side by side** are sorted separately. -/
theorem itemSign_append (deg : J → ℤ) {F G : List (ItemFactor J)} {a b : List J}
    (ha : a.Perm (factorsItems F)) (hb : b.Perm (factorsItems G))
    (hnd : (factorsItems (F ++ G)).Nodup) :
    itemSign deg (F ++ G) (a ++ b) = itemSign deg F a * itemSign deg G b := by
  simp only [factorsItems, List.flatMap_append] at hnd
  have hdis := (List.nodup_append.1 hnd).2.2
  have hf : ∀ z ∈ a, (factorsItems (F ++ G)).idxOf z = (factorsItems F).idxOf z := fun z hz => by
    simp [factorsItems, List.idxOf_append, show z ∈ F.flatMap Prod.snd from ha.mem_iff.1 hz]
  have hg : ∀ z ∈ b, (factorsItems (F ++ G)).idxOf z =
      (factorsItems F).length + (factorsItems G).idxOf z := fun z hz => by
    have hz' : z ∉ F.flatMap Prod.snd := fun h => hdis z h z (hb.mem_iff.1 hz) rfl
    simp [factorsItems, List.idxOf_append, hz']
    omega
  simp only [itemSign, keyed, List.map_append, sortingSign_append]
  rw [crossParity_eq_zero fun x hx y hy => ?_, Int.negOnePow_zero, mul_one]
  · congr 1
    · exact congrArg sortingSign (List.map_congr_left fun z hz => by rw [hf z hz])
    · exact sortingSign_congr_key deg b fun x hx y hy => by rw [hg x hx, hg y hy]; omega
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    have := List.idxOf_lt_length_of_mem (ha.mem_iff.1 hu)
    simp only [hf u hu, hg v hv]
    omega

/-- Exchanging two neighbouring factors in the sorting. -/
theorem itemSign_swap (deg : J → ℤ) (pre post : List (ItemFactor J)) (x y : ItemFactor J)
    {act : List J} (hnd : (factorsItems (pre ++ x :: y :: post)).Nodup)
    (hact : act.Perm (factorsItems (pre ++ x :: y :: post))) :
    itemSign deg (pre ++ x :: y :: post) act =
      ((x.2.map deg).sum * (y.2.map deg).sum).negOnePow *
        itemSign deg (pre ++ y :: x :: post) act := by
  have hp : (factorsItems (pre ++ y :: x :: post)).Perm (factorsItems (pre ++ x :: y :: post)) :=
    ((List.Perm.swap x y post).append_left pre).flatMap_right _
  rw [itemSign_trans deg hnd hp hact, mul_comm]
  congr 1
  set f := fun z => (factorsItems (pre ++ x :: y :: post)).idxOf z
  have hne : ∀ a ∈ keyed deg f y.2, ∀ b ∈ keyed deg f x.2, b.2 ≠ a.2 := by
    intro a ha b hb e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    have hvu : v = u := (List.idxOf_inj (by simp [factorsItems, hv])).1 e
    subst hvu
    simp only [factorsItems, List.flatMap_append, List.flatMap_cons] at hnd
    exact (List.nodup_append.1 (List.nodup_append.1 hnd).2.1).2.2 v hv v
      (List.mem_append_left _ hu) rfl
  have e := sortingSign_swap_blocks (keyed deg f (factorsItems pre)) (keyed deg f y.2)
    (keyed deg f x.2) (keyed deg f (factorsItems post)) hne
  have e' : keyed deg f (factorsItems (pre ++ y :: x :: post)) =
      keyed deg f (factorsItems pre) ++ (keyed deg f y.2 ++ (keyed deg f x.2 ++
        keyed deg f (factorsItems post))) := by
    simp [keyed, factorsItems]
  have e'' : keyed deg f (factorsItems (pre ++ x :: y :: post)) =
      keyed deg f (factorsItems pre) ++ (keyed deg f x.2 ++ (keyed deg f y.2 ++
        keyed deg f (factorsItems post))) := by
    simp [keyed, factorsItems]
  show sortingSign (keyed deg f (factorsItems (pre ++ y :: x :: post))) = _
  rw [e', e, ← e'', show sortingSign (keyed deg f (factorsItems (pre ++ x :: y :: post))) = 1 from
    itemSign_factorsItems deg _ hnd, mul_one]
  simp [degreeTotal, Function.comp_def, mul_comm]

/-- Exchanging two neighbouring factors in the sign of the parameters. -/
theorem dataSign_swap (dim : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ)))
    (x y : ℤ × Option (ℤ × ℕ)) (h : ∀ a ∈ x.2.toList, ∀ b ∈ y.2.toList, b.2 ≠ a.2) :
    dataSign dim (pre ++ x :: y :: post) =
      (x.1 * degreeTotal y.2.toList + y.1 * degreeTotal x.2.toList +
          degreeTotal x.2.toList * degreeTotal y.2.toList).negOnePow *
        dataSign dim (pre ++ y :: x :: post) := by
  have hperm : (dataItems (y :: x :: post)).Perm (dataItems (x :: y :: post)) :=
    (List.Perm.swap x y post).filterMap _
  rw [dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul, degreeTotal_perm hperm,
    crossParity_perm_right hperm]
  simp only [dataSign, dataItems_cons, degreeTotal_append, crossParity_append_right]
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (dataSign dim pre)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim post)
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  have e := congrArg (fun z : ℤ => (z : ZMod 2))
    (crossParity_add_crossParity x.2.toList y.2.toList h)
  have h2 : ∀ z : ZMod 2, 2 * z = 0 := by decide
  push_cast at e ⊢
  linear_combination (norm := ring_nf) e
  simp [show (2 : ZMod 2) = 0 from rfl]

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The product of the forms of a list of factors** with the sign of sorting the action into
their order and of moving their parameters out. -/
def itemValue (deg : J → ℤ) (dim : ℤ) (F : ι → ItemFactor J) (φ : ι → HomForm V) (act : List J)
    (L : List ι) {N : ℕ} (w : Fin N → V) : ℝ :=
  signValue (itemSign deg (L.map F) act * dataSign dim (factorsData (L.map F))) *
    wedgeValue (L.map φ) w

omit [DecidableEq J] in
/-- Exchanging two forms behind others. -/
theorem wedgeValue_swap_behind (a b : HomForm V) (post : List (HomForm V)) :
    ∀ (pre : List (HomForm V)) {N : ℕ} (w : Fin N → V),
      wedgeValue (pre ++ a :: b :: post) w =
        (-1) ^ (a.1 * b.1) * wedgeValue (pre ++ b :: a :: post) w
  | [], _, w => wedgeValue_swap a b post w
  | c :: pre, _, w => by
    refine wedgeValue_cons_congr c ?_ (fun M v => wedgeValue_swap_behind a b post pre v) w
    simp only [degreeSum_append, degreeSum]
    omega

/-- The signed product with two neighbours exchanged. -/
theorem itemValue_swap (deg : J → ℤ) (dim : ℤ) (F : ι → ItemFactor J) (φ : ι → HomForm V)
    {act : List J} {pre post : List ι} {x y : ι}
    (hnd : (factorsItems ((pre ++ x :: y :: post).map F)).Nodup)
    (hkey : ((dataItems (factorsData ((pre ++ x :: y :: post).map F))).map Prod.snd).Nodup)
    (hact : act.Perm (factorsItems ((pre ++ x :: y :: post).map F)))
    (hx : IsBalanced deg (F x)) (hy : IsBalanced deg (F y)) (hφx : ((φ x).1 : ℤ) = (F x).1.1)
    (hφy : ((φ y).1 : ℤ) = (F y).1.1) {N : ℕ} (w : Fin N → V) :
    itemValue deg dim F φ act (pre ++ x :: y :: post) w =
      itemValue deg dim F φ act (pre ++ y :: x :: post) w := by
  simp only [List.map_append, List.map_cons] at hnd hact hkey
  have hne : ∀ a ∈ (F x).1.2.toList, ∀ b ∈ (F y).1.2.toList, b.2 ≠ a.2 := by
    intro a ha b hb e
    simp only [List.map_append, dataItems_append, dataItems_cons] at hkey
    exact (List.nodup_append.1 (List.nodup_append.1 hkey).2.1).2.2 _ (List.mem_map_of_mem ha) _
      (List.mem_append_left _ (List.mem_map_of_mem hb)) e.symm
  have hi := itemSign_swap deg (pre.map F) (post.map F) (F x) (F y) hnd hact
  have hd := dataSign_swap dim ((pre.map F).map Prod.fst) ((post.map F).map Prod.fst) (F x).1
    (F y).1 hne
  simp only [itemValue, factorsData, List.map_append, List.map_cons, hi, hd,
    wedgeValue_swap_behind (φ x) (φ y) (post.map φ) (pre.map φ) w]
  rw [← signValue_negOnePow, ← mul_assoc, ← signValue_mul]
  congr 2
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (itemSign deg (pre.map F ++ F y :: F x :: post.map F) act)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow
    (dataSign dim ((pre.map F).map Prod.fst ++ (F y).1 :: (F x).1 :: (post.map F).map Prod.fst))
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  have ex : (((φ x).1 : ℕ) : ZMod 2) = ((F x).1.1 : ℤ) := by rw [← hφx, Int.cast_natCast]
  have ey : (((φ y).1 : ℕ) : ZMod 2) = ((F y).1.1 : ℤ) := by rw [← hφy, Int.cast_natCast]
  simp only [IsBalanced] at hx hy
  push_cast at hx hy ⊢
  rw [hx, hy, ex, ey]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- **The signed product does not depend on the order of the factors.** -/
theorem itemValue_perm (deg : J → ℤ) (dim : ℤ) (F : ι → ItemFactor J) (φ : ι → HomForm V)
    {act : List J} {L L' : List ι} (h : L.Perm L') (hnd : (factorsItems (L.map F)).Nodup)
    (hkey : ((dataItems (factorsData (L.map F))).map Prod.snd).Nodup)
    (hact : act.Perm (factorsItems (L.map F))) (hF : ∀ i ∈ L, IsBalanced deg (F i))
    (hφ : ∀ i ∈ L, ((φ i).1 : ℤ) = (F i).1.1) {N : ℕ} (w : Fin N → V) :
    itemValue deg dim F φ act L w = itemValue deg dim F φ act L' w := by
  suffices key : ∀ (L L' : List ι), L.Perm L' → ∀ pre : List ι,
      (factorsItems ((pre ++ L).map F)).Nodup →
      ((dataItems (factorsData ((pre ++ L).map F))).map Prod.snd).Nodup →
      act.Perm (factorsItems ((pre ++ L).map F)) →
      (∀ i ∈ L, IsBalanced deg (F i) ∧ ((φ i).1 : ℤ) = (F i).1.1) →
      itemValue deg dim F φ act (pre ++ L) w = itemValue deg dim F φ act (pre ++ L') w from
    key L L' h [] hnd hkey hact fun i hi => ⟨hF i hi, hφ i hi⟩
  intro L L' h
  induction h with
  | nil => exact fun _ _ _ _ _ => rfl
  | @cons z l₁ l₂ _ ih =>
    intro pre h₁ h₂ h₃ h₄
    simpa using ih (pre ++ [z]) (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
      fun i hi => h₄ i (List.mem_cons_of_mem _ hi)
  | @swap x y l =>
    intro pre h₁ h₂ h₃ h₄
    exact itemValue_swap deg dim F φ h₁ h₂ h₃ (h₄ y List.mem_cons_self).1
      (h₄ x (List.mem_cons_of_mem _ List.mem_cons_self)).1 (h₄ y List.mem_cons_self).2
      (h₄ x (List.mem_cons_of_mem _ List.mem_cons_self)).2 w
  | @trans l₁ l₂ l₃ p₁ _ ih₁ ih₂ =>
    intro pre h₁ h₂ h₃ h₄
    have hp : ((pre ++ l₁).map F).Perm ((pre ++ l₂).map F) := (p₁.append_left pre).map F
    rw [ih₁ pre h₁ h₂ h₃ h₄, ih₂ pre ((hp.flatMap_right _).nodup_iff.1 h₁)
      ((((hp.map Prod.fst).filterMap _).map Prod.snd).nodup_iff.1 h₂)
      (h₃.trans (hp.flatMap_right _)) fun i hi => h₄ i (p₁.mem_iff.2 hi)]

/-- Two factors joined by a pair of seam insertions, the one of the first the last of its items,
that of the second the first, with what replaces them. -/
structure Crossing (J : Type*) where
  /-- The data of the first factor. -/
  first : ℤ × Option (ℤ × ℕ)
  /-- Its other items. -/
  firstItems : List J
  /-- The insertion of the first factor. -/
  left : J
  /-- The data of the second factor. -/
  second : ℤ × Option (ℤ × ℕ)
  /-- The insertion of the second factor. -/
  right : J
  /-- Its other items. -/
  secondItems : List J
  /-- What replaces the two factors. -/
  merged : List (ItemFactor J)

/-- The two factors of a crossing. -/
def Crossing.opened (c : Crossing J) : List (ItemFactor J) :=
  [(c.first, c.firstItems ++ [c.left]), (c.second, c.right :: c.secondItems)]

/-- The pair of insertions of a crossing. -/
def Crossing.pair (c : Crossing J) : List J :=
  [c.left, c.right]

/-- A crossing over an integral of `n` dimensions: the degrees fit and the replacement has the
items and, up to the sign of one step, the parameters of both factors. -/
structure Crossing.IsValid (deg : J → ℤ) (n : ℤ) (c : Crossing J) : Prop where
  /-- The first factor is balanced. -/
  balanced_first : IsBalanced deg (c.first, c.firstItems ++ [c.left])
  /-- The second factor is balanced. -/
  balanced_second : IsBalanced deg (c.second, c.right :: c.secondItems)
  /-- The replacement is balanced. -/
  balanced_merged : ∀ f ∈ c.merged, IsBalanced deg f
  /-- The insertions have the degree of a point of the seam. -/
  degree : deg c.left + deg c.right = n
  /-- The replacement has the other items. -/
  items : factorsItems c.merged = c.firstItems ++ c.secondItems
  /-- It has `n` form degrees less. -/
  formDegree : ((factorsData c.merged).map Prod.fst).sum = c.first.1 + c.second.1 - n
  /-- The parameters of one step. -/
  data : ∀ (d : ℤ) (u v : List (ℤ × Option (ℤ × ℕ))),
    dataSign (d + n) (u ++ c.first :: c.second :: v) =
      (n * (degreeTotal (dataItems u) + degreeTotal c.first.2.toList +
          degreeTotal c.second.2.toList) + c.first.1 * degreeTotal c.second.2.toList).negOnePow *
        dataSign d (u ++ factorsData c.merged ++ v)

/-- The exponent of the sign of replacing crossings, one after the other from the first. -/
def crossingExponent (deg : J → ℤ) (n dim : ℤ) : List (Crossing J) → ℤ
  | [] => 0
  | c :: cs => n * (cs.map fun e => e.first.1 + e.second.1).sum +
      n * (dim + n * cs.length + (c.secondItems.map deg).sum) +
      c.first.1 * degreeTotal c.second.2.toList + crossingExponent deg n dim cs

omit [DecidableEq J] in
/-- The form degrees of open crossings. -/
theorem sum_fst_opened : ∀ cs : List (Crossing J),
    ((factorsData (cs.flatMap Crossing.opened)).map Prod.fst).sum =
      (cs.map fun e => e.first.1 + e.second.1).sum
  | [] => rfl
  | c :: cs => by
    have := sum_fst_opened cs
    simp only [factorsData, List.map_map] at this
    simp [factorsData, Crossing.opened, Function.comp_def] at this ⊢
    omega

/-- **All crossings replaced.** -/
theorem itemSign_mul_dataSign_crossings (deg : J → ℤ) (n : ℤ) :
    ∀ (cs : List (Crossing J)) (dim : ℤ) (pre : List (ItemFactor J)) (L : List J),
      (∀ c ∈ cs, c.IsValid deg n) → (∀ f ∈ pre, IsBalanced deg f) →
      (factorsItems (pre ++ cs.flatMap Crossing.opened)).Nodup →
      (cs.flatMap Crossing.pair ++ L).Perm (factorsItems (pre ++ cs.flatMap Crossing.opened)) →
      ((factorsData pre).map Prod.fst).sum +
          (cs.map fun c => c.first.1 + c.second.1 - n).sum = dim →
      itemSign deg (pre ++ cs.flatMap Crossing.opened) (cs.flatMap Crossing.pair ++ L) *
          dataSign (dim + n * cs.length) (factorsData (pre ++ cs.flatMap Crossing.opened)) =
        (crossingExponent deg n dim cs).negOnePow *
          (itemSign deg (pre ++ cs.flatMap Crossing.merged) L *
            dataSign dim (factorsData (pre ++ cs.flatMap Crossing.merged)))
  | [], dim, pre, L, _, _, _, _, _ => by simp [crossingExponent]
  | c :: cs, dim, pre, L, hv, hpre, hnd, hL, hdim => by
    have hc := hv c List.mem_cons_self
    set P := cs.flatMap Crossing.pair
    set O := cs.flatMap Crossing.opened
    have hopen : pre ++ (c :: cs).flatMap Crossing.opened =
        pre ++ (c.first, c.firstItems ++ [c.left]) :: (c.second, c.right :: c.secondItems) :: O := by
      simp [Crossing.opened, O]
    have hpair : (c :: cs).flatMap Crossing.pair ++ L = c.left :: c.right :: (P ++ L) := by
      simp [Crossing.pair, P]
    rw [hopen, hpair] at hL
    rw [hopen] at hnd
    have hO : ((factorsData O).map Prod.fst).sum =
        (cs.map fun e => e.first.1 + e.second.1).sum := sum_fst_opened cs
    have hsum : ∀ es : List (Crossing J), (es.map fun e => e.first.1 + e.second.1 - n).sum =
        (es.map fun e => e.first.1 + e.second.1).sum - n * es.length := fun es => by
      induction es with
      | nil => simp
      | cons e es ih => simp [ih, mul_add]; ring
    simp only [List.map_cons, List.sum_cons, hsum] at hdim
    have hstep := itemSign_mul_dataSign_contract deg (dim + n * cs.length) n (pre := pre)
      (post := O) (M := c.merged) (L := P ++ L) (qW := c.first.1) (pW := c.first.2)
      (qU := c.second.1) (pU := c.second.2) hpre hc.balanced_first hc.balanced_second hc.degree
      hc.items hc.data hnd hL (by rw [hO]; omega)
    rw [hO] at hstep
    have hitems : (factorsItems (pre ++ (c.first, c.firstItems ++ [c.left]) ::
        (c.second, c.right :: c.secondItems) :: O)).Perm
          (c.left :: c.right :: factorsItems (pre ++ c.merged ++ O)) := by
      have hm := hc.items
      simp only [factorsItems] at hm
      simp only [factorsItems, List.flatMap_append, List.flatMap_cons, hm, List.append_assoc,
        List.cons_append, List.nil_append]
      exact (List.perm_middle.append_left _).trans ((List.perm_middle.trans
        ((List.perm_middle.append_left _).trans List.perm_middle |>.cons _)))
    have hnd' : (factorsItems (pre ++ c.merged ++ O)).Nodup :=
      (List.nodup_cons.1 (List.nodup_cons.1 (hitems.nodup_iff.1 hnd)).2).2
    have hL' : (P ++ L).Perm (factorsItems (pre ++ c.merged ++ O)) :=
      ((hL.trans hitems).cons_inv).cons_inv
    have hrec := itemSign_mul_dataSign_crossings deg n cs dim (pre ++ c.merged) L
      (fun e he => hv e (List.mem_cons_of_mem _ he)) (fun f hf => by
        rcases List.mem_append.1 hf with hf | hf
        exacts [hpre f hf, hc.balanced_merged f hf]) hnd' hL' (by
        have := hc.formDegree
        simp only [factorsData] at this hdim ⊢
        simp only [List.map_append, List.sum_append, this, hsum]
        omega)
    have hlen : dim + n * ((c :: cs).length : ℕ) = dim + n * cs.length + n := by
      simp [mul_add]; ring
    rw [hopen, hpair, hlen, crossingExponent]
    have hflat : pre ++ c.merged ++ cs.flatMap Crossing.merged =
        pre ++ (c :: cs).flatMap Crossing.merged := by simp
    rw [hflat] at hrec
    refine mul_left_cancel (a := (n * (cs.map fun e => e.first.1 + e.second.1).sum).negOnePow)
      (hstep.trans ((congrArg (_ * ·) hrec).trans ?_))
    simp only [← mul_assoc, ← Int.negOnePow_add]
    congr 2
    refine negOnePow_congr_cast ?_
    push_cast
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl]

omit [DecidableEq J] in
/-- **The exponent in closed form**, up to an even number. -/
theorem crossingExponent_ofFn (deg : J → ℤ) (n dim : ℤ) :
    ∀ {k : ℕ} (c : Fin k → Crossing J),
      ((crossingExponent deg n dim (List.ofFn c) : ℤ) : ZMod 2) =
        ((n * ∑ j : Fin k, ((j : ℕ) : ℤ) * ((c j).first.1 + (c j).second.1 - n) + n * k * dim +
          ∑ j, (n * ((c j).secondItems.map deg).sum +
            (c j).first.1 * degreeTotal (c j).second.2.toList) : ℤ) : ZMod 2)
  | 0, _ => by simp [crossingExponent]
  | k + 1, c => by
    have ih := crossingExponent_ofFn deg n dim fun j => c j.succ
    have hn : ((List.ofFn fun j => c j.succ).map fun e => e.first.1 + e.second.1).sum =
        (∑ j : Fin k, ((c j.succ).first.1 + (c j.succ).second.1 - n)) + n * k := by
      simp [List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_sub_distrib]
      ring
    rw [List.ofFn_succ, crossingExponent, hn, Int.cast_add, ih, Fin.sum_univ_succ,
      Fin.sum_univ_succ, List.length_ofFn]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib, mul_add]
    push_cast
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl]

end QuantisationTheory.BVBFV
