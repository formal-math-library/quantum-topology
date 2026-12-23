import Canon.Lemmas.WFoam.StrandMap.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Cabling of strands

A map `f` from `m` strands to `n` strands says which of the `m` strands are parallel copies of
which of the `n`: a strand with several preimages is cabled, one with none is deleted. An arrow
diagram on `n` strands goes to the sum, over all ways to give every arrow end a strand in the
fibre of its strand, of the diagrams on `m` strands with the ends in their old order. A
relation goes to a sum of relations: the terms in which the moved end and the end next to which
it moves get different strands do not depend on the side and cancel. So this is an algebra map
`WFoamB.ArrowAlgebra.cable f : 𝒜ˢʷ(↑ₙ) → 𝒜ˢʷ(↑ₘ)`.

## Main definitions

* `WFoamB.StrandDiagram.IsLift`, `WFoamB.StrandDiagram.liftTo`: the ways to lift the ends and
  the lifted diagrams.
* `WFoamB.ArrowAlgebra.cable`: the cabling map.

## Main results

* `WFoamB.ArrowAlgebra.cable_of`: the value on a diagram.
* `WFoamB.ArrowAlgebra.cable_cable`, `cable_id`: cabling is functorial.
* `WFoamB.ArrowAlgebra.cable_placeHom`: cabling commutes with placing along a pullback square.
-/

namespace WFoamB

variable {n m k d : ℕ}

namespace StrandDiagram

/-- The letter of an end of one of `d` arrows. -/
def endOf (x : Fin d ⊕ Fin d) : ℕ ⊕ ℕ :=
  Sum.map Fin.val Fin.val x

theorem endOf_injective : Function.Injective (endOf (d := d)) :=
  Sum.map_injective.2 ⟨Fin.val_injective, Fin.val_injective⟩

/-- The strand that `L` gives to a letter, for a choice `L` of strands for the ends of `d`
arrows. -/
def liftAt (L : Fin d ⊕ Fin d → Fin m) : ℕ ⊕ ℕ → Option (Fin m)
  | Sum.inl a => if h : a < d then some (L (Sum.inl ⟨a, h⟩)) else none
  | Sum.inr a => if h : a < d then some (L (Sum.inr ⟨a, h⟩)) else none

@[simp] theorem liftAt_endOf (L : Fin d ⊕ Fin d → Fin m) (x : Fin d ⊕ Fin d) :
    liftAt L (endOf x) = some (L x) := by
  rcases x with a | a <;> simp [liftAt, endOf]

theorem exists_endOf {z : ℕ ⊕ ℕ} (h : Sum.elim id id z < d) :
    ∃ x : Fin d ⊕ Fin d, endOf x = z := by
  rcases z with a | a
  · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩

theorem endOf_mem_ends {D : StrandDiagram n} (hd : D.degree = d) (x : Fin d ⊕ Fin d) :
    endOf x ∈ ArrowWord.ends D.1 := by
  rw [ArrowWord.IsValid.mem_ends D.2]
  change _ < D.degree
  rw [hd]
  rcases x with a | a <;> exact a.2

theorem exists_strand_endOf {D : StrandDiagram n} (hd : D.degree = d) (x : Fin d ⊕ Fin d) :
    ∃ i, endOf x ∈ D.1 i := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 (endOf_mem_ends hd x)
  exact ⟨i, hi⟩

theorem exists_endOf_of_mem {D : StrandDiagram n} (hd : D.degree = d) {i : Fin n} {z : ℕ ⊕ ℕ}
    (hz : z ∈ D.1 i) : ∃ x : Fin d ⊕ Fin d, endOf x = z :=
  exists_endOf (hd ▸ ArrowWord.IsValid.lt D.2 hz)

variable (f : Fin m → Fin n)

/-- The choice `L` of strands lifts the diagram `D` along `f`: every end on strand `i` gets a
strand in the fibre of `i`. -/
def IsLift (L : Fin d ⊕ Fin d → Fin m) (D : StrandDiagram n) : Prop :=
  ∀ i, ∀ z ∈ D.1 i, (liftAt L z).map f = some i

instance (L : Fin d ⊕ Fin d → Fin m) (D : StrandDiagram n) : Decidable (IsLift f L D) := by
  unfold IsLift
  infer_instance

/-- The lifted diagram: strand `j` carries, in their order, the ends of the strand `f j` that
get the strand `j`. -/
def liftTo (L : Fin d ⊕ Fin d → Fin m) (D : StrandDiagram n) : StrandDiagram m :=
  ofWord fun j => (D.1 (f j)).filter fun z => decide (liftAt L z = some j)

variable {f}

theorem ends_liftTo_perm {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n} (h : IsLift f L D) :
    (ArrowWord.ends fun j => (D.1 (f j)).filter fun z => decide (liftAt L z = some j)).Perm
      (ArrowWord.ends D.1) := by
  have hn := ArrowWord.IsValid.nodup D.2
  refine (List.perm_ext_iff_of_nodup ?_ hn).2 fun z => ?_
  · unfold ArrowWord.ends
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, (List.nodup_finRange m).imp fun hab z ha hb => ?_⟩
    · refine List.Nodup.filter _ ?_
      exact (List.nodup_flatMap.1 hn).1 _ (List.mem_finRange _)
    · exact hab (Option.some.inj ((of_decide_eq_true (List.mem_filter.1 ha).2).symm.trans
        (of_decide_eq_true (List.mem_filter.1 hb).2)))
  · unfold ArrowWord.ends
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨j, hz, _⟩ => ⟨f j, hz⟩, fun ⟨i, hz⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 (h i z hz)
    exact ⟨j, hz, hj⟩

theorem liftTo_val {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n} (h : IsLift f L D) :
    (liftTo f L D).1 = fun j => (D.1 (f j)).filter fun z => decide (liftAt L z = some j) :=
  ofWord_val (ArrowWord.isValid_of_perm ((ends_liftTo_perm h).trans D.2)).2

theorem degree_liftTo {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n} (h : IsLift f L D) :
    (liftTo f L D).degree = D.degree := by
  unfold degree
  rw [liftTo_val h]
  exact (ArrowWord.isValid_of_perm ((ends_liftTo_perm h).trans D.2)).1

theorem liftTo_congr {L L' : Fin d ⊕ Fin d → Fin m} {D D' : StrandDiagram n}
    (h : ∀ j, ((D.1 (f j)).filter fun z => decide (liftAt L z = some j)) =
      (D'.1 (f j)).filter fun z => decide (liftAt L' z = some j)) :
    liftTo f L D = liftTo f L' D' :=
  congrArg ofWord (funext h)

/-! ### Moves -/

/-- The letters of a strand after a move. -/
theorem mem_flatMap_move_iff {x y z : ℕ ⊕ ℕ} (hne : x ≠ y) (below : Bool) (w : List (ℕ ⊕ ℕ)) :
    z ∈ w.flatMap (ArrowWord.move x y below) ↔ (z ≠ x ∧ z ∈ w) ∨ (z = x ∧ y ∈ w) := by
  induction w with
  | nil => simp
  | cons e t ih =>
    rw [List.flatMap_cons, List.mem_append, ih, List.mem_cons, List.mem_cons]
    unfold ArrowWord.move
    by_cases h1 : e = x
    · subst h1
      rw [if_pos rfl]
      by_cases hz : z = e <;> simp [hz, hne.symm]
    · rw [if_neg h1]
      by_cases h2 : e = y
      · subst h2
        rw [if_pos rfl]
        by_cases hz : z = x <;> cases below <;> simp [hz, hne]
      · rw [if_neg h2]
        by_cases hz : z = x <;> simp [hz, Ne.symm h1, Ne.symm h2]

/-- Moving an end and then moving it again is moving it once. -/
theorem reattach_reattach (D : StrandDiagram n) {x y y' : ℕ ⊕ ℕ} (hx : x ∈ ArrowWord.ends D.1)
    (hy : y ∈ ArrowWord.ends D.1) (hy' : y' ∈ ArrowWord.ends D.1) (hne : x ≠ y) (hne' : x ≠ y')
    (b b' : Bool) : (D.reattach x y b).reattach x y' b' = D.reattach x y' b' := by
  have hp : (ArrowWord.ends (D.reattach x y b).1).Perm (ArrowWord.ends D.1) := by
    rw [reattach_val D hx hy hne]
    unfold ArrowWord.ends
    rw [← List.flatMap_assoc]
    exact ArrowWord.flatMap_move_perm (ArrowWord.IsValid.nodup D.2) hx hy hne b
  apply Subtype.ext
  rw [reattach_val _ (hp.mem_iff.2 hx) (hp.mem_iff.2 hy') hne', reattach_val D hx hy hne,
    reattach_val D hx hy' hne']
  funext i
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  have e0 : ArrowWord.move x y' b' x = [] := if_pos rfl
  by_cases h1 : e = x
  · subst h1
    rw [e0, show ArrowWord.move e y b e = [] from if_pos rfl]
    rfl
  · by_cases h2 : e = y
    · subst h2
      rw [show ArrowWord.move x e b e = if b then [x, e] else [e, x] by
        rw [ArrowWord.move, if_neg h1, if_pos rfl]]
      cases b <;> simp [e0]
    · rw [show ArrowWord.move x y b e = [e] by rw [ArrowWord.move, if_neg h1, if_neg h2]]
      simp

/-- The condition to lift a diagram at all ends but `x`. -/
def IsLiftOff (f : Fin m → Fin n) (x : Fin d ⊕ Fin d) (L : Fin d ⊕ Fin d → Fin m)
    (D : StrandDiagram n) : Prop :=
  ∀ i, ∀ z ∈ D.1 i, z ≠ endOf x → (liftAt L z).map f = some i

instance (x : Fin d ⊕ Fin d) (L : Fin d ⊕ Fin d → Fin m) (D : StrandDiagram n) :
    Decidable (IsLiftOff f x L D) := by
  unfold IsLiftOff
  infer_instance

theorem isLift_reattach_iff {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n} (hd : D.degree = d)
    {x y : Fin d ⊕ Fin d} (hne : x ≠ y) (below : Bool) :
    IsLift f L (D.reattach (endOf x) (endOf y) below) ↔
      IsLiftOff f x L D ∧ f (L x) = f (L y) := by
  have hne' : endOf x ≠ endOf y := fun h => hne (endOf_injective h)
  unfold IsLift IsLiftOff
  rw [reattach_val D (endOf_mem_ends hd x) (endOf_mem_ends hd y) hne']
  obtain ⟨j, hj⟩ := exists_strand_endOf hd y
  simp only [mem_flatMap_move_iff hne']
  constructor
  · intro h
    refine ⟨fun i z hz hzx => h i z (Or.inl ⟨hzx, hz⟩), ?_⟩
    have h1 := h j (endOf x) (Or.inr ⟨rfl, hj⟩)
    have h2 := h j (endOf y) (Or.inl ⟨hne'.symm, hj⟩)
    rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1 h2
    rw [h1, h2]
  · rintro ⟨h, hxy⟩ i z (⟨hzx, hz⟩ | ⟨rfl, hy⟩)
    · exact h i z hz hzx
    · have h2 := h i (endOf y) hy hne'.symm
      rw [liftAt_endOf] at h2 ⊢
      rw [Option.map_some] at h2 ⊢
      rw [hxy, h2]

/-- A move to a target with the same lift is the move of the lifted diagram; the mover may have
had another lift. -/
theorem liftTo_reattach {L L' : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n}
    (hd : D.degree = d) {x y : Fin d ⊕ Fin d} (hne : x ≠ y) (below : Bool) (hL : IsLift f L D)
    (heq : ∀ z, z ≠ x → L' z = L z) (hxy : L' x = L' y) :
    liftTo f L' (D.reattach (endOf x) (endOf y) below) =
      (liftTo f L D).reattach (endOf x) (endOf y) below := by
  have hne' : endOf x ≠ endOf y := fun h => hne (endOf_injective h)
  have hoff : IsLiftOff f x L' D := fun i z hz hzx => by
    obtain ⟨w, rfl⟩ := exists_endOf_of_mem hd hz
    rw [liftAt_endOf, heq w fun h => hzx (h ▸ rfl), ← liftAt_endOf]
    exact hL i _ hz
  have hL' : IsLift f L' (D.reattach (endOf x) (endOf y) below) :=
    (isLift_reattach_iff hd hne below).2 ⟨hoff, by rw [hxy]⟩
  have hd' : (liftTo f L D).degree = d := (degree_liftTo hL).trans hd
  apply Subtype.ext
  rw [liftTo_val hL', reattach_val _ (endOf_mem_ends hd' x) (endOf_mem_ends hd' y) hne',
    liftTo_val hL, reattach_val D (endOf_mem_ends hd x) (endOf_mem_ends hd y) hne']
  funext j
  beta_reduce
  have hlt : ∀ z ∈ D.1 (f j), ∃ w : Fin d ⊕ Fin d, endOf w = z := fun z hz =>
    exists_endOf_of_mem hd hz
  generalize D.1 (f j) = u at hlt ⊢
  induction u with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.filter_append, ih fun z hz => hlt z (List.mem_cons_of_mem _ hz)]
    obtain ⟨w, rfl⟩ := hlt e List.mem_cons_self
    have hmx : ArrowWord.move (endOf x) (endOf y) below (endOf x) = [] := if_pos rfl
    by_cases h1 : w = x
    · subst h1
      rw [hmx, List.filter_cons]
      split_ifs
      · rw [List.flatMap_cons, hmx]
        rfl
      · rfl
    · have h1' : endOf w ≠ endOf x := fun h => h1 (endOf_injective h)
      rw [List.filter_cons]
      simp only [liftAt_endOf]
      by_cases h2 : w = y
      · subst h2
        have hmy : ArrowWord.move (endOf x) (endOf w) below (endOf w) =
            if below then [endOf x, endOf w] else [endOf w, endOf x] := by
          rw [ArrowWord.move, if_neg h1', if_pos rfl]
        by_cases hj : L w = j <;> cases below <;>
          simp [hmy, heq w h1, hxy, hj]
      · have h2' : endOf w ≠ endOf y := fun h => h2 (endOf_injective h)
        have hmw : ArrowWord.move (endOf x) (endOf y) below (endOf w) = [endOf w] := by
          rw [ArrowWord.move, if_neg h1', if_neg h2']
        rw [hmw]
        by_cases hj : L w = j
        · rw [if_pos (by simpa using hj), List.flatMap_cons, hmw]
          simp [heq w h1, hj]
        · rw [if_neg (by simpa using hj)]
          simp [heq w h1, hj]

/-- When mover and target get different strands, the side does not matter. -/
theorem liftTo_reattach_sides {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n}
    (hd : D.degree = d) {x y : Fin d ⊕ Fin d} (hne : x ≠ y) (hxy : L x ≠ L y) :
    liftTo f L (D.reattach (endOf x) (endOf y) true) =
      liftTo f L (D.reattach (endOf x) (endOf y) false) := by
  have hne' : endOf x ≠ endOf y := fun h => hne (endOf_injective h)
  refine liftTo_congr fun j => ?_
  rw [reattach_val D (endOf_mem_ends hd x) (endOf_mem_ends hd y) hne',
    reattach_val D (endOf_mem_ends hd x) (endOf_mem_ends hd y) hne', List.filter_flatMap,
    List.filter_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  unfold ArrowWord.move
  split_ifs <;> first
    | rfl
    | (by_cases hj : L x = j
       · have : L y ≠ j := fun h => hxy (hj.trans h.symm)
         simp [hj, this]
       · simp [hj, List.filter_cons])

end StrandDiagram

namespace ArrowAlgebra

open StrandDiagram

variable {K : Type*} [Field K] {f : Fin m → Fin n}

variable (K f) in
/-- The sum of the lifts of a diagram along `f`, for the ends of `d` arrows. -/
noncomputable def liftSum (d : ℕ) (D : StrandDiagram n) : ArrowAlgebra K m :=
  ∑ L ∈ Finset.univ.filter (fun L : Fin d ⊕ Fin d → Fin m => IsLift f L D), of K (liftTo f L D)

/-- The difference of the two sides of a move: the lifts with mover and target on one strand. -/
theorem liftSum_reattach_sub {D : StrandDiagram n} (hd : D.degree = d) {x y : Fin d ⊕ Fin d}
    (hne : x ≠ y) :
    liftSum K f d (D.reattach (endOf x) (endOf y) true) -
        liftSum K f d (D.reattach (endOf x) (endOf y) false) =
      ∑ L ∈ Finset.univ.filter (fun L : Fin d ⊕ Fin d → Fin m =>
          IsLiftOff f x L D ∧ L x = L y),
        (of K (liftTo f L (D.reattach (endOf x) (endOf y) true)) -
          of K (liftTo f L (D.reattach (endOf x) (endOf y) false))) := by
  unfold liftSum
  simp only [isLift_reattach_iff hd hne]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (fun L hL => ?_) fun L hL hL' => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
    exact ⟨hL.1, by rw [hL.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL hL'
    rw [liftTo_reattach_sides hd hne fun h => hL' ⟨hL.1, h⟩, sub_self]

/-- The terms of `liftSum_reattach_sub` as moves of one diagram. -/
theorem liftTo_reattach_of_isLiftOff {D : StrandDiagram n} (hd : D.degree = d)
    {x y z : Fin d ⊕ Fin d} (hxy : x ≠ y) (hxz : x ≠ z) {L L' : Fin d ⊕ Fin d → Fin m}
    (h : IsLiftOff f x L D) (hL : L x = L y) (heq : ∀ w, w ≠ x → L' w = L w) (hL' : L' x = L' z)
    (below : Bool) :
    liftTo f L' (D.reattach (endOf x) (endOf z) below) =
      (liftTo f L (D.reattach (endOf x) (endOf y) true)).reattach (endOf x) (endOf z) below ∧
      (liftTo f L (D.reattach (endOf x) (endOf y) true)).degree = d := by
  have hxy' : endOf x ≠ endOf y := fun e => hxy (endOf_injective e)
  have hd' : (D.reattach (endOf x) (endOf y) true).degree = d :=
    (degree_reattach_eq D (endOf_mem_ends hd x) (endOf_mem_ends hd y) hxy' true).trans hd
  have hl : IsLift f L (D.reattach (endOf x) (endOf y) true) :=
    (isLift_reattach_iff hd hxy true).2 ⟨h, by rw [hL]⟩
  refine ⟨?_, (degree_liftTo hl).trans hd'⟩
  rw [← liftTo_reattach hd' hxz below hl heq hL', reattach_reattach D (endOf_mem_ends hd x)
    (endOf_mem_ends hd y) (endOf_mem_ends hd z) hxy' fun e => hxz (endOf_injective e)]

theorem respects_cable (f : Fin m → Fin n) :
    Respects K fun D : StrandDiagram n => liftSum K f D.degree D := by
  have hdeg : ∀ (D : StrandDiagram n) (d : ℕ), D.degree = d → ∀ x y : Fin d ⊕ Fin d, x ≠ y →
      ∀ below, liftSum K f (D.reattach (endOf x) (endOf y) below).degree
          (D.reattach (endOf x) (endOf y) below) =
        liftSum K f d (D.reattach (endOf x) (endOf y) below) := fun D d hd x y hne below => by
    rw [degree_reattach_eq D (endOf_mem_ends hd x) (endOf_mem_ends hd y)
      (fun e => hne (endOf_injective e)), hd]
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · have hd : D'.degree = D.degree := by
      unfold degree
      rw [h, ArrowWord.degree_rename]
    rw [hd]
    generalize hD : D.degree = d at hd
    -- the bijection of the ends
    have hmap : ∀ x : Fin d ⊕ Fin d, ∃ i, Sum.map σ σ (endOf x) ∈ D'.1 i ∧ endOf x ∈ D.1 i :=
      fun x => by
        obtain ⟨i, hi⟩ := exists_strand_endOf hD x
        exact ⟨i, by rw [h]; exact List.mem_map_of_mem hi, hi⟩
    have hlt : ∀ a : Fin d, σ a.1 < d := fun a => by
      obtain ⟨i, hi, -⟩ := hmap (Sum.inl a)
      have := ArrowWord.IsValid.lt D'.2 hi
      change σ a.1 < D'.degree at this
      omega
    have hnd : (ArrowWord.ends D.1).map (Sum.map σ σ) = ArrowWord.ends D'.1 := by
      unfold ArrowWord.ends
      rw [h, List.map_flatMap]
      rfl
    let e : Fin d → Fin d := fun a => ⟨σ a.1, hlt a⟩
    have he : Function.Injective e := fun a b hab => by
      have hn : ((ArrowWord.ends D.1).map (Sum.map σ σ)).Nodup := hnd ▸ ArrowWord.IsValid.nodup D'.2
      have := List.inj_on_of_nodup_map hn (endOf_mem_ends hD (Sum.inl a))
        (endOf_mem_ends hD (Sum.inl b))
        (congrArg Sum.inl (congrArg Fin.val hab : σ a.1 = σ b.1))
      exact Sum.inl_injective (endOf_injective this)
    let E : Fin d ⊕ Fin d ≃ Fin d ⊕ Fin d :=
      Equiv.sumCongr (Equiv.ofBijective e he.bijective_of_finite)
        (Equiv.ofBijective e he.bijective_of_finite)
    have hat : ∀ (L : Fin d ⊕ Fin d → Fin m) (x : Fin d ⊕ Fin d),
        liftAt L (Sum.map σ σ (endOf x)) = some (L (E x)) := fun L x => by
      rw [← liftAt_endOf L (E x)]
      congr 1
      rcases x with a | a <;> rfl
    have hiff : ∀ L, IsLift f L D' ↔ IsLift f (L ∘ E) D := fun L => by
      unfold IsLift
      rw [h]
      refine forall_congr' fun i => ⟨fun hL z hz => ?_, fun hL z hz => ?_⟩
      · obtain ⟨x, rfl⟩ := exists_endOf_of_mem hD hz
        rw [liftAt_endOf, Function.comp_apply, ← hat]
        exact hL _ (List.mem_map_of_mem hz)
      · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem hD hz'
        rw [hat, ← Function.comp_apply (f := L), ← liftAt_endOf]
        exact hL _ hz'
    unfold liftSum
    symm
    refine Finset.sum_equiv (Equiv.arrowCongr E.symm (Equiv.refl _))
      (fun L => ?_) fun L hL => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff L
    · have hL' := (Finset.mem_filter.1 hL).2
      refine (of_eq_of_rename' σ ?_).symm
      change (liftTo f L D').1 = ArrowWord.rename σ (liftTo f (L ∘ E) D).1
      rw [liftTo_val hL', liftTo_val ((hiff L).1 hL'), h]
      funext j
      change ((D.1 (f j)).map (Sum.map σ σ)).filter _ = List.map _ _
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun z hz => ?_)
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem hD hz
      simp [hat]
  all_goals simp only [sumTerms, StrandDiagram.tcTerms, StrandDiagram.fourTTerms,
    StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_one, one_smul, Int.cast_neg, neg_smul, ← sub_eq_add_neg]
  · let x : Fin D.degree ⊕ Fin D.degree := Sum.inl ⟨a, ha⟩
    let y : Fin D.degree ⊕ Fin D.degree := Sum.inl ⟨b, hb⟩
    have hne : x ≠ y := fun e => hab (congrArg Fin.val (Sum.inl.inj e))
    change liftSum K f (D.reattach (endOf x) (endOf y) true).degree
        (D.reattach (endOf x) (endOf y) true) -
      liftSum K f (D.reattach (endOf x) (endOf y) false).degree
        (D.reattach (endOf x) (endOf y) false) = 0
    rw [hdeg D _ rfl x y hne, hdeg D _ rfl x y hne, liftSum_reattach_sub rfl hne]
    refine Finset.sum_eq_zero fun L hL => ?_
    obtain ⟨hoff, hxy⟩ := (Finset.mem_filter.1 hL).2
    obtain ⟨e1, hd'⟩ := liftTo_reattach_of_isLiftOff rfl hne hne hoff hxy (fun _ _ => rfl) hxy true
    obtain ⟨e2, -⟩ := liftTo_reattach_of_isLiftOff rfl hne hne hoff hxy (fun _ _ => rfl) hxy false
    rw [e1, e2]
    have h := (respects_of (K := K)).tc _ a b (by rwa [hd']) (by rwa [hd']) hab
    simpa [sumTerms, StrandDiagram.tcTerms, sub_eq_add_neg, x, y, endOf] using h
  · let x : Fin D.degree ⊕ Fin D.degree := Sum.inr ⟨a, ha⟩
    let y : Fin D.degree ⊕ Fin D.degree := Sum.inl ⟨b, hb⟩
    let z : Fin D.degree ⊕ Fin D.degree := Sum.inr ⟨b, hb⟩
    have hxy : x ≠ y := Sum.inr_ne_inl
    have hxz : x ≠ z := fun e => hab (congrArg Fin.val (Sum.inr.inj e))
    rw [← add_assoc]
    change liftSum K f (D.reattach (endOf x) (endOf y) true).degree
        (D.reattach (endOf x) (endOf y) true) +
      -liftSum K f (D.reattach (endOf x) (endOf y) false).degree
        (D.reattach (endOf x) (endOf y) false) +
      (liftSum K f (D.reattach (endOf x) (endOf z) true).degree
        (D.reattach (endOf x) (endOf z) true) -
      liftSum K f (D.reattach (endOf x) (endOf z) false).degree
        (D.reattach (endOf x) (endOf z) false)) = 0
    rw [← sub_eq_add_neg, hdeg D _ rfl x y hxy, hdeg D _ rfl x y hxy, hdeg D _ rfl x z hxz,
      hdeg D _ rfl x z hxz, liftSum_reattach_sub rfl hxy, liftSum_reattach_sub rfl hxz]
    have hoff : ∀ (L : Fin D.degree ⊕ Fin D.degree → Fin m) (v : Fin m),
        IsLiftOff f x L D → IsLiftOff f x (Function.update L x v) D := fun L v hL i w hw hwx => by
      obtain ⟨u, rfl⟩ := exists_endOf_of_mem rfl hw
      rw [liftAt_endOf, Function.update_of_ne fun e : u = x => hwx (e ▸ rfl), ← liftAt_endOf]
      exact hL i _ hw hwx
    rw [add_comm, ← Finset.sum_nbij' (fun L => Function.update L x (L z))
      (fun L => Function.update L x (L y)) (s := Finset.univ.filter
        fun L : Fin D.degree ⊕ Fin D.degree → Fin m => IsLiftOff f x L D ∧ L x = L y)
      (fun L hL => ?_) (fun L hL => ?_) (fun L hL => ?_) (fun L hL => ?_) (fun _ _ => rfl),
      add_comm, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun L hL => ?_
      obtain ⟨hoffL, hL'⟩ := (Finset.mem_filter.1 hL).2
      have eq1 := fun below =>
        (liftTo_reattach_of_isLiftOff rfl hxy hxy hoffL hL' (fun _ _ => rfl) hL' below)
      have eq2 := fun below => (liftTo_reattach_of_isLiftOff rfl hxy hxz hoffL hL'
        (L' := Function.update L x (L z)) (fun w hw => Function.update_of_ne hw _ _)
        (by rw [Function.update_self, Function.update_of_ne hxz.symm]) below).1
      rw [(eq1 true).1, (eq1 false).1, eq2, eq2]
      have hd' := (eq1 true).2
      have h := (respects_of (K := K)).fourT _ a b (by rwa [hd']) (by rwa [hd']) hab
      simpa [sumTerms, StrandDiagram.fourTTerms, sub_eq_add_neg, add_assoc, x, y, z, endOf] using h
    all_goals obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hL).2
    · simpa [Function.update_of_ne hxz.symm] using hoff L _ h1
    · simpa [Function.update_of_ne hxy.symm] using hoff L _ h1
    · rw [Function.update_idem, Function.update_of_ne hxy.symm, ← h2, Function.update_eq_self]
    · rw [Function.update_idem, Function.update_of_ne hxz.symm, ← h2, Function.update_eq_self]
  · let x : Fin D.degree ⊕ Fin D.degree := Sum.inr ⟨a, ha⟩
    let y : Fin D.degree ⊕ Fin D.degree := Sum.inl ⟨a, ha⟩
    have hne : x ≠ y := Sum.inr_ne_inl
    change liftSum K f (D.reattach (endOf x) (endOf y) true).degree
        (D.reattach (endOf x) (endOf y) true) -
      liftSum K f (D.reattach (endOf x) (endOf y) false).degree
        (D.reattach (endOf x) (endOf y) false) = 0
    rw [hdeg D _ rfl x y hne, hdeg D _ rfl x y hne, liftSum_reattach_sub rfl hne]
    refine Finset.sum_eq_zero fun L hL => ?_
    obtain ⟨hoff, hxy⟩ := (Finset.mem_filter.1 hL).2
    obtain ⟨e1, hd'⟩ := liftTo_reattach_of_isLiftOff rfl hne hne hoff hxy (fun _ _ => rfl) hxy true
    obtain ⟨e2, -⟩ := liftTo_reattach_of_isLiftOff rfl hne hne hoff hxy (fun _ _ => rfl) hxy false
    rw [e1, e2]
    have h := (respects_of (K := K)).ri _ a (by rwa [hd'])
    simpa [sumTerms, StrandDiagram.riTerms, sub_eq_add_neg, x, y, endOf] using h

variable (K) in
/-- The cabling along `f`, linearly. -/
noncomputable def cableLin (f : Fin m → Fin n) : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K m :=
  lift _ (respects_cable f)

theorem cableLin_of (f : Fin m → Fin n) (D : StrandDiagram n) {d : ℕ} (hd : D.degree = d) :
    cableLin K f (of K D) = liftSum K f d D := by
  subst hd
  exact lift_of _ _ D

theorem liftSum_stack (f : Fin m → Fin n) (D E : StrandDiagram n) :
    liftSum K f (D.degree + E.degree) (stack D E) =
      liftSum K f D.degree D * liftSum K f E.degree E := by
  unfold liftSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hsplit : ∀ (L : Fin (D.degree + E.degree) ⊕ Fin (D.degree + E.degree) → Fin m),
      (∀ i, ∀ z ∈ D.1 i, liftAt (L ∘ Sum.map (Fin.castAdd _) (Fin.castAdd _)) z = liftAt L z) ∧
      ∀ i, ∀ z ∈ E.1 i, liftAt (L ∘ Sum.map (Fin.natAdd _) (Fin.natAdd _)) z =
        liftAt L (Sum.map (· + D.degree) (· + D.degree) z) := by
    intro L
    constructor <;> intro i z hz <;> obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz <;>
      rw [liftAt_endOf] <;> symm <;> refine Eq.trans (congrArg (liftAt L) ?_) (liftAt_endOf L _) <;>
      rcases x with a | a <;> simp [endOf, Nat.add_comm]
  have hiff : ∀ L : Fin (D.degree + E.degree) ⊕ Fin (D.degree + E.degree) → Fin m,
      IsLift f L (stack D E) ↔
      IsLift f (L ∘ Sum.map (Fin.castAdd _) (Fin.castAdd _)) D ∧
        IsLift f (L ∘ Sum.map (Fin.natAdd _) (Fin.natAdd _)) E := by
    intro L
    unfold IsLift
    rw [stack_val]
    simp only [List.mem_append, List.mem_map]
    constructor
    · intro h
      exact ⟨fun i z hz => by rw [(hsplit L).1 i z hz]; exact h i z (Or.inl hz),
        fun i z hz => by rw [(hsplit L).2 i z hz]; exact h i _ (Or.inr ⟨z, hz, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ i z (hz | ⟨w, hw, rfl⟩)
      · rw [← (hsplit L).1 i z hz]; exact h1 i z hz
      · rw [← (hsplit L).2 i w hw]; exact h2 i w hw
  refine Finset.sum_nbij'
    (fun L => (L ∘ Sum.map (Fin.castAdd _) (Fin.castAdd _),
      L ∘ Sum.map (Fin.natAdd _) (Fin.natAdd _)))
    (fun p => Sum.elim (Fin.addCases (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl))
      (Fin.addCases (p.1 ∘ Sum.inr) (p.2 ∘ Sum.inr)))
    (fun L hL => ?_) (fun p hp => ?_) (fun L _ => ?_) (fun p _ => ?_) (fun L hL => ?_)
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, ((hiff L).1 (Finset.mem_filter.1 hL).2).1⟩, Finset.mem_univ _,
      ((hiff L).1 (Finset.mem_filter.1 hL).2).2⟩
  · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff _).2 ⟨?_, ?_⟩⟩
    · convert hp.1.2 using 1
      funext x
      rcases x with a | a <;> simp
    · convert hp.2.2 using 1
      funext x
      rcases x with a | a <;> simp
  · funext x
    rcases x with a | a <;> induction a using Fin.addCases <;> simp
  · refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      rcases x with a | a <;> simp
  · have h := (Finset.mem_filter.1 hL).2
    obtain ⟨h1, h2⟩ := (hiff L).1 h
    rw [← of_mul]
    congr 1
    apply Subtype.ext
    change _ = (stack _ _).1
    rw [liftTo_val h, stack_val, stack_val, liftTo_val h1, liftTo_val h2, degree_liftTo h1]
    funext j
    rw [List.filter_append, List.filter_map]
    refine congr (congrArg _ (List.filter_congr fun z hz => ?_))
      (congrArg _ (List.filter_congr fun z hz => ?_))
    · rw [(hsplit L).1 _ z hz]
    · simp [(hsplit L).2 _ z hz]

variable (K) in
/-- **Cabling along `f : Fin m → Fin n`**: strand `j` of the result is a parallel copy of strand
`f j`; a strand that is not a value of `f` is deleted. -/
noncomputable def cable (f : Fin m → Fin n) : ArrowAlgebra K n →ₐ[K] ArrowAlgebra K m :=
  AlgHom.ofLinearMap (cableLin K f)
    (by
      have h1 : ∀ l : ℕ, (1 : ArrowAlgebra K l) = of K (1 : StrandDiagram l) := fun l => by
        rw [of, ← MonoidAlgebra.one_def, map_one]
      rw [h1, cableLin_of f _ (show (1 : StrandDiagram n).degree = 0 from degree_empty n)]
      unfold liftSum
      rw [Finset.sum_eq_single_of_mem (fun x => x.elim Fin.elim0 Fin.elim0)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i z hz => absurd hz List.not_mem_nil⟩)
        fun L _ hL => absurd (funext fun x => x.elim (fun a => a.elim0) fun a => a.elim0) hL, h1]
      congr 1
      apply Subtype.ext
      rw [liftTo_val fun i z hz => absurd hz List.not_mem_nil]
      rfl)
    (by
      intro x y
      induction x using induction_of with
      | h0 => simp
      | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
      | hof c D =>
        induction y using induction_of with
        | h0 => simp
        | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
        | hof e E =>
          simp only [smul_mul_smul_comm, map_smul, ← of_mul, cableLin_of f D rfl,
            cableLin_of f E rfl]
          rw [cableLin_of f (D * E) (degree_stack D E)]
          exact congrArg _ (liftSum_stack f D E))

/-- The value of a cabling on a diagram: the sum over the lifts of its ends. -/
theorem cable_of (f : Fin m → Fin n) (D : StrandDiagram n) {d : ℕ} (hd : D.degree = d) :
    cable K f (of K D) = liftSum K f d D :=
  cableLin_of f D hd

/-- Cabling keeps the number of arrows. -/
theorem cable_mem_degreePart (f : Fin m → Fin n) (d : ℕ) {x : ArrowAlgebra K n}
    (hx : x ∈ degreePart K n d) : cable K f x ∈ degreePart K m d := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    rw [cable_of f D hD]
    refine Submodule.sum_mem _ fun L hL => Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [degree_liftTo (Finset.mem_filter.1 hL).2, hD]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Cabling along the identity changes nothing. -/
theorem cable_id (x : ArrowAlgebra K n) : cable K (fun i : Fin n => i) x = x := by
  induction x using induction_of with
  | h0 => exact map_zero _
  | hadd a b ha hb => rw [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, cable_of _ D rfl, liftSum]
    congr 1
    choose s hs using fun x => exists_strand_endOf (D := D) rfl x
    have hlift : IsLift (fun i : Fin n => i) s D := fun i z hz => by
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
      rw [liftAt_endOf, StrandDiagram.eq_of_mem_of_mem D hz (hs x)]
      rfl
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlift⟩)
      fun L hL hne => absurd (funext fun x => ?_) hne]
    · congr 1
      apply Subtype.ext
      rw [liftTo_val hlift]
      funext j
      refine List.filter_eq_self.2 fun z hz => decide_eq_true ?_
      have h := hlift j z hz
      rw [Option.map_id'] at h
      exact h
    · have h := (Finset.mem_filter.1 hL).2 (s x) _ (hs x)
      rw [liftAt_endOf, Option.map_some] at h
      exact Option.some.inj h
/-- Cabling twice is cabling along the composite. -/
theorem cable_cable (f : Fin m → Fin n) (g : Fin k → Fin m) (x : ArrowAlgebra K n) :
    cable K g (cable K f x) = cable K (f ∘ g) x := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, map_smul, cable_of f D rfl, cable_of (f ∘ g) D rfl]
    congr 1
    unfold liftSum
    rw [map_sum, Finset.sum_congr rfl fun L hL =>
      cable_of g (liftTo f L D) (degree_liftTo (Finset.mem_filter.1 hL).2)]
    unfold liftSum
    rw [Finset.sum_sigma']
    have hcomp : ∀ (L : Fin D.degree ⊕ Fin D.degree → Fin m)
        (M : Fin D.degree ⊕ Fin D.degree → Fin k), IsLift f L D →
        IsLift g M (liftTo f L D) → L = g ∘ M := fun L M hL hM => funext fun x => by
      obtain ⟨i, hi⟩ := exists_strand_endOf (D := D) rfl x
      have h1 := hL i _ hi
      rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1
      have h := hM (L x) (endOf x) (by
        rw [liftTo_val hL]
        exact List.mem_filter.2 ⟨h1 ▸ hi, by simp⟩)
      rw [liftAt_endOf, Option.map_some, Option.some_inj] at h
      exact h.symm
    have hback : ∀ M : Fin D.degree ⊕ Fin D.degree → Fin k, IsLift (f ∘ g) M D →
        IsLift f (g ∘ M) D ∧ IsLift g M (liftTo f (g ∘ M) D) := fun M hM => by
      have h1 : IsLift f (g ∘ M) D := fun i z hz => by
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        have h := hM i _ hz
        rw [liftAt_endOf] at h ⊢
        exact h
      refine ⟨h1, fun j z hz => ?_⟩
      rw [liftTo_val h1] at hz
      obtain ⟨hz, hzj⟩ := List.mem_filter.1 hz
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
      simpa using hzj
    refine Finset.sum_nbij' (fun p => p.2) (fun M => ⟨g ∘ M, M⟩) (fun p hp => ?_)
      (fun M hM => ?_) (fun p hp => ?_) (fun M _ => rfl) (fun p hp => ?_)
    all_goals simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at *
    · intro i z hz
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
      have h := hp.1 i _ hz
      rw [liftAt_endOf, hcomp _ _ hp.1 hp.2] at h
      rw [liftAt_endOf]
      exact h
    · exact hback M hM
    · exact Sigma.ext (hcomp _ _ hp.1 hp.2).symm HEq.rfl
    · obtain ⟨L, M⟩ := p
      obtain rfl := hcomp L M hp.1 hp.2
      congr 1
      apply Subtype.ext
      rw [liftTo_val hp.2, liftTo_val hp.1, liftTo_val]
      · funext q
        rw [List.filter_filter]
        refine List.filter_congr fun z hz => ?_
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        simp only [liftAt_endOf, Function.comp_apply, Option.some_inj, Bool.and_eq_decide,
          decide_eq_true_eq]
        by_cases hq : M x = q <;> simp [hq]
      · intro i z hz
        obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
        have h := hp.1 i _ hz
        rw [liftAt_endOf] at h ⊢
        exact h

/-- Cabling commutes with placing strands, along a pullback square: `h'` has as its values the
strands that `f` sends to values of `h`, and `f'` is the restriction of `f` to them. -/
theorem cable_placeHom {p q : ℕ} {h : Fin p → Fin n} (hh : Function.Injective h)
    {h' : Fin q → Fin m} (hh' : Function.Injective h') (f : Fin m → Fin n) (f' : Fin q → Fin p)
    (hcomm : ∀ r, f (h' r) = h (f' r)) (hpb : ∀ j i, f j = h i → ∃ r, h' r = j)
    (x : ArrowAlgebra K p) :
    cable K f (placeHom K h hh x) = placeHom K h' hh' (cable K f' x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, placeHom_of, cable_of f' D rfl,
      cable_of f _ (degree_reword (isRewiring_collect h) D)]
    congr 1
    unfold liftSum
    rw [map_sum]
    simp only [placeHom_of]
    have hval : ∀ i, (D.reword (collect h)).1 (h i) = D.1 i := fun i => by
      rw [reword_val (isRewiring_collect h)]
      simp [collect_apply hh]
    have hmem : ∀ l z, z ∈ (D.reword (collect h)).1 l → ∃ i, h i = l ∧ z ∈ D.1 i :=
      fun l z hz => by
        rw [reword_val (isRewiring_collect h)] at hz
        obtain ⟨i, hi, hzi⟩ := List.mem_flatMap.1 hz
        exact ⟨i, mem_collect.1 hi, hzi⟩
    have hiff : ∀ M : Fin D.degree ⊕ Fin D.degree → Fin q,
        IsLift f' M D ↔ IsLift f (h' ∘ M) (D.reword (collect h)) := fun M => by
      constructor
      · intro hM l z hz
        obtain ⟨i, rfl, hzi⟩ := hmem l z hz
        obtain ⟨w, rfl⟩ := exists_endOf_of_mem rfl hzi
        have h1 := hM i _ hzi
        rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1 ⊢
        rw [Function.comp_apply, hcomm, h1]
      · intro hM i z hzi
        obtain ⟨w, rfl⟩ := exists_endOf_of_mem rfl hzi
        have h1 := hM (h i) (endOf w) ((hval i).symm ▸ hzi)
        rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1 ⊢
        exact hh ((hcomm _).symm.trans h1)
    refine (Finset.sum_bij (fun M _ => h' ∘ M)
      (fun M hM => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff M).1 (Finset.mem_filter.1 hM).2⟩)
      (fun M _ M' _ e => funext fun w => hh' (congrFun e w)) (fun L hL => ?_)
      fun M hM => ?_).symm
    · have hL' := (Finset.mem_filter.1 hL).2
      choose r hr using fun w : Fin D.degree ⊕ Fin D.degree =>
        show ∃ r, h' r = L w by
          obtain ⟨i, hi⟩ := exists_strand_endOf (D := D) rfl w
          have h1 := hL' (h i) (endOf w) ((hval i).symm ▸ hi)
          rw [liftAt_endOf, Option.map_some, Option.some_inj] at h1
          exact hpb _ _ h1
      have e : h' ∘ r = L := funext hr
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff r).2 (e ▸ hL')⟩, e⟩
    · have hM' := (Finset.mem_filter.1 hM).2
      congr 1
      apply Subtype.ext
      rw [reword_val (isRewiring_collect h'), liftTo_val hM', liftTo_val ((hiff M).1 hM')]
      funext j
      by_cases hj : ∃ r, h' r = j
      · obtain ⟨r, rfl⟩ := hj
        rw [collect_apply hh', hcomm, hval, List.flatMap_singleton]
        refine List.filter_congr fun z hz => ?_
        obtain ⟨w, rfl⟩ := exists_endOf_of_mem rfl hz
        simp [hh'.eq_iff]
      · rw [collect_of_notMem fun r hr => hj ⟨r, hr⟩, List.flatMap_nil, eq_comm,
          List.filter_eq_nil_iff]
        intro z hz
        obtain ⟨i, -, hzi⟩ := hmem _ z hz
        obtain ⟨w, rfl⟩ := exists_endOf_of_mem rfl hzi
        simp only [liftAt_endOf, Function.comp_apply, decide_eq_true_eq, Option.some_inj]
        exact fun e => hj ⟨_, e⟩

end ArrowAlgebra

end WFoamB
