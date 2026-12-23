/-
A split interaction in dimension three that is not unimodular.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Bracket

/-!
# A split interaction that is not unimodular

In dimension three all fields are odd of degree one.  With two components take
`V = A⁰ B₀ A¹ + A⁰ B₀ B₁`.  The two contractions of `V` with itself cancel in pairs by exchanging
two places of odd fields, so the classical master equation holds.  The loop at the first component
leaves `A¹ + B₁`, so `V` is not unimodular.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.interaction`: the interaction.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.satisfiesCME_interaction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

/-- The fields of the two monomials: `A⁰ B₀ A¹` for `true` and `A⁰ B₀ B₁` for `false`. -/
def slotField (t : Bool) : Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inl 0, Sum.inr 0, bif t then Sum.inl 1 else Sum.inr 1]

/-- All fields have degree one in dimension three. -/
theorem fieldDegree_eq_one {ι : Type*} (f : ι ⊕ ι) : fieldDegree 2 f = 1 := by
  rcases f with i | i <;> rfl

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- The interaction `A⁰ B₀ A¹ + A⁰ B₀ B₁`. -/
abbrev interaction : Interaction 2 M (Fin 2) where
  Monomial := Bool
  arity _ := 3
  field := slotField
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq t := by simp [fieldDegree_eq_one]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

variable {M}

/-- The places left after removing one of each monomial. -/
theorem nodup_places : ∀ (a b : Fin 3),
    ((List.finRange 3).filterMap (fun p => if h : p ≠ a then
        some (Sum.inl ⟨p, h⟩ : {p // p ≠ a} ⊕ {p // p ≠ b}) else none) ++
      (List.finRange 3).filterMap (fun p => if h : p ≠ b then
        some (Sum.inr ⟨p, h⟩ : {p // p ≠ a} ⊕ {p // p ≠ b}) else none)).Nodup ∧
    ∀ z : {p // p ≠ a} ⊕ {p // p ≠ b}, z ∈ (List.finRange 3).filterMap (fun p => if h : p ≠ a then
        some (Sum.inl ⟨p, h⟩ : {p // p ≠ a} ⊕ {p // p ≠ b}) else none) ++
      (List.finRange 3).filterMap (fun p => if h : p ≠ b then
        some (Sum.inr ⟨p, h⟩ : {p // p ≠ a} ⊕ {p // p ≠ b}) else none) := by
  intro a b
  refine ⟨?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> decide +kernel
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨p, List.mem_finRange p, dif_pos hp⟩)
    · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨p, List.mem_finRange p, dif_pos hp⟩)

open Classical in
/-- The part of the bracket from the fields `a` of `s` and `b` of `t`, without the condition on
their components. -/
def contraction (w : List (Fin 2 ⊕ Fin 2)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (2 + 1))) (s t : Bool) (a b : Fin 3) : ℝ :=
  ∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
    if Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = slotField s p.1) ∧
        (∀ p, w.get (σ (Sum.inr p)) = slotField t p.1) then
      ((sortingSign ((interaction M).termList s 1 fun p => if p = a then 0 else 1) *
          sortingSign ((interaction M).termList t 1 fun p => if p = b then 0 else 1) *
          sortingSign (α := WithBot (Fin w.length))
            (((0 : ℤ), ⊥) ::
              (List.finRange 3).filterMap (fun p => if h : p ≠ a then
                  some (fieldDegree 2 (slotField s p),
                    ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
              ((0 : ℤ), ⊥) ::
              (List.finRange 3).filterMap (fun p => if h : p ≠ b then
                  some (fieldDegree 2 (slotField t p),
                    ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) :
          ℤˣ) : ℤ) * wedgeValue [(interaction M).coeffAt s x, (interaction M).coeffAt t x] v
    else 0

/-- Two contractions whose fields differ by exchanging two places cancel. -/
theorem contraction_add_eq_zero (w : List (Fin 2 ⊕ Fin 2)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (2 + 1))) {s t s' t' : Bool} {a b p r : Fin 3}
    (hp : p ≠ a) (hr : r ≠ b)
    (hfield : ∀ z : {p // p ≠ a} ⊕ {p // p ≠ b},
      Sum.elim (fun p => slotField s' p.1) (fun p => slotField t' p.1) z =
        Sum.elim (fun p => slotField s p.1) (fun p => slotField t p.1)
          (Equiv.swap (Sum.inl ⟨p, hp⟩) (Sum.inr ⟨r, hr⟩) z)) :
    contraction w x v s t a b + contraction w x v s' t' a b = 0 := by
  classical
  set X : {p // p ≠ a} ⊕ {p // p ≠ b} := Sum.inl ⟨p, hp⟩
  set Y : {p // p ≠ a} ⊕ {p // p ≠ b} := Sum.inr ⟨r, hr⟩
  set L₁ : List ({p // p ≠ a} ⊕ {p // p ≠ b}) := (List.finRange 3).filterMap fun p =>
    if h : p ≠ a then some (Sum.inl ⟨p, h⟩) else none
  set L₂ : List ({p // p ≠ a} ⊕ {p // p ≠ b}) := (List.finRange 3).filterMap fun p =>
    if h : p ≠ b then some (Sum.inr ⟨p, h⟩) else none
  have hterm : ∀ (u u' : Bool) (key : Fin 3 → ℕ),
      sortingSign ((interaction M).termList u 1 key) =
        sortingSign ((interaction M).termList u' 1 key) := fun u u' key => by
    simp only [Interaction.termList, fieldDegree_eq_one]
  have hnodup : (L₁ ++ L₂).Nodup ∧ X ∈ L₁ ++ L₂ ∧ Y ∈ L₁ ++ L₂ :=
    ⟨(nodup_places a b).1, (nodup_places a b).2 X, (nodup_places a b).2 Y⟩
  have hsign : ∀ (u u' : Bool) (σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length),
      sortingSign (α := WithBot (Fin w.length))
        (((0 : ℤ), ⊥) ::
          (List.finRange 3).filterMap (fun p => if h : p ≠ a then
              some (fieldDegree 2 (slotField u p),
                ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
          ((0 : ℤ), ⊥) ::
          (List.finRange 3).filterMap (fun p => if h : p ≠ b then
              some (fieldDegree 2 (slotField u' p),
                ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) =
        sortingSign (keyed (fun _ => (1 : ℤ)) σ (L₁ ++ L₂)) := fun u u' σ => by
    have h := sortingSign_least_keys (0 : ℤ) 0 (fun _ => (1 : ℤ)) σ L₁ L₂
    rw [mul_zero, Int.negOnePow_zero, one_mul] at h
    rw [← h]
    simp only [L₁, L₂, keyed, List.map_filterMap, fieldDegree_eq_one]
    refine congrArg sortingSign (congrArg₂ (· ++ ·) (congrArg _ ?_) (congrArg _ ?_)) <;>
      refine List.filterMap_congr fun y _ => ?_ <;> split <;> rfl
  unfold contraction
  rw [eq_neg_of_add_eq_zero_left (a := ∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length, _)]
  · exact neg_add_cancel _
  rw [← (Equiv.arrowCongr (Equiv.swap X Y) (Equiv.refl (Fin w.length))).sum_comp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hσ : (Equiv.arrowCongr (Equiv.swap X Y) (Equiv.refl (Fin w.length))) σ =
      σ ∘ Equiv.swap X Y := by
    ext z
    simp
  rw [hσ]
  have hiff : (Function.Bijective (σ ∘ Equiv.swap X Y) ∧
      (∀ p, w.get ((σ ∘ Equiv.swap X Y) (Sum.inl p)) = slotField s p.1) ∧
        ∀ p, w.get ((σ ∘ Equiv.swap X Y) (Sum.inr p)) = slotField t p.1) ↔
      (Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = slotField s' p.1) ∧
        ∀ p, w.get (σ (Sum.inr p)) = slotField t' p.1) := by
    refine and_congr (Equiv.bijective_comp _ σ) ?_
    constructor
    · intro h
      have h' : ∀ z, w.get (σ z) =
          Sum.elim (fun p => slotField s' p.1) (fun p => slotField t' p.1) z := fun z => by
        rw [hfield z]
        have := Sum.rec (motive := fun z => w.get ((σ ∘ Equiv.swap X Y) z) =
          Sum.elim (fun p => slotField s p.1) (fun p => slotField t p.1) z) h.1 h.2
          (Equiv.swap X Y z)
        simpa using this
      exact ⟨fun p => h' (Sum.inl p), fun p => h' (Sum.inr p)⟩
    · intro h
      have h' : ∀ z, w.get ((σ ∘ Equiv.swap X Y) z) =
          Sum.elim (fun p => slotField s p.1) (fun p => slotField t p.1) z := fun z => by
        have := (Sum.rec (motive := fun z => w.get (σ z) =
          Sum.elim (fun p => slotField s' p.1) (fun p => slotField t' p.1) z) h.1 h.2
          (Equiv.swap X Y z)).trans (hfield _)
        simpa using this
      exact ⟨fun p => h' (Sum.inl p), fun p => h' (Sum.inr p)⟩
  by_cases hc : Function.Bijective σ ∧ (∀ p, w.get (σ (Sum.inl p)) = slotField s' p.1) ∧
      ∀ p, w.get (σ (Sum.inr p)) = slotField t' p.1
  · rw [if_pos (hiff.2 hc), if_pos hc, hsign, hsign, hterm s s', hterm t t',
      sortingSign_comp_swap (fun _ => (1 : ℤ)) hc.1.1 hnodup.1 hnodup.2.1 hnodup.2.2 Sum.inl_ne_inr
        odd_one rfl]
    simp only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg,
      show (interaction M).coeffAt s' x = (interaction M).coeffAt s x from rfl,
      show (interaction M).coeffAt t' x = (interaction M).coeffAt t x from rfl]
    ring
  · rw [if_neg (mt hiff.1 hc), if_neg hc, add_zero]

/-- **The classical master equation holds.** -/
theorem satisfiesCME_interaction : (interaction M).SatisfiesCME := by
  classical
  intro w x q v
  have hfirst : ∀ s t : Bool, contraction w x v s t 0 1 + contraction w x v t s 0 1 = 0 :=
    fun s t =>
    contraction_add_eq_zero w x v (p := 2) (r := 2) (by decide) (by decide)
      (by revert s t; decide +kernel)
  have hsecond : ∀ s t : Bool, slotField s 2 = Sum.inl 1 → slotField t 2 = Sum.inr 1 →
      contraction w x v s t 2 2 = 0 := fun s t _ _ => by
    have h := contraction_add_eq_zero w x v (s := s) (t := t) (s' := s) (t' := t) (a := 2) (b := 2)
      (p := 0) (r := 0) (by decide) (by decide) (by revert s t; decide +kernel)
    linarith
  have hi : ∀ (i : Fin 2) (s t : Bool) (a b : Fin 3), slotField s a = Sum.inl i →
      slotField t b = Sum.inr i → (i = 0 ∧ a = 0 ∧ b = 1) ∨ (i = 1 ∧ a = 2 ∧ b = 2) := by
    decide +kernel
  have hrec : ∀ (i : Fin 2) (s t : Bool) (a b : Fin 3),
      (∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
        if slotField s a = Sum.inl i ∧ slotField t b = Sum.inr i ∧ Function.Bijective σ ∧
            (∀ p, w.get (σ (Sum.inl p)) = slotField s p.1) ∧
            (∀ p, w.get (σ (Sum.inr p)) = slotField t p.1) then
          ((sortingSign ((interaction M).termList s 1 fun p => if p = a then 0 else 1) *
              sortingSign ((interaction M).termList t 1 fun p => if p = b then 0 else 1) *
              sortingSign (α := WithBot (Fin w.length))
                (((0 : ℤ), ⊥) ::
                  (List.finRange 3).filterMap (fun p => if h : p ≠ a then
                      some (fieldDegree 2 (slotField s p),
                        ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length)))
                      else none) ++
                  ((0 : ℤ), ⊥) ::
                  (List.finRange 3).filterMap (fun p => if h : p ≠ b then
                      some (fieldDegree 2 (slotField t p),
                        ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length)))
                      else none)) :
              ℤˣ) : ℤ) * wedgeValue [(interaction M).coeffAt s x, (interaction M).coeffAt t x] v
        else 0) =
      if slotField s a = Sum.inl i ∧ slotField t b = Sum.inr i then contraction w x v s t a b
      else 0 := fun i s t a b => by
    by_cases h : slotField s a = Sum.inl i ∧ slotField t b = Sum.inr i
    · rw [if_pos h, contraction]
      exact Finset.sum_congr rfl fun σ _ => by simp only [h.1, h.2, true_and]
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun σ _ => if_neg fun hc => h ⟨hc.1, hc.2.1⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
    fun a _ => Finset.sum_congr rfl fun b _ => hrec i s t a b).trans ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · have h : ∀ s t, (∑ a : Fin 3, ∑ b : Fin 3,
        if slotField s a = Sum.inl 0 ∧ slotField t b = Sum.inr 0 then contraction w x v s t a b
        else 0) = contraction w x v s t 0 1 := fun s t => by
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1, if_pos ⟨rfl, rfl⟩]
      all_goals first
        | exact fun h => absurd (Finset.mem_univ _) h
        | (intro b _ hb
           first
             | exact if_neg fun hc => hb (by
                 simpa using ((hi 0 s t _ b hc.1 hc.2).resolve_right (by simp)).2.2)
             | exact Finset.sum_eq_zero fun c _ => if_neg fun hc => hb (by
                 simpa using ((hi 0 s t b c hc.1 hc.2).resolve_right (by simp)).2.1))
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => h s t]
    simp only [Fintype.sum_bool]
    linarith [hfirst true true, hfirst false false, hfirst true false]
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hc : slotField s a = Sum.inl 1 ∧ slotField t b = Sum.inr 1
    · obtain ⟨-, rfl, rfl⟩ := (hi 1 s t a b hc.1 hc.2).resolve_left (by simp)
      exact (if_pos hc).trans (hsecond s t hc.1 hc.2)
    · exact if_neg hc

end QuantisationTheory.BVBFV.TwoVertexThree

end
