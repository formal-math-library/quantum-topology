/-
Horizontal composites of maps between graded lines are their tensor products.
-/
import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.LineNerve

/-!
# Horizontal composites of maps of graded lines

In the double nerve of the lines graded by a monoid, horizontal composition is the tensor product of
maps: the composite is determined by the two maps, and its scalar is the product of theirs.

## Main results

* `RefinedNotions.HorizontalComposites.isHorizontalComposite_lineNerve_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

universe u

namespace RefinedNotions.HorizontalComposites

variable {A : Type u} [Monoid A]

/-- A map between graded lines is determined by its ends and its scalar. -/
theorem lineNerve_ext {u v : HoArrow ((lineNerve A) _⦋1⦌)} (hs : u.src = v.src)
    (ht : u.tgt = v.tgt) (hc : lineNerve.coeff u = lineNerve.coeff v) : u = v := by
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  obtain ⟨e', rfl⟩ := lineNerve.exists_eq_ofEdge v
  rw [lineNerve.coeff_ofEdge, lineNerve.coeff_ofEdge] at hc
  congr 1
  refine LineCell.ext (k := 1) (l := 1) ?_ ?_
  · funext p q i
    fin_cases i
    · exact congrArg (lineNerve.entry · p q) hs
    · exact congrArg (lineNerve.entry · p q) ht
  · funext p q i j
    by_cases hqp : q ≤ p
    · exact ((show LineCell A 1 1 from e).coeff_of_le_left p q i j hqp).trans
        ((show LineCell A 1 1 from e').coeff_of_le_left p q i j hqp).symm
    by_cases hji : j ≤ i
    · exact ((show LineCell A 1 1 from e).coeff_of_le_right p q i j hji).trans
        ((show LineCell A 1 1 from e').coeff_of_le_right p q i j hji).symm
    have key : ∀ p q : Fin 2, ¬ q ≤ p → p = 0 ∧ q = 1 := by decide
    obtain ⟨rfl, rfl⟩ := key p q hqp
    obtain ⟨rfl, rfl⟩ := key i j hji
    exact hc

/-- Two maps of graded lines as a map between pairs of lines. -/
def pairCell (s t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) (a b : Bool)
    (ha : a = true → lineNerve.entry s 0 1 = lineNerve.entry t 0 1)
    (hb : b = true → lineNerve.entry s 1 2 = lineNerve.entry t 1 2) : LineCell A 2 1 where
  obj p q i := if i = 0 then lineNerve.entry s p q else lineNerve.entry t p q
  coeff p q i j := decide (q ≤ p) || decide (j ≤ i) ||
    ((decide (1 ≤ p) || a) && (decide (q ≤ 1) || b))
  obj_of_le p q i h := by
    split_ifs
    exacts [lineNerve.entry_of_le s h, lineNerve.entry_of_le t h]
  obj_mul_obj p q r i h h' := by
    split_ifs
    exacts [lineNerve.entry_mul_entry s h h', lineNerve.entry_mul_entry t h h']
  coeff_of_le_left p q i j h := by simp [h]
  coeff_of_le_right p q i j h := by simp [h]
  coeff_and_left := by
    clear ha hb
    revert a b
    decide
  coeff_and_right := by
    clear ha hb
    revert a b
    decide
  obj_eq_of_coeff p q i j hij h := by
    by_cases hji : j ≤ i
    · rw [le_antisymm hij hji]
    have key : ∀ i j : Fin 2, ¬ j ≤ i → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl, rfl⟩ := key i j hji
    change lineNerve.entry s p q = lineNerve.entry t p q
    by_cases hqp : q ≤ p
    · exact (lineNerve.entry_of_le s hqp).trans (lineNerve.entry_of_le t hqp).symm
    have h3 : ∀ p q : Fin 3, ¬ q ≤ p → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 0 ∧ q = 2) := by
      decide
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h3 p q hqp
    · exact ha (by simpa using h)
    · exact hb (by simpa using h)
    · have h' : a = true ∧ b = true := by simpa using h
      rw [← lineNerve.entry_mul_entry s (p := 0) (q := 1) (r := 2) (by decide) (by decide), ha h'.1,
        hb h'.2, lineNerve.entry_mul_entry t (by decide) (by decide)]

/-- **Horizontal composition of maps of graded lines is the tensor product**: between the composites
that `s` and `t` choose, `γ` is the horizontal composite of `α` and `β` exactly if its scalar is the
product of theirs. So the composite is unique here. -/
theorem isHorizontalComposite_lineNerve_iff {s t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {α β γ : HoArrow ((lineNerve A) _⦋1⦌)} :
    AdmitsAdjoints.IsHorizontalComposite (lineNerve A) s t α β γ ↔
      (α.src = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        α.tgt = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      (β.src = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        β.tgt = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      (γ.src = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) s ∧
        γ.tgt = (((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) ∧
      lineNerve.coeff γ = (lineNerve.coeff α && lineNerve.coeff β) := by
  constructor
  · rintro ⟨W, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, lineNerve.coeff_map_δ_one W⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ⟨h₅, h₆⟩, h⟩
    have ha (h : lineNerve.coeff α = true) : lineNerve.entry s 0 1 = lineNerve.entry t 0 1 := by
      have := congrArg (fun f : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ => lineNerve.entry f 0 1)
        (h₁.symm.trans ((lineNerve.src_eq_tgt_of_coeff h).trans h₂))
      exact this
    have hb (h : lineNerve.coeff β = true) : lineNerve.entry s 1 2 = lineNerve.entry t 1 2 := by
      have := congrArg (fun f : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ => lineNerve.entry f 0 1)
        (h₃.symm.trans ((lineNerve.src_eq_tgt_of_coeff h).trans h₄))
      exact this
    let e := pairCell s t (lineNerve.coeff α) (lineNerve.coeff β) ha hb
    let W : HoArrow ((lineNerve A) _⦋2⦌) := HoArrow.ofEdge (X := (lineNerve A) _⦋2⦌) e
    have hs : W.src = s := lineNerve.ext_point fun _ _ => rfl
    have ht : W.tgt = t := lineNerve.ext_point fun _ _ => rfl
    have hα : W.map ((lineNerve A).δ 2) = α := by
      refine lineNerve_ext ((HoArrow.src_map _ _).trans (hs ▸ h₁.symm))
        ((HoArrow.tgt_map _ _).trans (ht ▸ h₂.symm)) ?_
      refine (congrArg lineNerve.coeff (HoArrow.map_ofEdge _ _)).trans ?_
      refine (lineNerve.coeff_ofEdge _).trans ?_
      change (lineNerve.coeff α && true) = _
      rw [Bool.and_true]
    have hβ : W.map ((lineNerve A).δ 0) = β := by
      refine lineNerve_ext ((HoArrow.src_map _ _).trans (hs ▸ h₃.symm))
        ((HoArrow.tgt_map _ _).trans (ht ▸ h₄.symm)) ?_
      refine (congrArg lineNerve.coeff (HoArrow.map_ofEdge _ _)).trans ?_
      refine (lineNerve.coeff_ofEdge _).trans ?_
      change (true && lineNerve.coeff β) = _
      rw [Bool.true_and]
    refine ⟨W, hs, ht, hα, hβ, lineNerve_ext ((HoArrow.src_map _ _).trans (hs ▸ h₅.symm))
      ((HoArrow.tgt_map _ _).trans (ht ▸ h₆.symm)) ?_⟩
    rw [lineNerve.coeff_map_δ_one, hα, hβ, h]

end RefinedNotions.HorizontalComposites
