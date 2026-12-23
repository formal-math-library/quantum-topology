import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Algebra
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# One edge of the cube in Lee's basis

The circles on the two sides of a merge are related by a map that identifies two circles. The
sum over labellings which computes the image of a coloured resolution is evaluated here, and
likewise for a split.
-/

open Finset

namespace Canon.LinkHomology

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A map of circle sets that identifies `p₁` with `p₂` and nothing else. -/
structure IsFold (φ : X → Y) (p₁ p₂ : X) : Prop where
  ne : p₁ ≠ p₂
  map_eq : φ p₁ = φ p₂
  surjective : Function.Surjective φ
  eq_or : ∀ a b, φ a = φ b → a = b ∨ (a = p₁ ∨ a = p₂) ∧ (b = p₁ ∨ b = p₂)

namespace IsFold

variable {φ : X → Y} {p₁ p₂ : X} (hφ : IsFold φ p₁ p₂)
include hφ

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma map_ne {a : X} (h₁ : a ≠ p₁) (h₂ : a ≠ p₂) : φ a ≠ φ p₁ := fun h => by
  rcases hφ.eq_or a p₁ h with h' | ⟨h' | h', -⟩
  exacts [h₁ h', h₁ h', h₂ h']

lemma prod_erase (f : Y → ℚ) :
    ∏ y ∈ univ.erase (φ p₁), f y = ∏ a ∈ (univ.erase p₁).erase p₂, f (φ a) := by
  refine (prod_bij (fun a _ => φ a) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro a ha
    simp only [mem_erase, mem_univ, and_true] at ha ⊢
    exact hφ.map_ne ha.2 ha.1
  · intro a ha b hb h
    simp only [mem_erase, mem_univ, and_true] at ha hb
    rcases hφ.eq_or a b h with h' | ⟨h' | h', -⟩
    exacts [h', absurd h' ha.2, absurd h' ha.1]
  · intro y hy
    simp only [mem_erase, mem_univ, and_true] at hy
    obtain ⟨a, rfl⟩ := hφ.surjective y
    exact ⟨a, by simp only [mem_erase, mem_univ, and_true]
                 exact ⟨fun h => hy (h ▸ hφ.map_eq.symm), fun h => hy (h ▸ rfl)⟩, rfl⟩

omit [Fintype Y] [DecidableEq Y] hφ in
lemma leeWeightProd_eq (h : p₁ ≠ p₂) (col : X → Bool) (l : X → KhovanovLabel) :
    leeWeightProd col l = leeWeight (col p₁) (l p₁) * leeWeight (col p₂) (l p₂) *
      ∏ a ∈ (univ.erase p₁).erase p₂, leeWeight (col a) (l a) := by
  rw [leeWeightProd, ← mul_prod_erase univ _ (mem_univ p₁),
    ← mul_prod_erase (univ.erase p₁) _ (mem_erase.2 ⟨h.symm, mem_univ p₂⟩), mul_assoc]

omit [Fintype Y] [DecidableEq Y] in
/-- The labellings that agree with `l'` away from the two folded circles. -/
lemma sum_agree (l' : Y → KhovanovLabel) (F : (X → KhovanovLabel) → ℚ) :
    ∑ l, (if ∀ a, a ≠ p₁ → a ≠ p₂ → l a = l' (φ a) then F l else 0) =
      ∑ p, ∑ q, F (Function.update (Function.update (fun a => l' (φ a)) p₁ p) p₂ q) := by
  rw [← sum_filter, ← Fintype.sum_prod_type'
    (f := fun p q => F (Function.update (Function.update (fun a => l' (φ a)) p₁ p) p₂ q))]
  refine sum_bij' (fun l _ => (l p₁, l p₂))
    (fun pq _ => Function.update (Function.update (fun a => l' (φ a)) p₁ pq.1) p₂ pq.2)
    (by simp) ?_ ?_ (by simp [hφ.ne]) ?_
  · intro pq _
    simp only [mem_filter, mem_univ, true_and]
    intro a h₁ h₂
    simp [h₁, h₂]
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    funext a
    rcases eq_or_ne a p₂ with rfl | h₂
    · simp
    rcases eq_or_ne a p₁ with rfl | h₁
    · simp [h₂]
    simp [h₁, h₂, hl a h₁ h₂]
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    congr 1
    funext a
    rcases eq_or_ne a p₂ with rfl | h₂
    · simp
    rcases eq_or_ne a p₁ with rfl | h₁
    · simp [h₂]
    simp [h₁, h₂, hl a h₁ h₂]

omit [Fintype Y] [DecidableEq Y] in
/-- A merge in Lee's basis. -/
theorem sum_merge (col : X → Bool) (l' : Y → KhovanovLabel) :
    ∑ l, leeWeightProd col l * (if ∀ a, a ≠ p₁ → a ≠ p₂ → l a = l' (φ a) then
        frobeniusMul 0 1 (l p₁) (l p₂) (l' (φ p₁)) else 0) =
      if col p₁ = col p₂ then 2 * colourSign (col p₁) * leeWeight (col p₁) (l' (φ p₁)) *
        ∏ a ∈ (univ.erase p₁).erase p₂, leeWeight (col a) (l' (φ a)) else 0 := by
  simp only [mul_ite, mul_zero]
  rw [hφ.sum_agree l' fun l => leeWeightProd col l * frobeniusMul 0 1 (l p₁) (l p₂) (l' (φ p₁))]
  set base := fun a => l' (φ a)
  set Q := ∏ a ∈ (univ.erase p₁).erase p₂, leeWeight (col a) (base a)
  have hprod : ∀ p q, leeWeightProd col (Function.update (Function.update base p₁ p) p₂ q) =
      leeWeight (col p₁) p * leeWeight (col p₂) q * Q := by
    intro p q
    rw [leeWeightProd_eq hφ.ne]
    congr 1
    · simp [hφ.ne]
    · refine prod_congr rfl fun a ha => ?_
      simp only [mem_erase, mem_univ, and_true] at ha
      simp [ha.1, ha.2]
  simp only [hprod, Function.update_self, Function.update_of_ne hφ.ne]
  have hm := sum_leeWeight_mul (col p₁) (col p₂) (l' (φ p₁))
  calc _ = (∑ p, ∑ q, leeWeight (col p₁) p * leeWeight (col p₂) q *
        frobeniusMul 0 1 p q (l' (φ p₁))) * Q := by
        simp only [sum_mul]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    _ = _ := by rw [hm]; split_ifs <;> simp [mul_assoc]

/-- The weight on the merged side. -/
theorem leeWeightProd_fold (col' : Y → Bool) (l' : Y → KhovanovLabel) :
    leeWeightProd col' l' = leeWeight (col' (φ p₁)) (l' (φ p₁)) *
      ∏ a ∈ (univ.erase p₁).erase p₂, leeWeight (col' (φ a)) (l' (φ a)) := by
  rw [leeWeightProd, ← mul_prod_erase univ _ (mem_univ (φ p₁)),
    hφ.prod_erase fun y => leeWeight (col' y) (l' y)]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
lemma existsUnique_lift {a : Y} (h : a ≠ φ p₁) : ∃! b, φ b = a := by
  obtain ⟨b, rfl⟩ := hφ.surjective a
  refine ⟨b, rfl, fun b' hb' => ?_⟩
  rcases hφ.eq_or b' b hb' with h' | ⟨-, h' | h'⟩
  · exact h'
  · exact absurd (h' ▸ rfl) h
  · exact absurd (h' ▸ hφ.map_eq.symm) h

/-- A split in Lee's basis; here `Y` holds the circles before it and `X` those after it. -/
theorem sum_split (col : Y → Bool) (l' : X → KhovanovLabel) :
    ∑ l, leeWeightProd col l * (if ∀ a, a ≠ p₁ → a ≠ p₂ → l (φ a) = l' a then
        frobeniusComul 0 1 (l (φ p₁)) (l' p₁) (l' p₂) else 0) =
      leeWeightProd (col ∘ φ) l' := by
  simp only [mul_ite, mul_zero]
  set base : Y → KhovanovLabel := fun y => l' (Function.surjInv hφ.surjective y)
  have hbase : ∀ a, a ≠ p₁ → a ≠ p₂ → base (φ a) = l' a := fun a h₁ h₂ => by
    have hu := (hφ.existsUnique_lift (hφ.map_ne h₁ h₂)).unique
      (Function.surjInv_eq hφ.surjective (φ a)) rfl
    show l' _ = l' a
    rw [hu]
  have himage : (univ : Finset (Y → KhovanovLabel)).filter
      (fun l => ∀ a, a ≠ p₁ → a ≠ p₂ → l (φ a) = l' a) =
      univ.image fun p => Function.update base (φ p₁) p := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hl
      refine ⟨l (φ p₁), ?_⟩
      funext y
      rcases eq_or_ne y (φ p₁) with rfl | hy
      · simp
      obtain ⟨a, rfl⟩ := hφ.surjective y
      have h₁ : a ≠ p₁ := fun h => hy (h ▸ rfl)
      have h₂ : a ≠ p₂ := fun h => hy (h ▸ hφ.map_eq.symm)
      rw [Function.update_of_ne hy, hl a h₁ h₂, hbase a h₁ h₂]
    · rintro ⟨p, rfl⟩ a h₁ h₂
      rw [Function.update_of_ne (hφ.map_ne h₁ h₂), hbase a h₁ h₂]
  rw [← sum_filter, himage, sum_image fun p _ q _ h => by
    simpa using congrFun h (φ p₁)]
  set Q := ∏ a ∈ (univ.erase p₁).erase p₂, leeWeight (col (φ a)) (l' a)
  have hprod : ∀ p, leeWeightProd col (Function.update base (φ p₁) p) =
      leeWeight (col (φ p₁)) p * Q := by
    intro p
    rw [hφ.leeWeightProd_fold]
    congr 1
    · simp
    · refine prod_congr rfl fun a ha => ?_
      simp only [mem_erase, mem_univ, and_true] at ha
      rw [Function.update_of_ne (hφ.map_ne ha.2 ha.1), hbase a ha.2 ha.1]
  simp only [hprod, Function.update_self]
  have hd := sum_leeWeight_comul (col (φ p₁)) (l' p₁) (l' p₂)
  calc _ = (∑ p, leeWeight (col (φ p₁)) p * frobeniusComul 0 1 p (l' p₁) (l' p₂)) * Q := by
        simp only [sum_mul]
        exact sum_congr rfl fun p _ => by ring
    _ = _ := by
        rw [hd, leeWeightProd_eq hφ.ne]
        simp [Q, hφ.map_eq]

end IsFold

end Canon.LinkHomology
