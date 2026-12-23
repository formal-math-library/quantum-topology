import Canon.Other.Proofs.FiniteType.Goussarov.GeometricBraid
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The strands of a geometric braid

The strands are smooth, pairwise disjoint, lie in the box, are vertical segments above and below
the layers and join the end points according to the permutation of the braid.
-/

noncomputable section

open scoped ContDiff
open Real (smoothTransition)

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

lemma layerBump_outside {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) : layerBump u = 0 := by
  rcases h with h | h
  · simp [layerBump, smoothTransition.zero_of_nonpos (x := 2 * u) (by linarith)]
  · simp [layerBump, smoothTransition.zero_of_nonpos (x := 2 - 2 * u) (by linarith)]

lemma layerBump_mem (u : ℝ) : layerBump u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

lemma layerBump_pos {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) : 0 < layerBump u :=
  mul_pos (smoothTransition.pos_of_pos (by linarith)) (smoothTransition.pos_of_pos (by linarith))

lemma strandX_above (w : BraidWord n) (p : Fin n) {u : ℝ} (h : u ≤ 0) :
    strandX w p u = (p : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [strandX, smoothTransition.zero_of_nonpos h]
    rw [ih _ (by linarith)]
    ring

lemma strandY_above (w : BraidWord n) (p : Fin n) {u : ℝ} (h : u ≤ 0) :
    strandY w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [strandY, layerBump_outside (Or.inl h)]
    rw [ih _ (by linarith)]
    ring

lemma toPerm_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) :
    (toPerm (ofWord (l :: w)))⁻¹ =
      (toPerm (ofWord w))⁻¹ * Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [Equiv.swap_inv]

lemma strandX_below (w : BraidWord n) (p : Fin n) {u : ℝ} (h : (w.length : ℝ) ≤ u) :
    strandX w p u = (((toPerm (ofWord w))⁻¹ p : Fin n) : ℝ) + 1 := by
  induction w generalizing p u with
  | nil => simp [strandX]
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have hu : 1 ≤ u := by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]
    simp only [strandX, smoothTransition.one_of_one_le hu]
    rw [ih _ (by linarith), toPerm_cons]
    simp [Equiv.Perm.mul_apply]

lemma strandY_below (w : BraidWord n) (p : Fin n) {u : ℝ} (h : (w.length : ℝ) ≤ u) :
    strandY w p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have hu : 1 ≤ u := by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]
    simp only [strandY, layerBump_outside (Or.inr hu)]
    rw [ih _ (by linarith)]
    ring

/-- At the top the strand `p` is at `(p + 1, 0, 1)`, at the bottom at the position to which the
permutation of the braid carries it. -/
lemma strand_ends (w : BraidWord n) (p : Fin n) :
    strand w p 1 = !₂[(p : ℝ) + 1, 0, 1] ∧
      strand w p 0 = !₂[(((toPerm (ofWord w))⁻¹ p : Fin n) : ℝ) + 1, 0, 0] := by
  constructor
  · simp [strand, strandX_above w p (le_refl 0), strandY_above w p (le_refl 0)]
  · simp [strand, strandX_below w p (le_refl _), strandY_below w p (le_refl _)]

lemma contDiff_strand (w : BraidWord n) (p : Fin n) : ContDiff ℝ ∞ (strand w p) := by
  have hb : ContDiff ℝ ∞ layerBump :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp
        (by fun_prop))
  have hX : ∀ p, ContDiff ℝ ∞ (strandX w p) := by
    induction w with
    | nil => intro p; exact contDiff_const
    | cons l w ih =>
      intro p
      set q := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p
      change ContDiff ℝ ∞ fun u => strandX w q (u - 1) + ((p : ℝ) - q) * (1 - smoothTransition u)
      exact ((ih q).comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1)).add
        (contDiff_const.mul (contDiff_const.sub smoothTransition.contDiff))
  have hY : ∀ p, ContDiff ℝ ∞ (strandY w p) := by
    clear hX
    induction w with
    | nil => intro p; exact contDiff_const
    | cons l w ih =>
      intro p
      exact ContDiff.add
        ((ih (Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p)).comp
          (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u - 1))
        (contDiff_const.mul (hb.div_const 2))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [strand]
  · exact (hX p).comp (by fun_prop)
  · exact (hY p).comp (by fun_prop)
  · exact contDiff_id

lemma strandXY_injective (w : BraidWord n) {p q : Fin n} {u : ℝ}
    (hx : strandX w p u = strandX w q u) (hy : strandY w p u = strandY w q u) : p = q := by
  induction w generalizing p q u with
  | nil => simpa [strandX, Fin.val_inj] using hx
  | cons l w ih =>
    set τ := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) with hτ
    by_cases h₁ : 1 ≤ u
    · simp only [strandX, strandY, smoothTransition.one_of_one_le h₁,
        layerBump_outside (Or.inr h₁), sub_self, zero_div, mul_zero, add_zero] at hx hy
      exact τ.injective (ih hx hy)
    by_cases h₀ : u ≤ 0
    · rw [strandX_above _ _ h₀, strandX_above _ _ h₀] at hx
      simpa [Fin.val_inj] using hx
    simp only [not_le] at h₀ h₁
    have hS₀ := smoothTransition.pos_of_pos h₀
    have hS₁ := smoothTransition.lt_one_of_lt_one h₁
    have hB := layerBump_pos h₀ h₁
    simp only [strandX, strandY, strandX_above w _ (by linarith : u - 1 ≤ 0),
      strandY_above w _ (by linarith : u - 1 ≤ 0), zero_add, ← hτ] at hx hy
    set a := BraidGroup.left l.1 with ha
    set b := BraidGroup.right l.1 with hb
    have hne : a ≠ b := fun h => by
      have := congrArg Fin.val h
      simp [ha, hb, BraidGroup.left, BraidGroup.right] at this
    have hne' : b ≠ a := hne.symm
    have side : ∀ r : Fin n, r = a ∨ r = b ∨ r ≠ a ∧ r ≠ b := fun r => by tauto
    rcases side p with rfl | rfl | ⟨hpa, hpb⟩ <;> rcases side q with rfl | rfl | ⟨hqa, hqb⟩
    · rfl
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hne'] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hqa, hqb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hne'] at hy <;> linarith
    · rfl
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hne', hqa, hqb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hpa, hpb] at hy <;> linarith
    · exfalso; by_cases hl : l.2 = true <;> simp [hl, hne', hpa, hpb] at hy <;> linarith
    · simpa [hτ, Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne hqa hqb,
        Fin.val_inj] using hx

/-- Each strand stays between the outermost positions and within distance one half of the plane. -/
lemma strand_mem_box (w : BraidWord n) (p : Fin n) (u : ℝ) :
    (1 ≤ strandX w p u ∧ strandX w p u ≤ n) ∧ |strandY w p u| ≤ 1 / 2 := by
  induction w generalizing p u with
  | nil =>
    have h : (p : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
    simp [strandX, strandY, h]
  | cons l w ih =>
    set q := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p with hq
    simp only [strandX, strandY, ← hq]
    by_cases h₁ : 1 ≤ u
    · simpa [smoothTransition.one_of_one_le h₁, layerBump_outside (Or.inr h₁), -one_div] using
          ih q (u - 1)
    · rw [strandX_above w q (by linarith), strandY_above w q (by linarith), zero_add]
      have hS₀ := smoothTransition.nonneg u
      have hS₁ := smoothTransition.le_one u
      have hp : (p : ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
      have hq' : (q : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
      have hB := layerBump_mem u
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · nlinarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
      · nlinarith
      · rw [abs_le]
        constructor <;> split_ifs <;> linarith [hB.1, hB.2]

lemma geometricBraid_subset_box (w : BraidWord n) : geometricBraid w ⊆ box n := by
  rintro x hx
  obtain ⟨p, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨⟨a, b⟩, c⟩ := strand_mem_box w p (w.length * (1 - z))
  rw [abs_le] at c
  simp [box, strand]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩, hz⟩

end Canon.BraidWord
