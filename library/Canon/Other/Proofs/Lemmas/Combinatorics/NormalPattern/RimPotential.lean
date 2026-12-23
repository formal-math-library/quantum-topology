import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Rim
import Mathlib.Data.Finset.Sort

/-!
# The order on a rim by a potential

A function on the corners of a triangle that changes along each side by the number of two given
points on it tells for each further point of the rim whether the two points separate it from the
least corner.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V]

/-- Let `v` change along each side by the number mod 2 of the points `x`, `x'` on it, and let `β`
be its value carried along the side of `z` as far as `z`. Then the two rim orders of `z` against
`x` and `x'` add up to `β` less the value at the least corner. -/
theorem before_add_before_eq {F : Finset V} (hF : F.card = 3) {x x' z : Finset V × ℤ}
    (hx : x.1 ⊆ F) (hx2 : x.1.card = 2) (hx' : x'.1 ⊆ F) (hx'2 : x'.1.card = 2)
    (hz : z.1 ⊆ F) (hz2 : z.1.card = 2) (hzx : z ≠ x) (hzx' : z ≠ x') (v : V → ZMod 2)
    (β : ZMod 2)
    (hstep : ∀ p ∈ F, ∀ q ∈ F, p < q →
      v q = v p + ((if x.1 = {p, q} then 1 else 0) + if x'.1 = {p, q} then 1 else 0))
    (hβ : ∀ p ∈ F, ∀ q ∈ F, p < q → z.1 = {p, q} →
      β = v p + ((if x.1 = z.1 ∧ x.2 < z.2 then 1 else 0) +
        if x'.1 = z.1 ∧ x'.2 < z.2 then 1 else 0)) :
    before F x z + before F x' z = β + v (F.min' (Finset.card_pos.1 (by omega))) := by
  classical
  obtain ⟨l, m, r, hlm, hmr, rfl⟩ : ∃ l m r, l < m ∧ m < r ∧ F = {l, m, r} := by
    let f := F.orderEmbOfFin hF
    have h01 : f 0 < f 1 := f.lt_iff_lt.2 (by decide)
    have h12 : f 1 < f 2 := f.lt_iff_lt.2 (by decide)
    refine ⟨f 0, f 1, f 2, h01, h12, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · simp [Finset.insert_subset_iff, f]
    · rw [hF, Finset.card_eq_three.2 ⟨_, _, _, h01.ne, (h01.trans h12).ne, h12.ne, rfl⟩]
  have hlr := hlm.trans hmr
  have hne₁ : ({l, m} : Finset V) ≠ {m, r} := fun e => by
    have : l ∈ ({m, r} : Finset V) := e ▸ by simp
    simp [hlm.ne, hlr.ne] at this
  have hne₂ : ({l, m} : Finset V) ≠ {l, r} := fun e => by
    have : m ∈ ({l, r} : Finset V) := e ▸ by simp
    simp [hlm.ne', hmr.ne] at this
  have hne₃ : ({m, r} : Finset V) ≠ {l, r} := fun e => by
    have : m ∈ ({l, r} : Finset V) := e ▸ by simp
    simp [hlm.ne', hmr.ne] at this
  have hmin : ({l, m, r} : Finset V).min' (Finset.card_pos.1 (by omega)) = l :=
    le_antisymm (Finset.min'_le _ _ (by simp))
      (Finset.le_min' _ _ _ fun b hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        exacts [le_rfl, hlm.le, hlr.le])
  rw [hmin]
  -- the three sides
  have side : ∀ y : Finset V × ℤ, y.1 ⊆ ({l, m, r} : Finset V) → y.1.card = 2 →
      (y.1 = {l, m} ∧ rimKey ({l, m, r} : Finset V) y = toLex (0, y.2)) ∨
      (y.1 = {m, r} ∧ rimKey ({l, m, r} : Finset V) y = toLex (1, y.2)) ∨
      (y.1 = {l, r} ∧ rimKey ({l, m, r} : Finset V) y = toLex (2, -y.2)) := by
    rintro ⟨e, i⟩ he he2
    simp only at he he2 ⊢
    have he' : e = {l, m} ∨ e = {m, r} ∨ e = {l, r} := by
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at he
      obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := he <;>
        first | exact absurd rfl hpq | simp [Finset.pair_comm]
    rcases he' with rfl | rfl | rfl
    · refine .inl ⟨rfl, if_pos fun a ha ha' b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha' hb
      obtain rfl := (ha.resolve_left fun e => ha' (.inl e)).resolve_left fun e => ha' (.inr e)
      rcases hb with rfl | rfl | rfl
      exacts [hlr.le, hmr.le, le_rfl]
    · refine .inr (.inl ⟨rfl, ?_⟩)
      rw [rimKey, if_neg fun h => (h l (by simp) (by simp [hlm.ne, hlr.ne]) r (by simp)).not_gt hlr,
        if_pos fun a ha ha' b hb => ?_]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha' hb
      obtain rfl : a = l := ha.resolve_right ha'
      rcases hb with rfl | rfl | rfl
      exacts [le_rfl, hlm.le, hlr.le]
    · refine .inr (.inr ⟨rfl, ?_⟩)
      rw [rimKey, if_neg fun h => (h m (by simp) (by simp [hlm.ne', hmr.ne]) r
        (by simp)).not_gt hmr,
        if_neg fun h => (h m (by simp) (by simp [hlm.ne', hmr.ne]) l (by simp)).not_gt hlm]
  have hlv := hstep l (by simp) m (by simp) hlm
  have lt : ∀ (a b : ℕ) (i j : ℤ), toLex (a, i) < toLex (b, j) ↔ a < b ∨ a = b ∧ i < j :=
    fun a b i j => Prod.Lex.toLex_lt_toLex
  -- one point against `z`, by the side of `z`
  let less : Finset V × ℤ → ZMod 2 := fun y => if y.1 = z.1 ∧ y.2 < z.2 then 1 else 0
  have one : ∀ y : Finset V × ℤ, y.1 ⊆ ({l, m, r} : Finset V) → y.1.card = 2 → z ≠ y →
      before ({l, m, r} : Finset V) y z = less y + (if z.1 = {m, r} ∧ y.1 = {l, m} then 1 else 0) +
        if z.1 = {l, r} then 1 else 0 := by
    intro y hy hy2 hne
    have hne' : y.1 = z.1 → y.2 ≠ z.2 := fun h h' => hne (Prod.ext h.symm h'.symm)
    rcases side z hz hz2 with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ <;>
      rcases side y hy hy2 with ⟨ey, ky⟩ | ⟨ey, ky⟩ | ⟨ey, ky⟩ <;>
        simp [before, less, k, ky, e, ey, lt, hne₁, hne₂, hne₃, hne₁.symm, hne₂.symm,
          hne₃.symm] at hne' ⊢ <;>
        split_ifs <;> first | rfl | decide | omega
  rw [one x hx hx2 hzx, one x' hx' hx'2 hzx']
  simp only [less]
  rcases side z hz hz2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [hβ l (by simp) m (by simp) hlm e, e]
    simp only [hne₁, hne₂, false_and, if_false, add_zero]
    have solve : ∀ a s t : ZMod 2, s + t = a + (s + t) + a := by decide
    exact solve _ _ _
  · rw [hβ m (by simp) r (by simp) hmr e, hlv, e]
    simp only [hne₃, true_and, if_false, add_zero]
    have solve : ∀ a p p' s s' : ZMod 2,
        s + p + (s' + p') = a + (p + p') + (s + s') + a := by decide
    exact solve _ _ _ _ _
  · rw [hβ l (by simp) r (by simp) hlr e, e]
    simp only [hne₃.symm, false_and, if_false, add_zero, if_true]
    have solve : ∀ a s t : ZMod 2, s + 1 + (t + 1) = a + (s + t) + a := by decide
    exact solve _ _ _

end Canon.TetraComplex
