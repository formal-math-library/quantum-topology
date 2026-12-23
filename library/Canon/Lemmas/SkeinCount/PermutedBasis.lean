/-
Bases of ℂ³ which an odd permutation makes symplectic.
-/
import Canon.Lemmas.SkeinCount.PositiveOrientation

/-!
# Permuted symplectic bases

A basis of `ℂ³` which becomes a symplectic basis by an odd permutation of its vectors is negative.
-/

open Module

namespace SkeinsOnBranes.Flat

/-- The pairings `T` of a basis of `ℂ³` tell its orientation, when an odd permutation takes them to
those of a symplectic basis. -/
theorem orientation_ne_ambient (b : Basis (Fin (finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ))
    (T : Fin 6 → Fin 6 → ℤ)
    (hb : ∀ i j : Fin 6, i < j → form ![b (i.cast finrank_complex_three.symm),
      b (j.cast finrank_complex_three.symm)] = T i j)
    (p : Equiv.Perm (Fin 6)) (hp : Equiv.Perm.sign p = -1)
    (hT : ∀ i j, i < j → (if p i < p j then T (p i) (p j) else -T (p j) (p i)) =
      if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) (x : Fin 3 → ℂ) :
    b.orientation ≠ ambient.toFun x := by
  intro h
  let c : Fin 6 ≃ Fin (finrank ℝ (Fin 3 → ℂ)) := finCongr finrank_complex_three.symm
  let e : Equiv.Perm (Fin (finrank ℝ (Fin 3 → ℂ))) := (c.symm.trans p).trans c
  have he : Equiv.Perm.sign e = -1 := (Equiv.Perm.sign_symm_trans_trans p c).trans hp
  have hb' : ∀ i j : Fin 6, i < j → form ![b (c (p i)), b (c (p j))] =
      if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0 := by
    intro i j hij
    have h1 := hT i j hij
    rcases lt_or_gt_of_ne (p.injective.ne hij.ne) with h2 | h2
    · rw [if_pos h2] at h1
      rw [show form ![b (c (p i)), b (c (p j))] = _ from hb _ _ h2, h1]
      push_cast
      rfl
    · rw [if_neg h2.not_gt] at h1
      have hs : form ![b (c (p i)), b (c (p j))] = -form ![b (c (p j)), b (c (p i))] := by
        rw [form_apply, form_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs, show form ![b (c (p j)), b (c (p i))] = _ from hb _ _ h2, ← Int.cast_neg, h1]
      push_cast
      rfl
  have h1 : (b.reindex e.symm).orientation = ambient.toFun x :=
    orientation_eq_ambient x _ fun i j hij => by
      simp only [Basis.reindex_apply, Equiv.symm_symm]
      exact hb' (c.symm i) (c.symm j) hij
  have h2 := (b.orientation_eq_iff_det_pos (b.reindex e.symm)).1 (h.trans h1.symm)
  have h3 : (b.reindex e.symm : Fin _ → Fin 3 → ℂ) = b ∘ e := funext fun i => by simp
  rw [h3, AlternatingMap.map_perm, he, Basis.det_self] at h2
  norm_num at h2

end SkeinsOnBranes.Flat
