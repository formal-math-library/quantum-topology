import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Sums over the classes of two partitions related by a merge

If two families of weights on the classes agree away from the saddle, the sums differ only by
the weights of the three classes at the saddle.
-/

namespace Canon.LinkHomology.IsMerge

variable {E : Type*} [Finite E] {M : Type*} [AddCommMonoid M] {r r' : Setoid E} {p q : E}

omit [Finite E] in
/-- The sum over the classes of a merge: away from the merged classes the summands agree, and
the two classes at the saddle become one. -/
theorem sum_classes {κ κ' : Type*} [Fintype κ] [Fintype κ'] (h : IsMerge r r' p q)
    {f : E → κ} {f' : E → κ'} (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (hr : ∀ x y, r x y ↔ f x = f y) (hr' : ∀ x y, r' x y ↔ f' x = f' y)
    (w : κ → M) (w' : κ' → M) (hw : ∀ x, ¬ r x p → ¬ r x q → w (f x) = w' (f' x)) :
    ∑ c, w c + w' (f' p) = ∑ c', w' c' + (w (f p) + w (f q)) := by
  classical
  have hne : f p ≠ f q := fun e => h.not_rel ((hr p q).2 e)
  have hmem : f q ∈ Finset.univ.erase (f p) := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ w (Finset.mem_univ (f p)), ← Finset.add_sum_erase _ w hmem,
    ← Finset.add_sum_erase _ w' (Finset.mem_univ (f' p))]
  have key : ∑ c ∈ (Finset.univ.erase (f p)).erase (f q), w c =
      ∑ c ∈ Finset.univ.erase (f' p), w' c := by
    refine Finset.sum_nbij' (fun c => f' (Function.surjInv hf c))
      (fun c => f (Function.surjInv hf' c)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
      rw [← hr', h.rel_left_iff, hr, hr, Function.surjInv_eq hf]
      tauto
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
      have h' : ¬ r' (Function.surjInv hf' c) p := by rwa [hr', Function.surjInv_eq hf']
      rw [h.rel_left_iff, hr, hr] at h'
      tauto
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc
      set x := Function.surjInv hf c with hx
      have hcx : f x = c := Function.surjInv_eq hf c
      set y := Function.surjInv hf' (f' x) with hy
      have hxy : r' x y := (hr' _ _).2 (Function.surjInv_eq hf' (f' x)).symm
      rw [h.rel_iff_of_not (by rw [hr, hcx]; tauto) (by rw [hr, hcx]; tauto), hr] at hxy
      rw [← hxy, hcx]
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc
      set x := Function.surjInv hf' c with hx
      have hcx : f' x = c := Function.surjInv_eq hf' c
      set y := Function.surjInv hf (f x) with hy
      have hxy : r x y := (hr _ _).2 (Function.surjInv_eq hf (f x)).symm
      rw [← (hr' _ _).1 (h.le hxy), hcx]
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc
      rw [← hw (Function.surjInv hf c) (by rw [hr, Function.surjInv_eq hf]; tauto)
        (by rw [hr, Function.surjInv_eq hf]; tauto), Function.surjInv_eq hf]
  rw [key, ← add_assoc]
  abel

end Canon.LinkHomology.IsMerge
