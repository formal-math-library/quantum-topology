/-
The normalised Frobenius–Perron dimension of an indecomposable module category is unique.
-/
import Canon.Lemmas.TensorCat.StrongFrobenius.Connected

/-!
# Uniqueness of the normalised Frobenius–Perron dimension

Let `M` be an indecomposable semisimple module category, with finitely many classes of simple
objects, over a fusion category `C`.

* `TensorCat.IsNormalizedFPdim.eq_of_isIndecomposableAction`: two normalised Frobenius–Perron
  dimensions on `M` are equal. This is the uniqueness half of the Frobenius–Perron theorem:
  at a simple object where the ratio of the two functions is least, the difference of one
  and the multiple of the other vanishes, hence it vanishes at every simple object reached
  from it by the action, which is every simple object; the normalisation makes the ratio `1`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section Unique

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M]
  [IsSemisimple M] [Finite (SimpleClass M)]

/-- **Uniqueness of the normalised Frobenius–Perron dimension.** On an indecomposable
semisimple module category with finitely many classes of simple objects over a fusion
category, any two normalised Frobenius–Perron dimensions are equal. -/
theorem IsNormalizedFPdim.eq_of_isIndecomposableAction (hM : IsIndecomposableAction C M)
    {d d' : M → ℝ} (h : IsNormalizedFPdim k C M d) (h' : IsNormalizedFPdim k C M d') (m : M) :
    d m = d' m := by
  classical
  have := Fintype.ofFinite (SimpleClass M)
  -- there is a simple object
  obtain ⟨x, hx⟩ := hM.1
  obtain ⟨s₀, hs₀, -⟩ := (IsSemisimple.isSemisimpleObject x).exists_simple_retract hx
  have hne : Nonempty (SimpleClass M) := ⟨SimpleClass.mk s₀⟩
  -- a class where the ratio `d' / d` is least
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a : SimpleClass M => d' a.out / d a.out
  set t : ℝ := d' a₀.out / d a₀.out with ht
  have hdpos : ∀ s : M, Simple s → 0 < d s := fun s hs => h.pos s hs
  have hge : ∀ s : M, Simple s → t * d s ≤ d' s := by
    intro s hs
    obtain ⟨a, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out s hs
    have h1 := ha₀ a
    rw [h.eq_of_iso e, h'.eq_of_iso e] at h1
    exact (le_div_iff₀ (hdpos s hs)).1 h1
  have ht0 : d' a₀.out = t * d a₀.out := by
    rw [ht, div_mul_cancel₀ _ (hdpos a₀.out inferInstance).ne']
  have hle : ∀ s : M, Simple s → d' s ≤ t * d s := by
    intro s hs
    obtain ⟨X, f, hf⟩ := hM.exists_hom_ne_zero k a₀.out s
    obtain ⟨n, S, b, i, hS, ⟨hb⟩, ⟨e⟩, ⟨ei⟩⟩ := exists_bicone_simple_of_hom_ne_zero k f hf
    have hsum : ∑ j, (d' (S j) - t * d (S j)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h'.add b hb, ← h.add b hb,
        h'.eq_of_iso e, h.eq_of_iso e, h'.actionObj, h.actionObj, ht0]
      ring
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ d' (S j) - t * d (S j) := fun j _ =>
      sub_nonneg.2 (hge (S j) (hS j))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum i (Finset.mem_univ i)
    rw [h'.eq_of_iso ei, h.eq_of_iso ei] at hi
    linarith
  have heq : ∀ s : M, Simple s → d' s = t * d s := fun s hs => le_antisymm (hle s hs) (hge s hs)
  -- the normalisation gives `t = 1`
  have htpos : 0 < t := div_pos (h'.pos _ inferInstance) (h.pos _ inferInstance)
  have hN : 0 < FPdimCat k C := FPdimCat_pos k C
  have ht2 : t ^ 2 = 1 := by
    have h1 : ∑ a : SimpleClass M, d' a.out ^ 2 = t ^ 2 * ∑ a : SimpleClass M, d a.out ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [heq a.out inferInstance, mul_pow]
    rw [h'.sum_sq_eq, h.sum_sq_eq] at h1
    exact mul_right_cancel₀ hN.ne' (by rw [← h1, one_mul])
  have ht1 : t = 1 := by nlinarith
  -- every object is a direct sum of simple objects
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k m
  rw [← h.eq_of_iso e, ← h'.eq_of_iso e, h.add b hb, h'.add b hb]
  exact Finset.sum_congr rfl fun j _ => by rw [heq (S j) (hS j), ht1, one_mul]

end Unique

end TensorCat
