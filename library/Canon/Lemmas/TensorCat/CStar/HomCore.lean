/-
The inner product that a positive trace gives on the morphisms of a semisimple C*-category.
-/
import Canon.Lemmas.TensorCat.CStar.Trace

/-!
# Inner products on morphism spaces

Let `D` be a semisimple C*-category with finitely many classes of simple objects and `tr` a family
of linear forms on the endomorphisms of its objects that is cyclic and positive on the identities
of the simple objects. Then `⟨f, g⟩ = tr (g ≫ f†)` is an inner product on every space of morphisms.

* `TensorCat.tr_eq_wTrace`: the trace is the weighted trace with its values on simple objects.
* `TensorCat.homCore`: the inner product.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

noncomputable section

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] [Finite (SimpleClass D)]
  (tr : ∀ m : D, (m ⟶ m) →ₗ[ℂ] ℂ)
  (hcomm : ∀ {m n : D} (f : m ⟶ n) (g : n ⟶ m), tr m (f ≫ g) = tr n (g ≫ f))
  (hpos : ∀ i : SimpleClass D, 0 < tr i.out (𝟙 i.out))

include hcomm hpos in
/-- A positive trace is the weighted trace with its values on the simple objects as weights. -/
theorem tr_eq_wTrace (Y : D) (x : Y ⟶ Y) :
    tr Y x = wTrace (fun i => (tr i.out (𝟙 i.out)).re) Y x := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition Y
  have h1 : ∑ a, (x ≫ dagger (d.v a)) ≫ d.v a = x := by
    calc ∑ a, (x ≫ dagger (d.v a)) ≫ d.v a = x ≫ ∑ a, dagger (d.v a) ≫ d.v a := by
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun a _ => Category.assoc _ _ _
      _ = x := by
          rw [d.sum_dagger_comp]
          exact Category.comp_id _
  have hre : ∀ i : SimpleClass D, tr i.out (𝟙 i.out) = ((tr i.out (𝟙 i.out)).re : ℂ) := fun i =>
    Complex.ext rfl (by simpa using (Complex.pos_iff.1 (hpos i)).2.symm)
  rw [wTrace_eq_sum _ d]
  conv_lhs => rw [← h1, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcomm, ← Category.assoc, comp_dagger_eq_daggerInner_smul, map_smul, ← hre, smul_eq_mul,
    mul_comm]

/-- **The inner product of morphisms** that a positive trace gives. -/
@[reducible]
def homCore (A B : D) : InnerProductSpace.Core ℂ (A ⟶ B) where
  inner f g := tr A (g ≫ dagger f)
  conj_inner_symm f g := by
    rw [tr_eq_wTrace tr hcomm hpos, tr_eq_wTrace tr hcomm hpos, ← wTrace_star]
    exact congrArg _ ((dagger_comp f (dagger g)).trans (by rw [dagger_dagger]))
  re_inner_nonneg f := by
    rw [tr_eq_wTrace tr hcomm hpos]
    exact (Complex.nonneg_iff.1 (wTrace_comp_dagger_nonneg _
      (fun i => (Complex.pos_iff.1 (hpos i)).1.le) f)).1
  add_left f g h := by rw [map_add, Preadditive.comp_add, map_add]
  smul_left f g r := by
    rw [dagger_smul, Linear.comp_smul, map_smul, smul_eq_mul]
  definite f h := by
    rw [tr_eq_wTrace tr hcomm hpos] at h
    exact (wTrace_comp_dagger_eq_zero_iff _ (fun i => (Complex.pos_iff.1 (hpos i)).1.le)
      (fun i _ => (Complex.pos_iff.1 (hpos i)).1) f).1 h

end TensorCat
