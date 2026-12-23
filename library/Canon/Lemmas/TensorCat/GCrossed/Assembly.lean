/-
Rank-finiteness for braided G-crossed fusion categories, from a bound of the dimension.
-/
import Canon.Lemmas.TensorCat.GCrossed.FixedCategory
import Canon.Lemmas.TensorCat.GCrossed.Equivalence
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Structure
import Canon.Lemmas.Ocneanu.FusionTables
import Canon.RingTheory.FrobeniusPerronDim

/-!
# Rank-finiteness for braided G-crossed fusion categories, from a bound of the dimension

Let `k` be an algebraically closed field of characteristic zero, `G` a finite group and `r` a
number.  If the Frobenius–Perron dimension of the fusion categories over `k` with `r` classes of
simple objects that carry a braided `G`-crossed structure is at most `L`, then among
sufficiently many braided `G`-crossed fusion categories with `r` classes of simple objects two
are equivalent (`TensorCat.exists_bound_isEquivalent_of_FPdimCat_le`).

By Ocneanu rigidity the underlying fusion categories fall into boundedly many classes of tensor
equivalence (`TensorCat.Ocneanu.exists_bound_fusion_of_FPdimCat_le`).  A braided `G`-crossed
structure on a category tensor equivalent to `C₀` is equivalent to one on `C₀`
(`TensorCat.BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent`), and on `C₀` there are
finitely many up to equivalence (`TensorCat.BraidedGCrossed.exists_bound_isEquivalent`), with a
bound that depends on `C₀`; the two-level pigeonhole principle
`TensorCat.exists_bound_of_forall_exists_bound` turns these bounds into one.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace TensorCat

set_option linter.checkUnivs false in
/-- A fusion category over `k` with `r` classes of simple objects and a braided `G`-crossed
structure, as one object: the families of such categories are families of these.  (As for
`CategoryTheory.Cat`, the two universes of the category occur together only.) -/
structure GCrossedFusion (k : Type w) [Field k] (G : Type w') [Group G] (r : ℕ) where
  /-- The objects of the category. -/
  C : Type u
  /-- The morphisms of the category. -/
  [category : Category.{v} C]
  /-- The addition of morphisms. -/
  [preadditive : Preadditive C]
  /-- The multiplication of morphisms by scalars. -/
  [linear : Linear k C]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory C]
  /-- The category is a fusion category. -/
  fusion : IsFusion k C
  /-- The braided `G`-crossed structure. -/
  S : BraidedGCrossed k G C
  /-- The category has `r` classes of simple objects. -/
  rank_eq : rank C = r

namespace GCrossedFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] {r : ℕ}
  (x : GCrossedFusion.{w, w', v, u} k G r)

/-- The category structure on the objects of `x`. -/
instance : Category.{v} x.C := x.category

/-- The addition of morphisms in the category of `x`. -/
instance : Preadditive x.C := x.preadditive

/-- The `k`-linear structure of the category of `x`. -/
instance : Linear k x.C := x.linear

/-- The tensor product of the category of `x`. -/
instance : MonoidalCategory x.C := x.monoidal

/-- The category of `x` is a fusion category. -/
instance : IsFusion k x.C := x.fusion

end GCrossedFusion

/-- **Rank-finiteness for braided `G`-crossed fusion categories, from a bound of the
dimension.**  Let `k` be algebraically closed with `CharZero k` and `G` a finite group.  If the
Frobenius–Perron dimension of the fusion categories over `k` with `r` classes of simple objects
that carry a braided `G`-crossed structure is at most `L`, then some bound `N` exists such that
among any `N + 1` braided `G`-crossed fusion categories with `r` classes of simple objects two
are equivalent. -/
theorem exists_bound_isEquivalent_of_FPdimCat_le (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type w') [Group G] [Finite G] (r : ℕ) (L : ℝ)
    (hL : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [IsFusion k C], BraidedGCrossed k G C → rank C = r → FPdimCat k C ≤ L) :
    ∃ N : ℕ, ∀ (C : Fin (N + 1) → Type u) [∀ i, Category.{v} (C i)]
      [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
      [∀ i, IsFusion k (C i)] (S : ∀ i, BraidedGCrossed k G (C i)),
      (∀ i, rank (C i) = r) →
      ∃ i j, i ≠ j ∧ (S i).IsEquivalent (S j) := by
  obtain ⟨B, hB⟩ := Ocneanu.exists_bound_fusion_of_FPdimCat_le.{w, v, u} k r L
  obtain ⟨N, hN⟩ := exists_bound_of_forall_exists_bound
    (fun x y : GCrossedFusion.{w, w', v, u} k G r => IsTensorEquivalent k x.C y.C)
    (fun x y => x.S.IsEquivalent y.S) (fun _ _ h => h.symm) B
    (fun f => hB (fun i => (f i).C) (fun i => (f i).rank_eq)
      fun i => hL (f i).C (f i).S (f i).rank_eq)
    (fun x => by
      obtain ⟨K, hK⟩ := BraidedGCrossed.exists_bound_isEquivalent k G x.C
      refine ⟨K, fun f hf => ?_⟩
      choose S₀ hS₀ using fun i =>
        BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent (f i).S (hf i)
      obtain ⟨i, j, hij, h⟩ := hK S₀
      exact ⟨i, j, hij, BraidedGCrossed.isEquivalent_trans
        (BraidedGCrossed.isEquivalent_trans (BraidedGCrossed.isEquivalent_symm (hS₀ i)) h)
        (hS₀ j)⟩)
  exact ⟨N, fun C _ _ _ _ _ S hr => hN fun i => ⟨C i, inferInstance, S i, hr i⟩⟩

end TensorCat
