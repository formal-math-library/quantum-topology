/-
Braided G-crossed fusion categories of a given rank.
-/
import Canon.Lemmas.TensorCat.GCrossed.Assembly
import Canon.TensorCat.Gauging.CrossedFunctor

/-!
# Braided G-crossed fusion categories of a given rank

The proofs bundle a fusion category with `r` classes of simple objects and a braided `G`-crossed
structure into one object `TensorCat.GCrossedFusion k G r`.  These are the official braided
`G`-crossed fusion categories `TensorCat.BraidedGCrossedFusion k G` whose rank is `r`.

## Main result

* `Published3.Links.gCrossedFusionEquiv`: the bijection, which keeps the category and the braided
  `G`-crossed structure.
-/

universe w w' v u

namespace Published3.Links

open TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {r : ℕ}

/-- **Braided `G`-crossed fusion categories.**  The braided `G`-crossed fusion categories with `r`
classes of simple objects of the proofs are the official ones of rank `r`: the same fusion category
with the same braided `G`-crossed structure. -/
def gCrossedFusionEquiv : GCrossedFusion.{w, w', v, u} k G r ≃
    {X : BraidedGCrossedFusion.{w, w', v, u} k G // rank X.carrier = r} where
  toFun x := ⟨{ carrier := x.C, isFusion := x.fusion, crossed := x.S }, x.rank_eq⟩
  invFun X := { C := X.1.carrier, fusion := X.1.isFusion, S := X.1.crossed, rank_eq := X.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the braided `G`-crossed structure, so two objects are equivalent as braided
`G`-crossed categories exactly when their images are. -/
theorem isEquivalent_gCrossedFusionEquiv_iff (x y : GCrossedFusion.{w, w', v, u} k G r) :
    (gCrossedFusionEquiv x).1.crossed.IsEquivalent (gCrossedFusionEquiv y).1.crossed ↔
      x.S.IsEquivalent y.S := Iff.rfl

end Published3.Links
