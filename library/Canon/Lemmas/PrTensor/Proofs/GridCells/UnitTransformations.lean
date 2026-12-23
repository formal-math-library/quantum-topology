import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.UnitCells
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Members

/-!
# Equivalences of diagrams of families that keep the indices

A 1-cell of finite families of locally presentable categories that has an inverse up to isomorphism
and keeps the indices lies over an identity.

## Main results

* `PrTensor.isEquivalence_of_hasInverse`, `PrTensor.isUnitArrow_of_hasInverse`
* `PrTensor.KeepsIndices.of_iso`: isomorphic transformations keep the indices.
-/

universe w u

open CategoryTheory Simplicial SSet Bicategory InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open Supplements (HasInverse)
open PrTensor.AlgebraPoints (IsUnitArrow)

namespace PrTensor

/-- An isomorphism of pointed finite sets that keeps the numbers of the points is an identity. -/
theorem mk₁_eq_id_of_isIso {a b : ℕ} (f : FinPtd.of.{u} a ⟶ FinPtd.of b) [IsIso f]
    (h : ∀ i : Fin a, Option.map Fin.val (f i) = some (i : ℕ)) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} a)) := by
  have hs : a = b := by
    refine le_antisymm (le_of_forall_lt fun i hi => ?_) (le_of_forall_lt fun j hj => ?_)
    · obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 (h ⟨i, hi⟩)
      exact hj.symm.trans_lt j.2
    · have e : (inv f ⟨j, hj⟩).bind f = some ⟨j, hj⟩ := congrFun (IsIso.inv_hom_id f) ⟨j, hj⟩
      obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 e
      have := h i
      rw [hi] at this
      exact (Option.some_injective _ this).trans_lt i.2
  exact mk₁_finPtd_eq rfl hs.symm fun i j hij => (h i).trans (congrArg some hij)

variable {k : Type w} [Field k]

/-- The functor of a 1-cell with an inverse is an equivalence. -/
theorem isEquivalence_of_hasInverse {x y : PrOp2.{w} k} {f : x ⟶ y} (hf : HasInverse f) :
    f.functor.IsEquivalence :=
  have ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  .mk' g.functor ⟨η.inv.natTrans, η.hom.natTrans, congrArg PrOp2.Hom₂.natTrans η.inv_hom_id,
    congrArg PrOp2.Hom₂.natTrans η.hom_inv_id⟩ ⟨ε.hom.natTrans, ε.inv.natTrans,
      congrArg PrOp2.Hom₂.natTrans ε.hom_inv_id, congrArg PrOp2.Hom₂.natTrans ε.inv_hom_id⟩

/-- A 1-cell with an inverse that keeps the indices is an equivalence over an identity. -/
theorem isUnitArrow_of_hasInverse {x y : PrOp2.{w} k} {f : x ⟶ y} (hf : HasInverse f)
    (h : ∀ i : Fin x.size, Option.map Fin.val (f.index i) = some (i : ℕ)) :
    IsUnitArrow (PrOp2.proj k) f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := id hf
  have : IsIso f.index := ⟨g.index, η.hom.2, ε.hom.2⟩
  exact ⟨hf, mk₁_eq_id_of_isIso f.index h⟩

variable {K : SSet.{w + 2}} {X Y : Diagrams K (PrOp2.{w} k)}

/-- A transformation isomorphic to one that keeps the indices keeps them. -/
theorem KeepsIndices.of_iso {σ τ : X ⟶ Y} (hσ : KeepsIndices σ) (e : σ ≅ τ) : KeepsIndices τ :=
  fun s i => (congrArg (fun f => Option.map Fin.val (f i)) (e.hom.app s).2).symm.trans (hσ s i)

end PrTensor
