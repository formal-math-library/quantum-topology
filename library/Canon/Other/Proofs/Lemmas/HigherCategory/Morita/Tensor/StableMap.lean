import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Stable
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Stable cells along maps from the unit cell

A cocone in the value at a multi-simplex with tensor stable components in the cells is sent to a
tensor stable colimit along every map from the unit cell: the map is the one onto the ends of its
span, followed by the inclusion of the span, which sends cells to cells.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst)

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {l : MultiSimplex n}

/-- Inclusions of spans send cells to cells. -/
theorem exists_cellMap_comp_spanIncl {m : MultiSimplex n} (f : m ⟶ l) (c : Cell (span f)) :
    ∃ d : Cell l, cellMap c ≫ spanIncl f = cellMap d :=
  ⟨fun i ↦ ⟨((spanIncl f i).toOrderHom (c i).castSucc : ℕ), by
      have := isInert_spanIncl f i (c i)
      have := ((spanIncl f i).toOrderHom (c i).succ).2
      omega⟩,
    funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ match t with
      | 0 => Fin.ext rfl
      | 1 => Fin.ext (isInert_spanIncl f i (c i))))⟩

end MultiSimplex

namespace EnMonoidalQuasicategory

open MultiSimplex

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {J : Type} [SmallCategory J]

/-- A cocone with tensor stable components in the cells is sent to a tensor stable colimit along
every map from the unit cell. -/
theorem IsTensorStable.unitCellMap (hJ : IsWeakEquivalence (terminal.from (nerve J)))
    (hΔ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag J)))))
    {l : MultiSimplex n} {k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ C.diagram.obj (op l)}
    {z : (C.diagram.obj (op l)) _⦋0⦌} (hk : SSet.ι₁ ≫ k = SSet.const z)
    (h : ∀ c : Cell l, C.IsTensorStable (k ≫ C.diagram.map (cellMap c).op)
      ((C.diagram.map (cellMap c).op).app _ z))
    (φ : one n ⟶ l) :
    C.IsTensorStable (k ≫ C.diagram.map φ.op) ((C.diagram.map φ.op).app _ z) := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  let p := C.diagram.map (spanIncl φ).op
  have hkp : SSet.ι₁ ≫ k ≫ p = SSet.const (p.app _ z) := by
    rw [← Category.assoc, hk, SSet.const_comp]
  have main := IsTensorStable.endsMap (C := C) hJ hΔ
    (k := k ≫ p) (z := p.app _ z) ⟨_, SSet.Homotopy.ofCylinder (k ≫ p) rfl hkp, rfl⟩ fun c ↦ by
      obtain ⟨d, hd⟩ := exists_cellMap_comp_spanIncl φ c
      have e : p ≫ C.diagram.map (cellMap c).op = C.diagram.map (cellMap d).op := by
        rw [← Functor.map_comp, ← op_comp, hd]
      rw [Category.assoc, e, show (C.diagram.map (cellMap c).op).app _ (p.app _ z) =
        (C.diagram.map (cellMap d).op).app _ z from congrArg (fun q ↦ q.app (op ⦋0⦌) z) e]
      exact h d
  have e : p ≫ C.diagram.map (MultiSimplex.endsMap (span φ)).op = C.diagram.map φ.op := by
    rw [← Functor.map_comp, ← op_comp, ← eq_endsMap (isActive_toSpan φ), toSpan_comp]
  rw [Category.assoc, e, show (C.diagram.map (MultiSimplex.endsMap (span φ)).op).app _
    (p.app _ z) = (C.diagram.map φ.op).app _ z from congrArg (fun q ↦ q.app (op ⦋0⦌) z) e] at main
  exact main

end EnMonoidalQuasicategory

end Canon
