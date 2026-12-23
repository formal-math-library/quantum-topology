import Canon.Models.FinalPoint.IdPoint
import Canon.Models.FinalPoint.LastExtend

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

open SSet

/-- `κ(t, w)`: `2` if `w = 1`, else `t`; a monotone map `[1] × [1] ⟶ [2]`. -/
def squareVal (t w : Fin 2) : Fin 3 :=
  ⟨if w.val = 1 then 2 else t.val, by
    have := t.isLt
    split_ifs <;> omega⟩

/-- `κ` is monotone. -/
theorem squareVal_mono {t t' w w' : Fin 2} (ht : t ≤ t') (hw : w ≤ w') :
    squareVal t w ≤ squareVal t' w' := by
  rw [Fin.le_iff_val_le_val] at ht hw ⊢
  change (if w.val = 1 then 2 else t.val) ≤ (if w'.val = 1 then 2 else t'.val)
  have := t'.isLt
  have := w'.isLt
  split_ifs <;> omega

/-- The map `Δ¹ ⊗ Δ¹ ⟶ Δ²` of `κ`, built simplexwise; natural by construction. -/
def squareMap : (Δ[1] ⊗ Δ[1] : SSet.{v}) ⟶ Δ[2] where
  app _ := ↾fun q => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j => squareVal ((stdSimplex.objEquiv q.1).toOrderHom j)
        ((stdSimplex.objEquiv q.2).toOrderHom j),
      fun _ _ h => squareVal_mono ((stdSimplex.objEquiv q.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv q.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The side `w = 0` of `squareMap`: the edge `0 → 1` of `Δ²`. -/
theorem lift_const_zero_squareMap :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (squareMap : (Δ[1] ⊗ Δ[1] : SSet.{v}) ⟶ _)
      = SSet.stdSimplex.map (initSeg (Nat.le_succ 1)) := by
  ext n a
  rfl

/-- The side `w = 1` of `squareMap`: constant at the vertex `2` of `Δ²`. -/
theorem lift_const_one_squareMap :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (squareMap : (Δ[1] ⊗ Δ[1] : SSet.{v}) ⟶ _)
      = const (stdSimplex.obj₀Equiv.symm 2) := by
  ext n a
  rfl

/-- The square `Δ¹ ⊗ Δ¹ ⟶ S` of an edge `e`: `e` at `w = 0`, the degenerate edge at `Δ⁰` at
`w = 1`. -/
def edgeSquare (e : Spc.{u} _⦋1⦌) : Δ[1] ⊗ Δ[1] ⟶ Spc.{u} :=
  squareMap ≫ yonedaEquiv.symm ((lastExtend 1 e).1)

/-- The side `w = 0` of `edgeSquare e` is `e`. -/
theorem edgeSquare_zero (e : Spc.{u} _⦋1⦌) :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ edgeSquare e = yonedaEquiv.symm e := by
  rw [edgeSquare, ← Category.assoc, lift_const_zero_squareMap, yonedaEquiv_symm_naturality_left,
    (lastExtend 1 e).2.2]

/-- The side `w = 1` of `edgeSquare e` is constant at `Δ⁰`. -/
theorem edgeSquare_one (e : Spc.{u} _⦋1⦌) :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ edgeSquare e = const pt.{u} := by
  rw [edgeSquare, ← Category.assoc, lift_const_one_squareMap, const_comp]
  exact congrArg const (vertex_ext _ _ (lastExtend 1 e).2.1)

/-- The edge of `S` of a vertex `u` of `S^{Δ¹}`. -/
def edgeOf (x : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌) : Spc.{u} _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌)) ≫
    MonoidalClosed.uncurry (yonedaEquiv.symm x))

/-- A vertex of `S^{Δ¹}` is the diagram vertex of its edge. -/
theorem diagramVertex_edgeOf (x : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌) :
    diagramVertex (yonedaEquiv.symm (edgeOf x)) = x := by
  have h : fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌)) =
      𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [diagramVertex, edgeOf, Equiv.symm_apply_apply, ← Category.assoc, h, Category.id_comp,
    MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- The curried square at a vertex `w` of `Δ¹` is the diagram vertex of the side at `w`. -/
theorem curry_app_vertex {X : SSet.{v}} (Q : Δ[1] ⊗ Δ[1] ⟶ X) (w : Δ[1] _⦋0⦌) :
    (MonoidalClosed.curry Q).app _ w = diagramVertex (lift (𝟙 Δ[1]) (const w) ≫ Q) := by
  apply yonedaEquiv.symm.injective
  have h : Δ[1] ◁ (const w : Δ[0] ⟶ Δ[1]) = fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (const w) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id])
      (by rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, comp_const])
  rw [diagramVertex, Equiv.symm_apply_apply, yonedaEquiv_symm_zero, ← const_comp,
    ← MonoidalClosed.curry_natural_left, h, Category.assoc]

/-- Evaluating the curried constant diagram `Δ¹ ⊗ Δ⁰ ⟶ Δ¹ ⟶ X` at a vertex `v` of `Δ¹`. -/
theorem curry_fst_evAt {X : SSet.{v}} (g : Δ[1] ⟶ X) (w : Δ[1] _⦋0⦌) :
    MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ g) ≫ lift (const w) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const (g.app _ w) := by
  rw [curry_evAt, lift_fst_assoc, const_comp]

/-- The map `Δ¹ ⟶ S^{Δ¹}` of the square of `f` and `id_{Δ⁰}`, for a vertex `x` of `S^{Δ¹}`. -/
def squareCurry (x : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌) : Δ[1] ⟶ (ihom Δ[1]).obj Spc.{u} :=
  MonoidalClosed.curry (edgeSquare (edgeOf x))

/-- The `0`-end of `squareCurry x` is `x`. -/
theorem squareCurry_zero (x : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌) :
    (squareCurry x).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
  rw [squareCurry, curry_app_vertex, edgeSquare_zero, diagramVertex_edgeOf]

/-- The `1`-end of `squareCurry x` is `id_{Δ⁰}`. -/
theorem squareCurry_one (x : ((ihom Δ[1]).obj Spc.{u}) _⦋0⦌) :
    (squareCurry x).app _ (stdSimplex.obj₀Equiv.symm 1) = idPt.{u} := by
  rw [squareCurry, curry_app_vertex, edgeSquare_one]
  rfl

end SSet
