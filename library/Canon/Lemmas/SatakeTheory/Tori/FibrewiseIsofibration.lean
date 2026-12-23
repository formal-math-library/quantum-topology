import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase

/-!
# Fibrewise isofibrations between coCartesian fibrations

An inner fibration between coCartesian fibrations over the nerve of a category that keeps
coCartesian edges and is an isofibration on each fibre lifts coCartesian edges, and is an
isofibration.

## Main results

* `SatakeTheory.exists_isCoCartesianEdge_lift`: lifts of coCartesian edges.
* `SatakeTheory.isIsofibration_of_fibres`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace SatakeTheory

variable {D : Type u} [Category.{0} D] {Y Z : SSet.{u}} {qY : Y ⟶ nerve D} {qZ : Z ⟶ nerve D}
  {v : Y ⟶ Z} [InnerFibration v] (hv : v ≫ qZ = qY) (hqY : IsCoCartesianFibration qY)
  (hqZ : IsCoCartesianFibration qZ)
  (hv' : ∀ e, IsCoCartesianEdge qY e → IsCoCartesianEdge qZ (v.app _ e))
  (hiso : ∀ s, InfinityCat.IsIsofibration (InfinityCat.fibreMap v hv s))

include hqY hqZ hv' hiso

/-- **A coCartesian edge lifts** to one that starts at a given vertex. -/
theorem exists_isCoCartesianEdge_lift (y : Y _⦋0⦌) {g : Z _⦋1⦌} (hg : IsCoCartesianEdge qZ g)
    (hy : Z.δ 1 g = v.app _ y) :
    ∃ e, Y.δ 1 e = y ∧ v.app _ e = g ∧ IsCoCartesianEdge qY e := by
  have := hqZ.1
  have := hqY.1
  have : Quasicategory Z := quasicategory_of_innerFibration qZ
  have : Quasicategory Y := quasicategory_of_innerFibration qY
  obtain ⟨eY, hY₁, hYf, hYc⟩ := hqY.2 y (qZ.app _ g) (by
    rw [← δ_naturality_apply, hy, ← NatTrans.comp_app_apply, hv])
  -- the lift of the image has a coCartesian image over one edge out of one vertex
  let a : Edge (v.app _ y) (Z.δ 0 (v.app _ eY)) :=
    Edge.mk (v.app _ eY) (by rw [← δ_naturality_apply, hY₁]) rfl
  let b : Edge (v.app _ y) (Z.δ 0 g) := Edge.mk g hy rfl
  have hab : qZ.app _ a.edge = qZ.app _ b.edge := by
    change (v ≫ qZ).app _ eY = qZ.app _ g
    rw [hv, hYf]
  obtain ⟨hb, i, hi, hc, hii⟩ := IsCoCartesianEdge.exists_comparison (e := a) (hv' _ hYc)
    (e₁ := b) hg hab
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hc
  -- lift the comparison to an invertible edge of the fibre
  let s : (nerve D) _⦋0⦌ := qZ.app _ (Z.δ 0 (v.app _ eY))
  have his : qZ.app _ i.edge = (nerve D).σ 0 s := ComposableArrows.ext₁
    (congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      ((δ_naturality_apply qZ 1 i.edge).symm.trans (congrArg (qZ.app _) i.src_eq)))
    ((congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      ((δ_naturality_apply qZ 0 i.edge).symm.trans
        ((congrArg (qZ.app _) i.tgt_eq).trans hb))))
    (by
      simp only [arrowBelow, nerve.homEquiv, Equiv.coe_fn_mk, eqToHom_comp_iff,
        comp_eqToHom_iff, eqToHom_trans] at hi
      refine hi.trans ?_
      rw [show ComposableArrows.hom ((nerve D).σ 0 s) = 𝟙 (ComposableArrows.obj' s 0) from
        CategoryTheory.Functor.map_id s 0]
      erw [Category.id_comp, eqToHom_trans]
      rfl)
  have hmem : i.edge ∈ (fibre qZ s).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, his.symm⟩
  have hy₀ : qY.app _ (Y.δ 0 eY) = s := by
    rw [← hv]
    exact congrArg (qZ.app _) (δ_naturality_apply v 0 eY)
  let y₀ : (fibre qY s : SSet.{u}) _⦋0⦌ :=
    ⟨Y.δ 0 eY, (Subcomplex.mem_ofSimplex_obj_iff s _).2
      ⟨𝟙 _, (ConcreteCategory.congr_hom ((nerve D).map_id _) s).trans hy₀.symm⟩⟩
  let z : (fibre qZ s : SSet.{u}) _⦋0⦌ := ⟨Z.δ 0 g,
    i.tgt_eq ▸ (fibre qZ s).map (SimplexCategory.δ 0).op hmem⟩
  let i' : Edge ((InfinityCat.fibreMap v hv s).app _ y₀) z := Edge.mk ⟨i.edge, hmem⟩
    (Subtype.ext (i.src_eq.trans (δ_naturality_apply v 0 eY).symm)) (Subtype.ext i.tgt_eq)
  obtain ⟨y', j, ⟨J⟩, hj⟩ := (hiso s).2.2.2 y₀ z i'
    (IsCoCartesianEdge.invStruct_fibre i' (isCoCartesianEdge_of_isInvertibleEdge hqZ.1 i
      ((SSet.isInvertibleEdge_iff_isIso_homMk i).2 hii)))
  -- the composite lies over the given edge
  obtain ⟨σ, hσ₂, hσ₀, hσv⟩ := exists_two_simplex_of_innerFibration (p := v) ‹_› eY j.edge.1
    (congrArg Subtype.val j.src_eq).symm c.simplex c.d₂
    (c.d₀.trans (congrArg Subtype.val hj).symm)
  refine ⟨Y.δ 1 σ, ?_, ?_, IsCoCartesianEdge.long_of_triangle hqY.1 σ (hσ₂.symm ▸ hYc)
    (hσ₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hqY.1 (j.map (fibre qY s).ι)
      ⟨(J.map (fibre qY s).ι).ofEq rfl⟩)⟩
  · rw [← hY₁, ← hσ₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ
  · rw [δ_naturality_apply, hσv]
    exact c.d₁

/-- **An inner fibration between coCartesian fibrations** that keeps coCartesian edges and is an
isofibration on each fibre is an isofibration. -/
theorem isIsofibration_of_fibres : InfinityCat.IsIsofibration v := by
  have := hqZ.1
  have := hqY.1
  have : Quasicategory Z := quasicategory_of_innerFibration qZ
  have : Quasicategory Y := quasicategory_of_innerFibration qY
  refine ⟨inferInstance, inferInstance, inferInstance, fun y z f hf => ?_⟩
  obtain ⟨I⟩ := hf
  obtain ⟨e, he, hef, hec⟩ := exists_isCoCartesianEdge_lift hv hqY hqZ hv' hiso y
    (isCoCartesianEdge_of_isInvertibleEdge hqZ.1 f ⟨I.ofEq rfl⟩) f.src_eq
  have hq : qZ.app _ f.edge = qY.app _ e := by rw [← hv, NatTrans.comp_app_apply, hef]
  obtain ⟨J⟩ := IsCoCartesianEdge.isInvertibleEdge_of_base hqY.1 (Edge.mk e he rfl) hec
    ⟨(I.map qZ).ofEq hq⟩
  exact ⟨_, Edge.mk e he rfl, ⟨J.ofEq rfl⟩, hef⟩

end SatakeTheory
