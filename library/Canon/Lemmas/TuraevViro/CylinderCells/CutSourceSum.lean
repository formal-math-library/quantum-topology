/-
The operator of a combinatorial cobordism when an edge is drawn on its first surface.
-/
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.TuraevViro.CylinderCells.CutLabelHom
import Canon.Lemmas.TuraevViro.CylinderCells.CutLabels
import Canon.Lemmas.TuraevViro.CylinderCells.LabelSummand

/-!
# The operator when an edge is drawn on the first surface

When an edge is drawn on the first surface of a combinatorial cobordism, its operator is the erasure
of that edge followed by the old operator.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_cutSource`: the operator after the cut.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet CombinatorialMapB
open scoped TensorProduct DirectSum

namespace TuraevViro.CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} {W : CombinatorialCobordism N₁ N₂}
  {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (hW : W.Restricts o b o₁ b₁ o₂ b₂)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {ι : D₁ → D'}
  {d : D'} (h : N'.IsEdgeErasure N₁ ι d) (ho : ∀ x, o₁.1 x = o'.1 (ι x))
  (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
  (hbase : ∀ f, ι (b₁.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
    b'.1 (N'.face (ι (b₁.1 f))) = ι (b₁.1 f))
  {q : (W.cutSource h).manifold.EdgeOrientation} {s : (W.cutSource h).manifold.FirstSides}
  (H : W.manifold.CutChoices (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
    (W.source.face_cutLeft h.mirror)
    (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) o b q s)
  (hC : (W.cutSource h).Restricts q s o' b' o₂ b₂)

include H in
/-- The operator of a cobordism with an edge drawn on the first surface. -/
theorem operatorOf_cutSource : operatorOf hC k r Dg =
    operatorOf hW k r Dg ∘ₗ weightedEraseEdge k h ho hd hd' hbase b₁.2 r.1 := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite W.manifold.toCellGluing.MEdge
  let ε := W.manifold.cutMEdge (W.source.cutCell h.mirror)
    (W.source.not_isInterior_cutLeft h.mirror) (W.source.face_cutLeft h.mirror)
    (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source)
  have : Fintype (W.cutSource h).manifold.toCellGluing.MEdge := Fintype.ofEquiv _ ε
  refine stateSpace_hom_ext' fun l₁ => LinearMap.ext fun x => ?_
  let Φ : (W.manifold.toCellGluing.MEdge → SimpleClass C) →
      (W.cutSource h).manifold.toCellGluing.MEdge → SimpleClass C :=
    fun l e => (ε.symm e).elim (l₁ (N'.edge d)) l
  have hΦ₀ : ∀ l, Φ l (ε none) = l₁ (N'.edge d) := fun l => by
    simp only [Φ, Equiv.symm_apply_apply, Option.elim]
  have hΦ : ∀ l e, Φ l (ε (some e)) = l e := fun l e => by
    simp only [Φ, Equiv.symm_apply_apply, Option.elim]
  have hV : (W.cutSource h).manifold.twiceVertexNumber = W.manifold.twiceVertexNumber :=
    W.manifold.twiceVertexNumber_cutFace _ _ _ _
  have hinj : Function.Injective Φ := fun l l' hl => funext fun e => by
    rw [← hΦ l, hl, hΦ]
  have hsrc : ∀ l, (fun e => Φ l ((W.cutSource h).source.edge e).1) = l₁ ↔
      (fun e => l (W.source.edge e).1) = fun e => l₁ (h.edgeMap e) := fun l => by
    have key : ∀ e, Φ l ((W.cutSource h).source.edge (h.edgeMap e)).1 = l (W.source.edge e).1 :=
      fun e => (congrArg (Φ l) (W.cutSource_source_edge h e)).trans (hΦ l _)
    refine ⟨fun hl => funext fun e => (key e).symm.trans (congrFun hl _),
      fun hl => funext fun e => ?_⟩
    by_cases he : e = N'.edge d
    · rw [he]
      exact (congrArg (Φ l) (W.cutSource_source_edge_new h)).trans (hΦ₀ l)
    · obtain ⟨e, rfl⟩ : e ∈ Set.range h.edgeMap := by rwa [h.range_edgeMap]
      exact (key e).trans (congrFun hl e)
  have hterm : ∀ l, labelOperator hC k (Φ l) (labelIncl k C N' o' b'.1 l₁ x) =
      labelOperator hW k l (labelIncl k C N₁ o₁ b₁.1 (fun e => l₁ (h.edgeMap e))
        (eraseEdgeTensor k h ho hd hd' hbase b₁.2 (fun e => (l₁ e).out) x)) := fun l => by
    by_cases hl : (fun e => l (W.source.edge e).1) = fun e => l₁ (h.edgeMap e)
    · have h₂ : (fun e => Φ l ((W.cutSource h).target.edge e).1) =
          fun e => l (W.target.edge e).1 :=
        funext fun e => (congrArg (Φ l) (W.cutSource_target_edge h e)).trans (hΦ l _)
      refine (labelOperator_labelIncl hC k ((hsrc l).2 hl) h₂ x).trans
        (Eq.trans ?_ (labelOperator_labelIncl hW k hl rfl _).symm)
      refine congrArg (labelIncl k C N₂ o₂ b₂.1 _) ?_
      exact LinearMap.congr_fun (labelHom_cutSource hW k h ho hd hd' hbase H hC
        (X := fun e => (l e).out) (fun e => congrArg SimpleClass.out (hΦ l e))
        (Y := fun e => (l₁ e).out) _ _ _ _) x
    · exact (labelOperator_labelIncl_of_ne hC k (mt (hsrc l).1 hl) x).trans
        (labelOperator_labelIncl_of_ne hW k hl _).symm
  have h₀ : ∀ l, l ∉ Set.range Φ → labelOperator hC k l (labelIncl k C N' o' b'.1 l₁ x) = 0 :=
    fun l hl => labelOperator_labelIncl_of_ne hC k (fun h' => hl ⟨fun e => l (ε (some e)), by
      funext e
      obtain ⟨e | e, rfl⟩ := ε.surjective e
      · exact (hΦ₀ _).trans ((congrFun h' (N'.edge d)).symm.trans
          (congrArg l (W.cutSource_source_edge_new h)))
      · exact hΦ _ _⟩) x
  have hw : ∀ l, ∏ᶠ e, (W.cutSource h).manifold.edgeWeight k r.1 (Φ l) e =
      r.1 (l₁ (N'.edge d)) * ∏ᶠ e, W.manifold.edgeWeight k r.1 l e := fun l =>
    (W.manifold.finprod_edgeWeight_cutFace _ _ _ _ k r.1 (Φ l)).trans (congrArg₂ _
      (congrArg r.1 (hΦ₀ l)) (congrArg (fun l => ∏ᶠ e, W.manifold.edgeWeight k r.1 l e)
        (funext (hΦ l))))
  refine (operatorOf_apply hC k r Dg _).trans (Eq.trans ?_ ((congrArg (operatorOf hW k r Dg)
    (weightedEraseEdge_labelIncl k h ho hd hd' hbase b₁.2 r.1 l₁ x)).trans
      ((map_smul _ _ _).trans (congrArg _ (operatorOf_apply hW k r Dg _)))).symm)
  rw [hV, smul_comm]
  refine congrArg _ ?_
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.smul_sum]
  refine (Fintype.sum_of_injective Φ hinj _ _ (fun l hl => ?_) fun l => ?_).symm
  · exact (congrArg _ (h₀ l hl)).trans (smul_zero _)
  · exact (smul_smul _ _ _).trans (congrArg₂ _ (hw l).symm (hterm l).symm)

end TuraevViro.CombinatorialCobordism
