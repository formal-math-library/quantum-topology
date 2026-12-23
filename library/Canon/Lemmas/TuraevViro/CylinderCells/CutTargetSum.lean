/-
The operator of a combinatorial cobordism when an edge is drawn on its second surface.
-/
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.TuraevViro.CylinderCells.CutLabelHom
import Canon.Lemmas.TuraevViro.CylinderCells.CutLabels
import Canon.Lemmas.TuraevViro.CylinderCells.LabelSummand

/-!
# The operator when an edge is drawn on the second surface

When an edge is drawn on the second surface of a combinatorial cobordism, its operator is followed
by the operator of the addition of the edge.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_cutTarget`: the operator with a new edge on the
  second surface.
-/

universe w v u t

open CategoryTheory MonoidalCategory TensorCat StringNet CombinatorialMapB
open scoped TensorProduct

namespace StringNet

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The component of a vector with an edge added in the summand of a labelling. -/
theorem labelProj_weightedAddEdge (r : SimpleClass C → k) (l : E → SimpleClass C)
    (y : labelSumSpace k C M' o' base') :
    labelProj k C M o base l (weightedAddEdge k h ho hd hd' hbase hbase' r y) =
      r (l (M.edge d)) • addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
        (labelProj k C M' o' base' (fun e => l (h.edgeMap e)) y) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite E
  have key (T : ∀ l' : E → SimpleClass C, labelSpace k C M o base l') :
      labelProj k C M o base l (∑ l', r (l' (M.edge d)) • labelIncl k C M o base l' (T l')) =
        r (l (M.edge d)) • T l := by
    rw [map_sum, Finset.sum_eq_single l (fun l' _ hl => by
      rw [map_smul, labelProj_labelIncl_of_ne hl, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), map_smul, labelProj_labelIncl_self]
  exact (congrArg _ (weightedAddEdge_apply k h ho hd hd' hbase hbase' r y)).trans (key _)

end StringNet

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
  {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {ι : D₂ → D'} {d : D'}
  (h : N'.IsEdgeErasure N₂ ι d) (ho : ∀ x, o₂.1 x = o'.1 (ι x))
  (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
  (hbase : ∀ f, ι (b₂.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
    b'.1 (N'.face (ι (b₂.1 f))) = ι (b₂.1 f))
  {q : (W.cutTarget h).manifold.EdgeOrientation} {s : (W.cutTarget h).manifold.FirstSides}
  (H : W.manifold.CutChoices (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
    (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target) o b q s)
  (hC : (W.cutTarget h).Restricts q s o₁ b₁ o' b')

/-- The component of the term of a labelling in the summand of other labels on the second surface
is zero. -/
theorem labelProj_labelOperator_of_ne {l : W.manifold.toCellGluing.MEdge → SimpleClass C}
    {l₂ : E₂ → SimpleClass C} (h₂ : (fun e => l (W.target.edge e).1) ≠ l₂)
    (y : surfaceStateSpace k C N₁ o₁ b₁) :
    labelProj k C N₂ o₂ b₂.1 l₂ (labelOperator hW k l y) = 0 :=
  labelProj_labelIncl_of_ne h₂ _

include H in
/-- **The operator of a cobordism with an edge drawn on the second surface.** -/
theorem operatorOf_cutTarget : operatorOf hC k r Dg =
    weightedAddEdge k h ho hd hd' hbase b₂.2 r.1 ∘ₗ operatorOf hW k r Dg := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite W.manifold.toCellGluing.MEdge
  let ε := W.manifold.cutMEdge (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
    (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target)
  have : Fintype (W.cutTarget h).manifold.toCellGluing.MEdge := Fintype.ofEquiv _ ε
  refine stateSpace_hom_ext' fun l₁ => LinearMap.ext fun x => stateSpace_ext fun m => ?_
  let y : surfaceStateSpace k C N₁ o₁ b₁ := labelIncl k C N₁ o₁ b₁.1 l₁ x
  let p : surfaceStateSpace k C N' o' b' →ₗ[k] labelledStateSpace k N' o' b' fun e => (m e).out :=
    labelProj k C N' o' b'.1 m
  let m' : E₂ → SimpleClass C := fun e => m (h.edgeMap e)
  let A : surfaceStateSpace k C N₂ o₂ b₂ →ₗ[k] labelledStateSpace k N' o' b' fun e => (m e).out :=
    addEdgeTensor k h ho hd hd' hbase b₂.2 (fun e => (m e).out) ∘ₗ labelProj k C N₂ o₂ b₂.1 m'
  let Φ : (W.manifold.toCellGluing.MEdge → SimpleClass C) →
      (W.cutTarget h).manifold.toCellGluing.MEdge → SimpleClass C :=
    fun l e => (ε.symm e).elim (m (N'.edge d)) l
  have hΦ₀ l : Φ l (ε none) = m (N'.edge d) := by
    simp only [Φ, Equiv.symm_apply_apply, Option.elim]
  have hΦ l e : Φ l (ε (some e)) = l e := by
    simp only [Φ, Equiv.symm_apply_apply, Option.elim]
  have hinj : Function.Injective Φ := fun l l' hl => funext fun e => by
    rw [← hΦ l, hl, hΦ]
  have hsrc l : (fun e => Φ l ((W.cutTarget h).source.edge e).1) = fun e => l (W.source.edge e).1 :=
    funext fun e => (congrArg (Φ l) (W.cutTarget_source_edge h e)).trans (hΦ l _)
  have htgt l : (fun e => Φ l ((W.cutTarget h).target.edge e).1) = m ↔
      (fun e => l (W.target.edge e).1) = m' := by
    have key e : Φ l ((W.cutTarget h).target.edge (h.edgeMap e)).1 = l (W.target.edge e).1 :=
      (congrArg (Φ l) (W.cutTarget_target_edge h e)).trans (hΦ l _)
    refine ⟨fun hl => funext fun e => (key e).symm.trans (congrFun hl _),
      fun hl => funext fun e => ?_⟩
    by_cases he : e = N'.edge d
    · rw [he]
      exact (congrArg (Φ l) (W.cutTarget_target_edge_new h)).trans (hΦ₀ l)
    · obtain ⟨e, rfl⟩ := h.range_edgeMap.symm.subset he
      exact (key e).trans (congrFun hl e)
  have hterm l : p (labelOperator hC k (Φ l) y) = A (labelOperator hW k l y) := by
    by_cases hl₂ : (fun e => l (W.target.edge e).1) = m'
    · by_cases hl₁ : (fun e => l (W.source.edge e).1) = l₁
      · refine (congrArg p (labelOperator_labelIncl hC k ((hsrc l).trans hl₁) ((htgt l).2 hl₂)
          x)).trans ((labelProj_labelIncl_self _ _).trans (Eq.trans ?_ (congrArg A
            (labelOperator_labelIncl hW k hl₁ hl₂ x)).symm))
        refine Eq.trans ?_ (congrArg (addEdgeTensor k h ho hd hd' hbase b₂.2 fun e => (m e).out)
          (labelProj_labelIncl_self _ _)).symm
        exact LinearMap.congr_fun (labelHom_cutTarget hW k h ho hd hd' hbase H hC
          (X := fun e => (l e).out) (fun e => congrArg SimpleClass.out (hΦ l e)) _ _ _ _) x
      · exact (congrArg p (labelOperator_labelIncl_of_ne hC k (fun h' => hl₁ ((hsrc l).symm.trans
          h')) x)).trans ((map_zero p).trans ((congrArg A
            (labelOperator_labelIncl_of_ne hW k hl₁ x)).trans (map_zero A)).symm)
    · exact (labelProj_labelOperator_of_ne hC k (mt (htgt l).1 hl₂) y).trans
        (Eq.symm ((congrArg (addEdgeTensor k h ho hd hd' hbase b₂.2 fun e => (m e).out)
          (labelProj_labelOperator_of_ne hW k hl₂ y)).trans (map_zero _)))
  have h₀ l (hl : l ∉ Set.range Φ) : p (labelOperator hC k l y) = 0 :=
    labelProj_labelOperator_of_ne hC k (fun h' => hl ⟨fun e => l (ε (some e)), by
      funext e
      obtain ⟨e | e, rfl⟩ := ε.surjective e
      · exact (hΦ₀ _).trans ((congrFun h' (N'.edge d)).symm.trans
          (congrArg l (W.cutTarget_target_edge_new h)))
      · exact hΦ _ _⟩) y
  have hw l : ∏ᶠ e, (W.cutTarget h).manifold.edgeWeight k r.1 (Φ l) e =
      r.1 (m (N'.edge d)) * ∏ᶠ e, W.manifold.edgeWeight k r.1 l e :=
    (W.manifold.finprod_edgeWeight_cutFace _ _ _ _ k r.1 (Φ l)).trans (congrArg₂ _
      (congrArg r.1 (hΦ₀ l)) (congrArg (fun l => ∏ᶠ e, W.manifold.edgeWeight k r.1 l e)
        (funext (hΦ l))))
  have hV : (W.cutTarget h).manifold.twiceVertexNumber = W.manifold.twiceVertexNumber :=
    W.manifold.twiceVertexNumber_cutFace _ _ _ _
  refine (congrArg p (operatorOf_apply hC k r Dg y)).trans (Eq.trans ?_
    ((labelProj_weightedAddEdge k h ho hd hd' hbase b₂.2 r.1 m _).trans
      (congrArg (fun z => r.1 (m (N'.edge d)) • A z) (operatorOf_apply hW k r Dg y))).symm)
  refine (map_smul p _ _).trans (Eq.trans ?_ ((congrArg _ (map_smul A _ _)).trans
    (smul_comm _ _ _)).symm)
  refine congrArg₂ (fun n z => Dg.1⁻¹ ^ n • z) hV ?_
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (map_sum p _ _).trans (Eq.trans ?_ (map_sum (r.1 (m (N'.edge d)) • A) _ _).symm)
  refine (Fintype.sum_of_injective Φ hinj _ _ (fun l hl => ?_) fun l => ?_).symm
  · exact (map_smul p _ _).trans ((congrArg _ (h₀ l hl)).trans (smul_zero _))
  · refine (map_smul (r.1 (m (N'.edge d)) • A) _ _).trans (Eq.trans ?_
      ((map_smul p _ _).trans (congrArg₂ _ (hw l) (hterm l))).symm)
    exact (smul_comm _ _ _).trans (mul_smul _ _ _).symm

end TuraevViro.CombinatorialCobordism
