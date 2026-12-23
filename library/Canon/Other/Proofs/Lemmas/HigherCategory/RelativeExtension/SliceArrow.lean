import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePush
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Edge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection

/-!
# Arrows bijective on the maps from the objects of a slice

An arrow between the objects of two vertices of a coherent nerve carries the slice over the first
into the slice over its edge, so a section sends the edge to an equivalence if composition with the
arrow keeps the colimit cocones. It does when composition is bijective on the maps from the objects
of the slices.

## Main definitions

* `Canon.coherentNerve.arrowEdge`
* `Canon.RelativeExtension.slicePush`

## Main results

* `Canon.RelativeExtension.isEquivalenceEdge_val_arrowEdge_of_slicePush`
* `Canon.RelativeExtension.isColimitCylinder_slicePush`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

namespace coherentNerve

open RelativeJoin

variable {C : Type} [EnrichedCategory SSet.{0} C] {m : SimplexCategoryᵒᵖ}
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- The map repeating the last vertex. -/
abbrev repeatLast (k : ℕ) : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋k⦌ :=
  SimplexCategory.σ (Fin.last k)

/-- Repeating the last vertex keeps the other vertices. -/
theorem repeatLast_castSucc {k : ℕ} (i : Fin (k + 1)) :
    (repeatLast k).toOrderHom i.castSucc = i :=
  Fin.predAbove_castSucc_of_le _ _ (Fin.le_last i)

/-- Repeating the last vertex sends the last vertex to the last. -/
theorem repeatLast_last (k : ℕ) : (repeatLast k).toOrderHom (Fin.last (k + 1)) = Fin.last k :=
  Fin.predAbove_right_last

/-- A simplex of the slice with its last vertex repeated. -/
noncomputable def repeated (x : (SSet.overVertex w).obj m) :
    (SSet.overVertex w).obj (op ⦋m.unop.len + 1⦌) :=
  ⟨(SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (repeatLast (m.unop.len + 1)).op x.1, by
    refine (Functor.map_comp_apply _ _ _ _).symm.trans (Eq.trans ?_ x.2)
    refine congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map θ x.1)
      (congrArg Quiver.Hom.op (hom_ext fun _ ↦ ?_))
    exact repeatLast_last (m.unop.len + 1)⟩

variable (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌))

/-- The simplex of the slice over the edge of an arrow given by one of the slice over its
source. -/
noncomputable def joinArrow (x : (SSet.overVertex w).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋m.unop.len + 1 + 1⦌) :=
  pushed φ (repeated x)

/-- The edge of an arrow. -/
noncomputable def arrowEdge : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌) :=
  pushed φ (⟨(SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w, vertex_ext rfl⟩ : (SSet.overVertex w).obj (op ⦋0⦌))

/-- The simplices over the edge of an arrow are natural in the simplex of the slice. -/
theorem map_joinMap_joinArrow {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (x : (SSet.overVertex w).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (joinMap 1 g.unop).op (joinArrow φ x) =
      joinArrow φ ((SSet.overVertex w).map g x) := by
  let g' : op ⦋m.unop.len + 1⦌ ⟶ op ⦋m'.unop.len + 1⦌ := (SSet.overVertex.extendLast g.unop).op
  have hg : joinMap 1 g.unop = SSet.overVertex.extendLast g'.unop := hom_ext fun z ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m'.unop.len) (n := 1) z
    · refine (joinFun_left g.unop i).trans ?_
      exact ((congrArg Fin.castSucc (SSet.overVertex.extendLast_castSucc g.unop i)).symm.trans
        (SSet.overVertex.extendLast_castSucc g'.unop i.castSucc).symm)
    · refine (joinFun_right g.unop i).trans ?_
      fin_cases i
      · exact ((congrArg Fin.castSucc (SSet.overVertex.extendLast_last g.unop)).symm.trans
          (SSet.overVertex.extendLast_castSucc g'.unop (Fin.last _)).symm)
      · exact (SSet.overVertex.extendLast_last g'.unop).symm
  refine (congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
    (Quiver.Hom.op θ) _) hg).trans ((pushed_map (φ := φ) g').symm.trans ?_)
  refine congrArg (pushed φ) (Subtype.ext ?_)
  refine (RelativeExtension.map_op_map_op (SSet.overVertex.extendLast g'.unop)
    (repeatLast (m.unop.len + 1)) x.1).trans (Eq.trans ?_
      (RelativeExtension.map_op_map_op (repeatLast (m'.unop.len + 1))
        (SSet.overVertex.extendLast g.unop) x.1).symm)
  refine congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map θ x.1)
    (congrArg Quiver.Hom.op (hom_ext fun z ↦ ?_))
  show (repeatLast _).toOrderHom ((SSet.overVertex.extendLast g'.unop).toOrderHom z) =
    (SSet.overVertex.extendLast g.unop).toOrderHom ((repeatLast _).toOrderHom z)
  induction z using Fin.lastCases with
  | last =>
    rw [SSet.overVertex.extendLast_last, repeatLast_last, repeatLast_last,
      SSet.overVertex.extendLast_last]
  | cast i =>
    rw [SSet.overVertex.extendLast_castSucc, repeatLast_castSucc, repeatLast_castSucc]; rfl

/-- The simplices over the edge of an arrow end in that edge. -/
theorem map_rightIncl_joinArrow (x : (SSet.overVertex w).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (rightIncl 1 m.unop).op (joinArrow φ x) =
      arrowEdge φ := by
  let g' : op ⦋m.unop.len + 1⦌ ⟶ op ⦋0⦌ :=
    (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op
  have hg : rightIncl 1 m.unop = SSet.overVertex.extendLast g'.unop := hom_ext fun z ↦ by
    fin_cases z
    · exact (SSet.overVertex.extendLast_castSucc g'.unop 0).symm
    · exact (SSet.overVertex.extendLast_last g'.unop).symm
  refine (congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
    (Quiver.Hom.op θ) _) hg).trans ((pushed_map (φ := φ) g').symm.trans ?_)
  refine congrArg (pushed φ) (Subtype.ext ?_)
  show _ = (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map _ w
  refine Eq.trans ?_ (congrArg _ x.2)
  refine (RelativeExtension.map_op_map_op (SSet.overVertex.extendLast g'.unop)
    (repeatLast (m.unop.len + 1)) x.1).trans (Eq.trans ?_
      (RelativeExtension.map_op_map_op (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)) x.1).symm)
  refine congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map θ x.1)
    (congrArg Quiver.Hom.op (hom_ext fun z ↦ ?_))
  show (repeatLast _).toOrderHom ((SSet.overVertex.extendLast g'.unop).toOrderHom z) = Fin.last _
  fin_cases z
  · exact (congrArg _ (SSet.overVertex.extendLast_castSucc g'.unop 0)).trans
      (repeatLast_castSucc _)
  · exact (congrArg _ (SSet.overVertex.extendLast_last g'.unop)).trans (repeatLast_last _)

/-- Without the target of the arrow the simplex over its edge is the given one. -/
theorem map_initialFace_joinArrow (x : (SSet.overVertex w).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.initialFace ⦋m.unop.len + 1⦌).op (joinArrow φ x) = x.1 := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ)
    (op ⦋m.unop.len + 1⦌)) (repeated x)).trans ?_
  refine (RelativeExtension.map_op_map_op (SSet.overVertex.initialFace ⦋m.unop.len + 1⦌)
    (repeatLast (m.unop.len + 1)) x.1).trans ?_
  refine Eq.trans (congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map θ x.1)
    (congrArg Quiver.Hom.op (hom_ext (g := 𝟙 _) fun z ↦ ?_))) (Functor.map_id_apply _ _ _)
  exact repeatLast_castSucc z

/-- Without the source of the arrow the simplex over its edge is composed with the arrow. -/
theorem map_extendLast_joinArrow (x : (SSet.overVertex w).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.extendLast (SSet.overVertex.initialFace m.unop)).op (joinArrow φ x) =
      ((push φ).app m x).1 := by
  refine (pushed_map (φ := φ) (m' := m) (SSet.overVertex.initialFace m.unop).op).symm.trans
    (congrArg (pushed φ) (Subtype.ext ?_))
  refine (RelativeExtension.map_op_map_op
    (SSet.overVertex.extendLast (SSet.overVertex.initialFace m.unop))
    (repeatLast (m.unop.len + 1)) x.1).trans ?_
  refine Eq.trans (congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map θ x.1)
    (congrArg Quiver.Hom.op (hom_ext (g := 𝟙 _) fun z ↦ ?_))) (Functor.map_id_apply _ _ _)
  show (repeatLast _).toOrderHom ((SSet.overVertex.extendLast _).toOrderHom z) = z
  induction z using Fin.lastCases with
  | last => rw [SSet.overVertex.extendLast_last, repeatLast_last]
  | cast i => rw [SSet.overVertex.extendLast_castSucc, repeatLast_castSucc]; rfl

/-- The edge of an arrow goes from its source to its target. -/
theorem map_vertex_arrowEdge (i : Fin 2) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (arrowEdge φ) = if i = 0 then w else v := by
  fin_cases i
  · refine vertex_ext ?_
    exact congrArg Out.obj (dif_neg (show (0 : Fin 2) ≠ 1 by decide))
  · refine vertex_ext ?_
    exact objAt_pushed_of_last (φ := φ) rfl

/-- The edge of an arrow has that arrow as map. -/
theorem edgeMap_arrowEdge : edgeMap (arrowEdge φ) ≍ φ := by
  have hc : ∀ {A B : C} (f : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)), constAt f (op ⦋0⦌) = f :=
    fun {A B} f ↦ by
      show (A ⟶[SSet.{0}] B).map _ f = f
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id]
      exact (A ⟶[SSet.{0}] B).map_id_apply _ _
  let F := SimplicialThickening.functor (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap
  let a : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let b : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  let p : (nerve (a ⟶ b)).obj (op ⦋0⦌) := ComposableArrows.mk₀
    (CoherentProjection.twoPointPath a b (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))
  refine (pushed_map_heq_comp (φ := φ) (m := op ⦋0⦌) (show (0 : Fin 2) ≠ 1 by decide) rfl p
    (f := (eId SSet.{0} (point w)).app (op ⦋0⦌) PUnit.unit) ?_).trans ?_
  · exact (heq_of_eq (map_self_eq_eId w (F.obj a) (op ⦋0⦌) ((F.map a b).app _ p))).symm
  · exact heq_of_eq ((congrArg (compAt _) (hc φ)).trans (coherentTriangle.eId_comp_apply φ))

/-- The simplex over the edge of an arrow keeps the objects of the slice. -/
theorem objAt_joinArrow_left (x : (SSet.overVertex w).obj m) (i : Fin (m.unop.len + 1)) :
    objAt (joinArrow φ x) ⟨⟨left (n := 1) i⟩⟩ = objAt x.1 ⟨⟨i.castSucc⟩⟩ := by
  refine (congrArg Out.obj (dif_neg (show left (n := 1) i ≠ Fin.last (m.unop.len + 1 + 1) from
    fun h ↦ left_ne_right i 1 (h.trans (Fin.ext rfl))))).trans ?_
  exact congrArg (fun j ↦ objAt x.1 ⟨⟨j⟩⟩) (repeatLast_castSucc i.castSucc)

end coherentNerve

namespace RelativeExtension

open RelativeJoin coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {I : Type} [SmallCategory I]
  {p₀ : SimplicialNerve (ForgetEnrichment SSet.{0} C) ⟶ nerve I} {F : I ⥤ SSet.{u}} (Q : C → Prop)

/-- The vertices whose objects lie in a class. -/
abbrev objProp (z : (SSet.uliftFunctor.{u, 0}.obj
    (SimplicialNerve (ForgetEnrichment SSet.{0} C))) _⦋0⦌) : Prop :=
  Q (point z.down)

variable {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌))

/-- The slice over the source of an arrow maps into the slice over its edge. -/
noncomputable def toEdgeSlice :
    (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨w⟩ : SSet.{u}) ⟶
      overSimplex (objProp Q) (n := 1) ⟨arrowEdge φ⟩ where
  app _ := ↾fun x ↦ ⟨⟨joinArrow φ ⟨x.1.1.down, congrArg ULift.down x.1.2⟩⟩,
    congrArg ULift.up (map_rightIncl_joinArrow φ _),
    fun i ↦ (congrArg Q (objAt_joinArrow_left φ _ i)).mpr (x.2 i)⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (congrArg ULift.up
      (map_joinMap_joinArrow φ g ⟨x.1.1.down, congrArg ULift.down x.1.2⟩).symm)

/-- At the source the slice over the edge keeps the simplex. -/
theorem toEdgeSlice_toSlice_zero {m : SimplexCategoryᵒᵖ}
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨w⟩ : SSet.{u}).obj m) :
    ((toEdgeSlice.{u} Q φ ≫ toSlice (X := SSet.uliftFunctor.{u, 0}.obj
      (SimplicialNerve (ForgetEnrichment SSet.{0} C))) (objProp Q) ⟨arrowEdge φ⟩ 0).app m x).1.1 =
      x.1.1 := by
  refine ULift.ext _ _ ?_
  refine Eq.trans ?_ (map_initialFace_joinArrow φ ⟨x.1.1.down, congrArg ULift.down x.1.2⟩)
  refine congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (Quiver.Hom.op θ)
    (joinArrow φ _)) (hom_ext fun z ↦ ?_)
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m.unop.len) (n := 0) z
  · exact rightFun_left _ i
  · obtain rfl : i = 0 := Fin.ext (by omega)
    exact rightFun_right _ 0

/-- At the target the slice over the edge composes with the arrow. -/
theorem toEdgeSlice_toSlice_one {m : SimplexCategoryᵒᵖ}
    (x : (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨w⟩ : SSet.{u}).obj m) :
    ((toEdgeSlice.{u} Q φ ≫ toSlice (X := SSet.uliftFunctor.{u, 0}.obj
      (SimplicialNerve (ForgetEnrichment SSet.{0} C))) (objProp Q) ⟨arrowEdge φ⟩ 1).app m x).1.1 =
      ⟨((push φ).app m ⟨x.1.1.down, congrArg ULift.down x.1.2⟩).1⟩ := by
  refine ULift.ext _ _ ?_
  refine Eq.trans ?_ (map_extendLast_joinArrow φ ⟨x.1.1.down, congrArg ULift.down x.1.2⟩)
  refine congrArg (fun θ ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map (Quiver.Hom.op θ)
    (joinArrow φ _)) (hom_ext fun z ↦ ?_)
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m.unop.len) (n := 0) z
  · refine (rightFun_left _ i).trans ?_
    exact (SSet.overVertex.extendLast_castSucc (SSet.overVertex.initialFace m.unop) i).symm
  · obtain rfl : i = 0 := Fin.ext (by omega)
    refine (rightFun_right _ 0).trans ?_
    exact (SSet.overVertex.extendLast_last _).symm

/-- Composition with an arrow, between the slices over its ends. -/
noncomputable def slicePush :
    (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
      (objProp Q) ⟨w⟩ : SSet.{u}) ⟶ slice (objProp Q) ⟨v⟩ where
  app m := ↾fun x ↦
    ⟨⟨⟨((push φ).app m ⟨x.1.1.down, congrArg ULift.down x.1.2⟩).1⟩,
      congrArg ULift.up ((push φ).app m ⟨x.1.1.down, congrArg ULift.down x.1.2⟩).2⟩, fun i ↦ by
      let y : (SSet.overVertex w).obj m := ⟨x.1.1.down, congrArg ULift.down x.1.2⟩
      refine (congrArg Q ?_).mpr (x.2 i)
      exact congrArg (fun s ↦ objAt s ⟨⟨i⟩⟩)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ) m) y)⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Subtype.ext
    (congrArg ULift.up (congrArg Subtype.val (NatTrans.naturality_apply (push φ) g
      ⟨x.1.1.down, congrArg ULift.down x.1.2⟩))))

open SSet in
/-- If the cocone of a section at the source of an arrow is a colimit and composition with the
arrow pulls the cocone at its target pushed along a given arrow back to one, the section sends the
edge of the arrow, pushed along that arrow, to an equivalence. -/
theorem isEquivalenceEdge_val_arrowEdge_of_slicePush
    (Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True) {c : I} [Quasicategory (F.obj c)]
    (h : (baseChain (upMap.{u} p₀) (m := op ⦋1⦌) ⟨arrowEdge φ⟩).obj (Fin.last 1) ⟶ c)
    (hw : ∀ g : vertexObj (upMap.{u} p₀) ⟨w⟩ ⟶ c, IsColimitCylinder
      (sliceCocone (upMap.{u} p₀) (P := objProp Q) Φ ⟨w⟩ g) (vertexValue (upMap.{u} p₀) Φ ⟨w⟩ g))
    (hv : ∀ g : vertexObj (upMap.{u} p₀) ⟨v⟩ ⟶ c, g ≍ h → IsColimitCylinder
      (slicePush Q φ ▷ Δ[1] ≫ sliceCocone (upMap.{u} p₀) (P := objProp Q) Φ ⟨v⟩ g)
      (vertexValue (upMap.{u} p₀) Φ ⟨v⟩ g)) :
    IsEquivalenceEdge_o (Edge.mk'
      (Φ.val c (RelativeExtension.mk (upMap.{u} p₀) (m := op ⦋1⦌) ⟨arrowEdge φ⟩ h) trivial)) := by
  let X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C))
  let e : X.obj (op ⦋1⦌) := ⟨arrowEdge φ⟩
  have key : ∀ {x y : X _⦋0⦌} (_ : x = y) {K : SSet.{u}} (ψ : K ⟶ slice (objProp Q) x)
      (ψ' : K ⟶ slice (objProp Q) y) (g : vertexObj (upMap.{u} p₀) x ⟶ c),
      (∀ g' : vertexObj (upMap.{u} p₀) y ⟶ c, g' ≍ g → IsColimitCylinder
        (ψ' ▷ Δ[1] ≫ sliceCocone (upMap.{u} p₀) (P := objProp Q) Φ y g')
        (vertexValue (upMap.{u} p₀) Φ y g')) →
      (∀ m z, (ψ.app m z).1.1 = (ψ'.app m z).1.1) →
      IsColimitCylinder (ψ ▷ Δ[1] ≫ sliceCocone (upMap.{u} p₀) (P := objProp Q) Φ x g)
        (vertexValue (upMap.{u} p₀) Φ x g) := by
    rintro x _ rfl K ψ ψ' g hψ' hψ
    obtain rfl : ψ = ψ' := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext (Subtype.ext (hψ m z))
    exact hψ' g HEq.rfl
  have heq : restrictHom (upMap.{u} p₀) (vertexMap (1 : Fin 2)).op e ≫ h ≍ h := by
    obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom (upMap.{u} p₀) (vertexMap (1 : Fin 2)).op e rfl
    rw [hq]
    exact eqToHom_comp_heq h q
  refine isEquivalenceEdge_val (objProp Q) Φ e h (toEdgeSlice.{u} Q φ) ?_ ?_
  · exact key (congrArg ULift.up (map_vertex_arrowEdge φ 0)) _ (𝟙 _) _
      (fun g _ ↦ by rw [id_whiskerRight, Category.id_comp]; exact hw g)
      (fun _ z ↦ toEdgeSlice_toSlice_zero Q φ z)
  · exact key (congrArg ULift.up (map_vertex_arrowEdge φ 1)) _ (slicePush Q φ) _
      (fun g hg ↦ hv g (hg.trans heq)) (fun _ z ↦ toEdgeSlice_toSlice_one Q φ z)

/-- Composition with an arrow is bijective on the slices when it is on the maps from the objects
of the class. -/
theorem isIso_slicePush
    (hQ : ∀ {B : C}, Q B → ∀ L, Function.Bijective
      fun f : (B ⟶[SSet.{0}] point w).obj L ↦ compAt f (constAt φ L)) :
    IsIso (slicePush.{u} Q φ) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  have hlast : ∀ z : (slice (X := SSet.uliftFunctor.{u, 0}.obj
      (SimplicialNerve (ForgetEnrichment SSet.{0} C))) (objProp Q) ⟨v⟩ : SSet.{u}).obj m,
      ∃! x, (push φ).app m x =
        (⟨z.1.1.down, congrArg ULift.down z.1.2⟩ : (SSet.overVertex v).obj m) := by
    refine fun z ↦ existsUnique_push_eq φ Q hQ _ fun a ha ↦ ?_
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ha
    exact z.2 i
  refine ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (ULift.ext _ _ ?_)), fun z ↦ ?_⟩
  · exact congrArg Subtype.val ((hlast ((slicePush Q φ).app m x)).unique
      (y₁ := ⟨x.1.1.down, congrArg ULift.down x.1.2⟩)
      (y₂ := ⟨y.1.1.down, congrArg ULift.down y.1.2⟩) (Subtype.ext rfl)
      (Subtype.ext (congrArg (fun z ↦ z.1.1.down) hxy).symm))
  · obtain ⟨x, hx, -⟩ := hlast z
    refine ⟨⟨⟨⟨x.1⟩, congrArg ULift.up x.2⟩, fun i ↦ ?_⟩,
      Subtype.ext (Subtype.ext (ULift.ext _ _ (congrArg Subtype.val hx)))⟩
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (push_comp_forget φ) m) x
    refine (congrArg (fun s ↦ Q (objAt s ⟨⟨i⟩⟩)) hf).mp ?_
    exact (congrArg (fun s : (SSet.overVertex v).obj m ↦
      Q (objAt s.1 ⟨⟨i.castSucc⟩⟩)) hx).mpr (z.2 i)

open SSet in
/-- Composition with an arrow keeps colimit cocones when it is bijective on the maps from the
objects of the class. -/
theorem isColimitCylinder_slicePush
    (hQ : ∀ {B : C}, Q B → ∀ L, Function.Bijective
      fun f : (B ⟶[SSet.{0}] point w).obj L ↦ compAt f (constAt φ L))
    {T : SSet.{u}} [Quasicategory T] {l : T _⦋0⦌} {f : (slice (X := SSet.uliftFunctor.{u, 0}.obj
      (SimplicialNerve (ForgetEnrichment SSet.{0} C))) (objProp Q) ⟨v⟩ : SSet.{u}) ⊗ Δ[1] ⟶ T}
    (hf : IsColimitCylinder f l) :
    IsColimitCylinder (slicePush.{u} Q φ ▷ Δ[1] ≫ f) l := by
  have := isIso_slicePush.{u} Q φ hQ
  obtain ⟨G, H, hH, -⟩ := id hf
  exact (IsColimitCylinder.precomp_iff_rightAnodyne (hH ▸ H.h₁) (slicePush Q φ)
    (rightAnodyne.of_isIso _)).2 hf

end RelativeExtension

end Canon
