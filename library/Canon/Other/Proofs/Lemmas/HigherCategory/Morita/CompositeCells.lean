import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.BarIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.DiagonalFinality
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PrismHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ValueCylinder

/-!
# The cellular maps under a map, cell by cell

For an algebra, the cylinder of the cellular maps actively under `ξ` in the value at the source of
`ξ` is in each cell invertibly homotopic to the bar construction at that cell, restricted along
the final projection. So it is sent to a tensor stable colimit in the value at the unit cell when
the bar constructions at all cells are tensor stable.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} (d : (Over k)ᵒᵖ) (c : Cell d.unop.left)

/-- The inclusion of a cell is inert. -/
theorem isInert_cellMap {l : MultiSimplex n} (c : Cell l) : IsInert (cellMap c) := fun i j ↦ by
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  exact Fin.val_succ (c i)

/-- The restriction to a cell, as an arrow of maps into `k`. -/
def toCell : d ⟶ op (Over.mk (cellMap c ≫ d.unop.hom)) :=
  (Over.homMk (cellMap c) : Over.mk (cellMap c ≫ d.unop.hom) ⟶ d.unop).op

/-- The cylinder of the bar index of a cell, restricted to the cellular maps actively under
`d`. -/
noncomputable def cellCylinder :
    Fin 2 × (activeUnder d).FullSubcategory ⥤ Over (op (Over.mk (cellMap c ≫ d.unop.hom))) :=
  (𝟭 (Fin 2)).prod (cellProjection d c ⋙ barUnder (cellMap c ≫ d.unop.hom)) ⋙
    valueCylinder (op (Over.mk (cellMap c ≫ d.unop.hom)))

/-- The intervals over the cell, from the cellular maps to their restrictions. -/
noncomputable def cellTransform :
    valueCylinder d ⋙ Over.map (toCell d c) ⟶ cellCylinder d c where
  app x :=
    match x with
    | (0, X) => Over.homMk
        (Over.homMk (spanIncl (cellMap c ≫ X.obj.hom.unop.left)) rfl :
          (cellProjectionObj d c X).obj.obj ⟶ X.obj.left.unop.obj).op
        (Quiver.Hom.unop_inj (Over.OverMorphism.ext
          ((congrArg (· ≫ spanIncl _) (eq_endsMap (isActive_toSpan
              (cellMap c ≫ X.obj.hom.unop.left))).symm).trans (toSpan_comp _))))
    | (1, _) => Over.mkIdTerminal.from _
  naturality := fun ⟨i, X⟩ ⟨j, Y⟩ ⟨h, f⟩ ↦ by
    match i, j with
    | 0, 0 =>
      refine Over.OverMorphism.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext ?_))
      show spanIncl (cellMap c ≫ Y.obj.hom.unop.left) ≫ (f.hom.left.unop.hom.left ≫ 𝟙 _) =
        ((exists_cellProjectionMap d c f).choose ≫ 𝟙 _) ≫
          spanIncl (cellMap c ≫ X.obj.hom.unop.left)
      rw [Category.comp_id, Category.comp_id]
      exact (exists_cellProjectionMap d c f).choose_spec.1.symm
    | 0, 1 => exact Over.mkIdTerminal.hom_ext _ _
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact Over.mkIdTerminal.hom_ext _ _

/-- The transformation consists of inert maps. -/
theorem isInert_cellTransform (x : Fin 2 × (activeUnder d).FullSubcategory) :
    IsInert ((cellTransform d c).app x).left.unop.left := by
  obtain ⟨i, X⟩ := x
  match i with
  | 0 => exact isInert_spanIncl _
  | 1 =>
    have h : ((cellTransform d c).app (1, X)).left = toCell d c :=
      (Category.comp_id _).symm.trans ((Over.w ((cellTransform d c).app (1, X))).trans
        (Category.id_comp _))
    rw [h]
    exact isInert_cellMap c

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
  {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}

/-- The restricted cylinder of a cell is the restricted bar construction. -/
theorem NerveSection.cellCylinderMap_eq (s : NerveSection (nerveMap (Over.forget k).op) C.diagram)
    (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) :
    nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (cellCylinder d c)) ≫
        s.valuePush (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom))) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (cellProjection d c)) ▷ Δ[1] ≫
        barMap s (MultiSimplex.cellMap c ≫ d.unop.hom) := by
  have h := s.valueCylinderMap_endsMap (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom)))
  have e : C.diagram.map (endsMap (one n)).op = 𝟙 _ := by
    rw [endsMap_one, op_id, C.diagram.map_id]
  have h' : s.valueCylinderMap (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom))) =
      s.cylinderMap (activeCylinder (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom)))) :=
    ((Category.comp_id _).symm.trans (congrArg (s.valueCylinderMap _ ≫ ·) e.symm)).trans h
  rw [← cylinderMap_barCylinder, barCylinder_eq, ← NerveSection.whiskerRight_cylinderMap, ← h']
  rfl

/-- For an algebra an inert arrow to `d` is sent to an equivalence in the value at the source
of `d`. -/
theorem NerveSection.PreservesCocartesian.isEquivalenceEdge_valuePush
    (halg : s.PreservesCocartesian (MultiSimplex.inert n)) {d : (Over k)ᵒᵖ} {x y : Over d}
    (f : x ⟶ y)
    (hf : IsInert f.left.unop.left) :
    SSet.IsEquivalenceEdge_o ((nerveEdge f).map (s.valuePush d)) := by
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ (SSet.isEquivalenceEdge_mk'_app
    (halg (ComposableArrows.mk₁ f ⋙ Over.forget d) (isStronglyCocartesian_forget_op _ _) hf)
    (C.diagram.map ((overTransform d).app y)))
  rfl

/-- The value at a composed arrow is the transported value at the arrow. -/
theorem NerveSection.valuePush_mk₀_map (s : NerveSection (nerveMap (Over.forget k).op) C.diagram)
    {d d' : (Over k)ᵒᵖ} (e : d ⟶ d') (x : Over d) :
    (s.valuePush d').app (op ⦋0⦌) ⟨ComposableArrows.mk₀ ((Over.map e).obj x)⟩ =
      (C.diagram.map e.unop.left.op).app (op ⦋0⦌)
        ((s.valuePush d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ x⟩) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (s.valuePush_map d e).symm (op ⦋0⦌))
      (⟨ComposableArrows.mk₀ x⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve (Over d))) _⦋0⦌))
  exact congrArg ((s.valuePush d').app _) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- The value at a map from the unit cell is its value among active maps. -/
theorem NerveSection.valuePush_mk₀_self (s : NerveSection (nerveMap (Over.forget k).op) C.diagram)
    (φ : one n ⟶ k) :
    (s.valuePush (op (Over.mk φ))).app (op ⦋0⦌)
        ⟨ComposableArrows.mk₀ (Over.mk (𝟙 (op (Over.mk φ))))⟩ =
      s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩ :=
  congrArg (fun a ↦ (C.diagram.map a).app (op ⦋0⦌)
    (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk φ)))))
      (congrArg Quiver.Hom.op endsMap_one.symm)

/-- In a cell the cylinder in the value is the cylinder of the composed arrows. -/
theorem NerveSection.valueCylinderMap_cellMap
    (s : NerveSection (nerveMap (Over.forget k).op) C.diagram) (d : (Over k)ᵒᵖ)
    (c : Cell d.unop.left) :
    s.valueCylinderMap d ≫ C.diagram.map (MultiSimplex.cellMap c).op =
      nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (valueCylinder d ⋙ Over.map (toCell d c))) ≫
          s.valuePush (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom))) := by
  show (nerveCylinder _ ≫ _ ≫ s.valuePush d) ≫ _ = _
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun t ↦ nerveCylinder _ ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (valueCylinder d)) ≫ t)
    (s.valuePush_map d (toCell d c))

/-- At the end `1` the composed arrows are constant. -/
theorem MultiSimplex.sectR_one_valueCylinder_map {d d' : (Over k)ᵒᵖ} (e : d ⟶ d') :
    Prod.sectR (1 : Fin 2) _ ⋙ valueCylinder d ⋙ Over.map e =
      (Functor.const _).obj ((Over.map e).obj (Over.mk (𝟙 d))) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  exact (congrArg (Over.map e).map
    (Subsingleton.elim (α := Over.mk (𝟙 d) ⟶ Over.mk (𝟙 d)) _ (𝟙 _))).trans
      (CategoryTheory.Functor.map_id _ _)

/-- At the end `1` the cylinder of a cell is constant. -/
theorem MultiSimplex.sectR_one_cellCylinder (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) :
    Prod.sectR (1 : Fin 2) _ ⋙ cellCylinder d c =
      (Functor.const _).obj
        (Over.mk (𝟙 (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom))))) :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq (Over.mkIdTerminal.hom_ext _ _)

/-- In each cell the cylinder in the value is invertibly homotopic to the restricted bar
construction, by a homotopy which moves the cone point along one equivalence. -/
theorem NerveSection.exists_homotopy_cell (halg : s.PreservesCocartesian (MultiSimplex.inert n))
    (d : (Over k)ᵒᵖ) (c : Cell d.unop.left) :
    ∃ (L : SSet.Homotopy (s.valueCylinderMap d ≫ C.diagram.map (MultiSimplex.cellMap c).op)
        (SSet.uliftFunctor.{u, 0}.map (nerveMap (cellProjection d c)) ▷ Δ[1] ≫
          barMap s (MultiSimplex.cellMap c ≫ d.unop.hom)))
      (e : SSet.Edge
        ((C.diagram.map (MultiSimplex.cellMap c).op).app _
          ((s.valuePush d).app _ ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩))
        (s.activePush.app _ ⟨ComposableArrows.mk₀
          (op (⟨Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom)⟩ : ActiveOver k))⟩)),
      L.IsInvertible ∧ SSet.IsEquivalenceEdge_o e ∧
        SSet.ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨L, hL, hend⟩ := exists_homotopy_nerveCylinder (cellTransform d c)
    (s.valuePush (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom))))
    (fun x ↦ halg.isEquivalenceEdge_valuePush _ (isInert_cellTransform d c x))
    (Over.mkIdTerminal.from _) (sectR_one_valueCylinder_map (toCell d c))
    (sectR_one_cellCylinder d c)
    fun X ↦ heq_of_eq (Over.mkIdTerminal.hom_ext _ _)
  let t₀ := Over.mkIdTerminal.from ((Over.map (toCell d c)).obj (Over.mk (𝟙 d)))
  have h : t₀.left = toCell d c :=
    (Category.comp_id _).symm.trans ((Over.w t₀).trans (Category.id_comp _))
  have ht : IsInert t₀.left.unop.left := by rw [h]; exact isInert_cellMap c
  refine ⟨SSet.Homotopy.ofCylinder L.h (L.h₀.trans (s.valueCylinderMap_cellMap d c).symm)
      (L.h₁.trans (s.cellCylinderMap_eq d c)),
    SSet.Edge.ofEq ((nerveEdge t₀).map
      (s.valuePush (op (Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom)))))
      (s.valuePush_mk₀_map (toCell d c) (Over.mk (𝟙 d)))
      (s.valuePush_mk₀_self (MultiSimplex.cellMap c ≫ d.unop.hom)), ?_, ?_, hend⟩
  · intro p
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hL p)
    rfl
  · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (halg.isEquivalenceEdge_valuePush t₀ ht)
    rfl

/-- The apex of a bar construction which is a colimit is the value at the map. -/
theorem NerveSection.eq_activePush_of_isColimitCylinder {φ : one n ⟶ k}
    {z : C.underlying _⦋0⦌} (h : SSet.IsColimitCylinder (barMap s φ) z) :
    z = s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩ := by
  obtain ⟨F, H, hH, -⟩ := h
  have e : SSet.ι₁ ≫ barMap s φ = SSet.const z := hH ▸ H.h₁
  have hb : SSet.ι₁ ≫ barMap s φ = SSet.const (s.activePush.app (op ⦋0⦌)
      ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩) := by
    rw [← cylinderMap_barCylinder, s.ι₁_cylinderMap _ (op ⟨Over.mk φ⟩) fun _ ↦ rfl]
  have := congrArg (fun t ↦ t.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op (thickIndex φ))⟩)
    (e.symm.trans hb)
  simpa [SSet.const] using this

/-- For an algebra the cylinder of the cellular maps actively under `d` is tensor stable in a cell
when the bar construction there is. -/
theorem NerveSection.PreservesCocartesian.isTensorStable_valueCylinderMap_cellMap
    (halg : s.PreservesCocartesian (MultiSimplex.inert n)) (d : (Over k)ᵒᵖ) (c : Cell d.unop.left)
    (h : ∃ z, C.IsTensorStable (barMap s (MultiSimplex.cellMap c ≫ d.unop.hom)) z) :
    C.IsTensorStable (s.valueCylinderMap d ≫ C.diagram.map (MultiSimplex.cellMap c).op)
      ((C.diagram.map (MultiSimplex.cellMap c).op).app (op ⦋0⦌)
        ((s.valuePush d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩)) := by
  have := C.isQuasicategory
  let v := (s.valuePush d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩
  obtain ⟨z, hz⟩ := h
  obtain rfl := s.eq_activePush_of_isColimitCylinder hz.1
  obtain ⟨L, e, hL, he, hend⟩ := s.exists_homotopy_cell halg d c
  have hcell : ∀ {Y : SSet.{u}} [SSet.Quasicategory Y] (G : C.underlying ⟶ Y),
      SSet.IsColimitCylinder (barMap s (MultiSimplex.cellMap c ≫ d.unop.hom) ≫ G)
        (G.app _ (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀
          (op (⟨Over.mk (MultiSimplex.cellMap c ≫ d.unop.hom)⟩ : ActiveOver k))⟩)) →
      SSet.IsColimitCylinder
        ((s.valueCylinderMap d ≫ C.diagram.map (MultiSimplex.cellMap c).op) ≫ G)
        (G.app _ ((C.diagram.map (MultiSimplex.cellMap c).op).app _ v)) := fun G hG ↦ by
    have hp := hG.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap (cellProjection d c)))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
        (isWeakEquivalence_nerve_cellProjection) H H'
    rw [← Category.assoc] at hp
    refine (SSet.IsColimitCylinder.iff_of_homotopy (SSet.Homotopy.ofCylinder (L.h ≫ G)
        (L.h₀_assoc G) (L.h₁_assoc G))
      (fun x ↦ SSet.isEquivalenceEdge_of_edge_eq rfl (hL.postcomp G x)) (e.map G)
      (he.map fun I ↦ I.map G) ?_).2 hp
    show SSet.ι₁ ▷ Δ[1] ≫ L.h ≫ G = _
    rw [reassoc_of% hend, SSet.yonedaEquiv_symm_comp]
    rfl
  refine ⟨?_, fun i x y g hg ↦ hcell g (hz.2 i x y g hg)⟩
  simpa using hcell (𝟙 _) (by simpa using hz.1)

variable {d : (Over k)ᵒᵖ}

open EnMonoidalQuasicategory in
/-- For an algebra the cylinder of the cellular maps actively under `d` is tensor stable after
restriction along any map from the unit cell, when the bar constructions at the cells are. -/
theorem NerveSection.PreservesCocartesian.isTensorStable_valueCylinderMap_map
    (halg : s.PreservesCocartesian (MultiSimplex.inert n))
    (h : ∀ c : Cell d.unop.left,
      ∃ z, C.IsTensorStable (barMap s (MultiSimplex.cellMap c ≫ d.unop.hom)) z)
    (φ : one n ⟶ d.unop.left) :
    C.IsTensorStable (s.valueCylinderMap d ≫ C.diagram.map φ.op)
      ((C.diagram.map φ.op).app (op ⦋0⦌)
        ((s.valuePush d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩)) := by
  have := C.isQuasicategory
  exact IsTensorStable.unitCellMap (isWeakEquivalence_terminalFrom_nerve_activeUnder d)
    (isWeakEquivalence_nerve_diag_activeUnder d) (s.ι₁_valueCylinderMap d)
    (fun c ↦ halg.isTensorStable_valueCylinderMap_cellMap d c (h c)) φ

open EnMonoidalQuasicategory in
/-- For an algebra, the cylinder of the cellular maps actively under `ξ` is tensor stable at the
unit cell when the bar constructions at the cells of `ξ` are. -/
theorem NerveSection.PreservesCocartesian.isTensorStable_activeCylinder
    (halg : s.PreservesCocartesian (MultiSimplex.inert n)) (ξ : ActiveOver k)
    (h : ∀ c : Cell ξ.obj.left,
      ∃ z, C.IsTensorStable (barMap s (MultiSimplex.cellMap c ≫ ξ.obj.hom)) z) :
    C.IsTensorStable (s.cylinderMap (activeCylinder (op ξ.obj)))
      (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩) := by
  have hz : (C.diagram.map (MultiSimplex.endsMap ξ.obj.left).op).app (op ⦋0⦌)
        ((s.valuePush (op ξ.obj)).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 _))⟩) =
      s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩ :=
    congrArg ((C.diagram.map (MultiSimplex.endsMap ξ.obj.left).op).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (C.diagram.map_id _) (op ⦋0⦌))
        (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op ξ.obj))))
  have main := halg.isTensorStable_valueCylinderMap_map (d := op ξ.obj) h
    (MultiSimplex.endsMap ξ.obj.left)
  rw [← hz, ← s.valueCylinderMap_endsMap (op ξ.obj)]
  exact main

end Canon
