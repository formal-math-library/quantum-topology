import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CellProjection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtendedEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReflection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Left extended sections are algebras

Over a class of maps into `k` which contains the cellular maps and the cells of its members, let a
section be left extended from the cellular maps and an algebra there. In each cell its value at
a map and that at the restricted map are colimits over the cellular maps actively under the map of
diagrams which agree up to inert maps, so inert maps go to equivalences in every cell.

## Main results

* `Canon.NerveSection.IsLeftExtended.isAlgebra`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} {P : ObjectProperty (Over k)} (hP : cellularOver k ≤ P)
  (ξ : P.FullSubcategory)

/-- The cellular maps under a member of the class, as cellular maps under a map into `k`. -/
def commaToTotal : CostructuredArrow (ObjectProperty.ιOfLE hP).op (op ξ) ⥤
    CostructuredArrow (cellularOver k).ι.op (op ξ.obj) where
  obj X := CostructuredArrow.mk (Y := X.left) X.hom.unop.hom.op
  map f := CostructuredArrow.homMk f.left
    (Quiver.Hom.unop_inj (congrArg (fun q ↦ q.hom)
      (congrArg Quiver.Hom.unop (CostructuredArrow.w f))))

instance : (commaToTotal hP ξ).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (congrArg (·.left) h)

instance : (commaToTotal hP ξ).Full where
  map_surjective f := ⟨CostructuredArrow.homMk f.left (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop (CostructuredArrow.w f)))), rfl⟩

instance : (commaToTotal hP ξ).EssSurj where
  mem_essImage X := ⟨CostructuredArrow.mk (Y := X.left)
    (ObjectProperty.homMk X.hom.unop :
      ξ ⟶ (ObjectProperty.ιOfLE hP).obj X.left.unop).op, ⟨Iso.refl _⟩⟩

instance : (commaToTotal hP ξ).IsEquivalence where

/-- The cellular maps actively under a member of the class. -/
def activeToComma : (activeUnder (op ξ.obj)).FullSubcategory ⥤
    CostructuredArrow (ObjectProperty.ιOfLE hP).op (op ξ) where
  obj X := CostructuredArrow.mk (Y := X.obj.left)
    (ObjectProperty.homMk X.obj.hom.unop :
      ξ ⟶ (ObjectProperty.ιOfLE hP).obj X.obj.left.unop).op
  map f := CostructuredArrow.homMk f.hom.left (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop (CostructuredArrow.w f.hom))))

/-- They are final among the cellular maps under it. -/
theorem isWeakEquivalence_nerve_activeToComma
    (l : CostructuredArrow (ObjectProperty.ιOfLE hP).op (op ξ)) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (activeToComma hP ξ)))) :=
  isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (StructuredArrow.post l (activeToComma hP ξ) (commaToTotal hP ξ))
    (isWeakEquivalence_nerve_activeUnder ((commaToTotal hP ξ).obj l))

variable (c : Cell ξ.obj.left) (hφ : P (Over.mk (cellMap c ≫ ξ.obj.hom)))

/-- The cellular maps actively under a cell of `ξ`, from those actively under `ξ`. -/
noncomputable def cellComma : (activeUnder (op ξ.obj)).FullSubcategory ⥤
    CostructuredArrow (ObjectProperty.ιOfLE hP).op
      (op (⟨Over.mk (cellMap c ≫ ξ.obj.hom), hφ⟩ : P.FullSubcategory)) :=
  cellProjection (op ξ.obj) c ⋙ barUnder (cellMap c ≫ ξ.obj.hom) ⋙
    activeToComma hP ⟨Over.mk (cellMap c ≫ ξ.obj.hom), hφ⟩

/-- The inclusions of the intervals over a cell. -/
noncomputable def cellInclusion :
    activeToComma hP ξ ⋙ CostructuredArrow.proj _ (op ξ) ⟶
      cellComma hP ξ c hφ ⋙ CostructuredArrow.proj _ _ where
  app X :=
    (ObjectProperty.homMk (Over.homMk (spanIncl (cellMap c ≫ X.obj.hom.unop.left)) rfl :
      (cellProjectionObj (op ξ.obj) c X).obj.obj ⟶ X.obj.left.unop.obj) :
      (⟨_, (cellProjectionObj (op ξ.obj) c X).property.1⟩ : CellularOver k) ⟶ X.obj.left.unop).op
  naturality _ _ g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (exists_cellProjectionMap (op ξ.obj) c g).choose_spec.1.symm))

theorem cellInclusion_comp (f : (⟨Over.mk (cellMap c ≫ ξ.obj.hom), hφ⟩ : P.FullSubcategory) ⟶ ξ)
    (hf : f.hom.left = cellMap c) (X : (activeUnder (op ξ.obj)).FullSubcategory) :
    (ObjectProperty.ιOfLE hP).op.map ((cellInclusion hP ξ c hφ).app X) ≫
        ((cellComma hP ξ c hφ).obj X).hom =
      ((activeToComma hP ξ).obj X).hom ≫ f.op := by
  refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  show endsMap _ ≫ spanIncl (cellMap c ≫ X.obj.hom.unop.left) =
    f.hom.left ≫ X.obj.hom.unop.left
  rw [hf, ← eq_endsMap (isActive_toSpan _), toSpan_comp]

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
  {P : ObjectProperty (Over k)} (hP : cellularOver k ≤ P)
  {t : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) C.diagram}

/-- A left extended section sends the inclusion of a cell to an equivalence. -/
theorem NerveSection.IsLeftExtended.isEquivalenceEdge_cellMap
    (ht : t.IsLeftExtended (ObjectProperty.ιOfLE hP).op)
    (halg : NerveSection.PreservesCocartesian (G := ((cellularOver k).ι ⋙ Over.forget k).op)
      (t.pullback (nerveMap (ObjectProperty.ιOfLE hP).op)) (MultiSimplex.inert n))
    (ξ : P.FullSubcategory) (c : Cell ξ.obj.left) {φ : one n ⟶ k} (hφ : P (Over.mk φ))
    (f : (⟨Over.mk φ, hφ⟩ : P.FullSubcategory) ⟶ ξ) (hf : f.hom.left = MultiSimplex.cellMap c) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((C.diagram.map (𝟙 (op (one n)))).app (op ⦋1⦌)
      (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f.op)))) := by
  obtain rfl : φ = MultiSimplex.cellMap c ≫ ξ.obj.hom :=
    ((congrArg (· ≫ ξ.obj.hom) hf.symm).trans (Over.w f.hom)).symm
  have := C.isQuasicategory (op (one n))
  let φ' : P.FullSubcategory := ⟨Over.mk (MultiSimplex.cellMap c ≫ ξ.obj.hom), hφ⟩
  refine NerveSection.isEquivalenceEdge_of_isColimitCylinder f.op _ (activeToComma hP ξ)
    (ht.isColimitCylinder_slice _ _ (isWeakEquivalence_nerve_activeToComma hP ξ))
    (cellComma hP ξ c hφ) ?_ (cellInclusion hP ξ c hφ)
    (cellInclusion_comp hP ξ c hφ f hf) fun X ↦ ?_
  · exact NerveSection.isColimitCylinder_sliceCylinder_precomp
      (NerveSection.isColimitCylinder_sliceCylinder_precomp
        (ht.isColimitCylinder_slice (d := op φ') (c := op (one n))
          (𝟙 (op (one n))) _ (isWeakEquivalence_nerve_activeToComma hP φ'))
        (barUnder (MultiSimplex.cellMap c ≫ ξ.obj.hom))
        fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l)
      (cellProjection (op ξ.obj) c)
      fun l ↦ isWeakEquivalence_nerve_cellProjection (d := op ξ.obj) l
  · refine NerveSection.isEquivalenceEdge_app_congr (s := t)
      (x := ComposableArrows.mk₁ ((cellInclusion hP ξ c hφ).app X) ⋙
        (ObjectProperty.ιOfLE hP).op) ?_
      (halg (ComposableArrows.mk₁ ((cellInclusion hP ξ c hφ).app X))
        (isStronglyCocartesian_ι_forget_op k _ _) (isInert_spanIncl _))
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- A section over a class of maps into `k` closed under cells, left extended from the cellular
maps and an algebra there, is an algebra. -/
theorem NerveSection.IsLeftExtended.isAlgebra
    (hcell : ∀ ξ : Over k, P ξ → ∀ c : Cell ξ.left, P (Over.mk (MultiSimplex.cellMap c ≫ ξ.hom)))
    (ht : t.IsLeftExtended (ObjectProperty.ιOfLE hP).op)
    (halg : NerveSection.PreservesCocartesian (G := ((cellularOver k).ι ⋙ Over.forget k).op)
      (t.pullback (nerveMap (ObjectProperty.ιOfLE hP).op)) (MultiSimplex.inert n)) :
    t.PreservesCocartesian (MultiSimplex.inert n) := by
  intro e _ he
  obtain ⟨a, b, g, rfl⟩ : ∃ (a b : P.FullSubcategory) (g : b ⟶ a),
      e = ComposableArrows.mk₁ g.op :=
    ⟨e.left.unop, e.right.unop, e.hom.unop,
      ComposableArrows.ext₁ rfl rfl (by show e.hom = 𝟙 _ ≫ e.hom ≫ 𝟙 _; simp)⟩
  have hg : IsInert g.hom.left := he
  let G := (P.ι ⋙ Over.forget k).op
  have : SSet.Quasicategory (C.diagram.obj (op b.obj.left)) := C.isQuasicategory _
  refine (C.segal b.obj.left).isEquivalenceEdge_of_app _ ?_
  refine SSet.isEquivalenceEdge_pi _ fun c ↦ ?_
  let c' : Cell a.obj.left := fun i ↦ ⟨((g.hom.left i).toOrderHom (c i).castSucc : ℕ), by
    have := hg i (c i)
    have := ((g.hom.left i).toOrderHom (c i).succ).2
    omega⟩
  have hc' : MultiSimplex.cellMap c ≫ g.hom.left = MultiSimplex.cellMap c' := funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ match x with
      | 0 => Fin.ext rfl
      | 1 => Fin.ext (hg i (c i))))
  let ψ : P.FullSubcategory := ⟨Over.mk (MultiSimplex.cellMap c ≫ b.obj.hom), hcell _ b.2 c⟩
  let q : ψ ⟶ b := ObjectProperty.homMk (Over.homMk (MultiSimplex.cellMap c) rfl)
  have h₀ := ht.isEquivalenceEdge_cellMap hP halg b c ψ.2 q rfl
  have h₁ := ht.isEquivalenceEdge_cellMap hP halg a c' ψ.2 (q ≫ g) hc'
  have := C.isQuasicategory (op (one n))
  let Q := t.slicePush (d := op ψ) (c := op (one n)) (𝟙 (G.obj (op ψ)))
  let u : Over.mk (g.op ≫ q.op) ⟶ Over.mk q.op := Over.homMk g.op rfl
  let v : Over.mk q.op ⟶ Over.mk (𝟙 (op ψ)) := Over.homMk q.op (Category.comp_id _)
  obtain ⟨e₂, e₀, e₁⟩ := NerveSection.δ_app_mk₂ Q u v
  have d₂ := e₂.trans (t.slicePush_mk₁ _ u)
  have d₀ := e₀.trans (t.slicePush_mk₁ _ v)
  have d₁ := e₁.trans (t.slicePush_mk₁ _ (u ≫ v))
  have hid : (𝟙 (op (one n)) : op (one n) ⟶ op (one n)) = G.map (𝟙 (op ψ)) ≫ 𝟙 (G.obj (op ψ)) :=
    ((Category.comp_id _).trans (G.map_id (op ψ))).symm
  have key := (isEquivalenceEdge_triangle (Q.app (op ⦋2⦌) ⟨ComposableArrows.mk₂ u v⟩) (by
    rw [d₀]
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ h₀
    exact congrArg (fun w ↦ (C.diagram.map w).app (op ⦋1⦌)
      (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ q.op))) hid)).2 (by
    rw [d₁]
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ h₁
    exact congrArg (fun w ↦ (C.diagram.map w).app (op ⦋1⦌)
      (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ (q ≫ g).op))) hid)
  rw [d₂] at key
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ key
  have hpi : (Pi.lift fun c : Cell b.obj.left ↦ C.diagram.map (MultiSimplex.cellMap c).op) ≫
      Pi.π _ c = C.diagram.map (MultiSimplex.cellMap c).op := Pi.lift_π _ _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hpi (op ⦋1⦌))
    (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ g.op))).symm
  exact congrArg (fun w ↦ (C.diagram.map w).app (op ⦋1⦌)
    (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ g.op))) (Category.comp_id _)

end Canon
