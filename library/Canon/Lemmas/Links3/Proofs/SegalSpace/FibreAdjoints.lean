import Canon.Bridge.Proofs.HigherCat.Cells.IteratedFst
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep

/-!
# Adjoints of one morphism in a space of morphisms

A morphism of a homotopy fibre has a right, or a left, adjoint when its image has one: the other
side of the adjunction, the unit and the counit move into the fibre. For an injectively fibrant
complete n-fold Segal space the strict spaces of morphisms are such homotopy fibres.

## Main results

* `Published3.Links.FibreAdjoints.isSide_pairFibre`: adjunctions move into homotopy fibres.
* `Published3.Links.FibreAdjoints.isSide_hom`: adjunctions move into strict spaces of morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismGeneral CobordismGeneral.Values
open CobordismLow.DimensionTwo.DualPart CobordismLurie.RecursiveAdjoints
open CobordismLurie.HomotopyBicategory
  (exists_isAdjointPair_left_iff exists_isAdjointPair_right_iff)
open Canon.MultiSimplicialSpace (Hom homι)
open scoped Bicategory

namespace Published3.Links.FibreAdjoints

/-- The 1-morphism `f` is up to a path the edge from the vertex `i` to the vertex `j` of a
4-simplex presenting an adjunction: the left adjoint for `1`, `2`, the right one for `2`, `3`. -/
def IsSide (Y : SimplicialObject (SimplicialObject SSet.{u})) (i j : Fin 5) (f : levelPoint Y 1) :
    Prop :=
  ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω i j) = SSet.π₀.mk f

section Maps

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {i j : Fin 5} {f : levelPoint Y 1}

/-- Maps carry adjunctions to adjunctions. -/
theorem IsSide.map (φ : Y ⟶ Y') (h : IsSide Y i j f) : IsSide Y' i j (mapPoint φ f) := by
  obtain ⟨ω, hω, e⟩ := h
  exact ⟨_, UnitCounitCell.map φ hω, by rw [π₀_mk_edgeOf_map, e, SSet.mapπ₀_mk]⟩

/-- Levelwise weak equivalences reflect adjunctions. -/
theorem IsSide.of_map (φ : Y ⟶ Y') (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b)) (h : IsSide Y' i j (mapPoint φ f)) :
    IsSide Y i j f := by
  obtain ⟨ω', hω', e⟩ := h
  obtain ⟨c, hc⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ
    (isAdjunctionCell_of_π₀_eq hY' hc.symm hω'), (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_⟩
  rw [← π₀_mk_edgeOf_map, SSet.mapπ₀_mk]
  refine Eq.trans ?_ e
  refine ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
    ((Y'.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).app (op ⦋0⦌))) hc)).trans ?_
  exact SSet.mapπ₀_mk _ _

variable [SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌)]

/-- A morphism that is up to a path the left side of an adjunction has a right adjoint. -/
theorem IsSide.exists_right (h : IsSide Y 1 2 f) : ∃ r, AdmitsAdjoints.IsAdjointPair Y f r :=
  let ⟨ω, hω, e⟩ := h
  ⟨edgeOf Y ω 2 3, ω, hω, exists_isIso_of_π₀_eq e.symm, HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩

/-- A morphism that is up to a path the right side of an adjunction has a left adjoint. -/
theorem IsSide.exists_left (h : IsSide Y 2 3 f) : ∃ l, AdmitsAdjoints.IsAdjointPair Y l f :=
  let ⟨ω, hω, e⟩ := h
  ⟨edgeOf Y ω 1 2, ω, hω, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
    exists_isIso_of_π₀_eq e.symm⟩

end Maps

section Fibre

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} {s : Y ⟶ X} (y : levelPoint X 0)
  (hX : ∀ a, IsCompleteSegalSpace (X.obj a))
  (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hX hX' hY hY'

/-- A morphism of a homotopy fibre whose image has a right adjoint has one in the fibre. -/
theorem isSide_pairFibre_left (g : levelPoint (pairFibre s y) 1)
    (hg : ∃ r, AdmitsAdjoints.IsAdjointPair Y
      (mapPoint (pairFst s) (mapPoint (pairIncl s y) g)) r) : IsSide (pairFibre s y) 1 2 g := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  have hq : mapPoint (pinnedι Y) (MarkedArr.edge c₀) =
      mapPoint (pairFst s) (mapPoint (pairIncl s y) g) := by
    change mapPoint (pinnedι Y) (mapPoint (pinnedMap (pairFst s)) jc) = _
    rw [mapPoint_pinnedι_pinnedMap, mapPoint_pinnedι_pinnedMap, hc]
  rw [← hq] at hg
  obtain ⟨g', ⟨adj⟩⟩ :=
    (exists_isAdjointPair_right_iff (hrows := hYs) (hcols := hY') (hY _) (hY _) c₀).1 hg
  obtain ⟨ω, α, β, _, _, η, ε, hd, e₁₂, -⟩ := exists_isTriangleData_of_adjunction adj
  have m₁ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (0 : Fin 2)
  have m₂ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (1 : Fin 2)
  rw [(marksOf_edgeOf ω (by decide)).1] at m₁
  rw [(marksOf_edgeOf ω (by decide)).2] at m₂
  obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
    hB.markedQ.isPinned hW.isPinned hd (marksOf jc 0) (marksOf jc 1)
    ((marksOf_mapPoint jc 0).symm.trans m₁.symm) ((marksOf_mapPoint jc 1).symm.trans m₂.symm)
  obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_rightAdjoint hD c
    (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 1) (congrFun hΩ 2)
      ((image 1 2).trans e₁₂))
  refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
    (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_⟩
  rw [← IsPinned.mapPoint_edgeOf, ← hc]
  exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e

/-- A morphism of a homotopy fibre whose image has a left adjoint has one in the fibre. -/
theorem isSide_pairFibre_right (g : levelPoint (pairFibre s y) 1)
    (hg : ∃ l, AdmitsAdjoints.IsAdjointPair Y l
      (mapPoint (pairFst s) (mapPoint (pairIncl s y) g))) : IsSide (pairFibre s y) 2 3 g := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  have hq : mapPoint (pinnedι Y) (MarkedArr.edge c₀) =
      mapPoint (pairFst s) (mapPoint (pairIncl s y) g) := by
    change mapPoint (pinnedι Y) (mapPoint (pinnedMap (pairFst s)) jc) = _
    rw [mapPoint_pinnedι_pinnedMap, mapPoint_pinnedι_pinnedMap, hc]
  rw [← hq] at hg
  obtain ⟨g', ⟨adj⟩⟩ :=
    (exists_isAdjointPair_left_iff (hrows := hYs) (hcols := hY') (hY _) (hY _) c₀).1 hg
  obtain ⟨ω, α, β, _, _, η, ε, hd, -, e₂₃⟩ := exists_isTriangleData_of_adjunction adj
  have m₁ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (0 : Fin 2)
  have m₂ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (1 : Fin 2)
  rw [(marksOf_edgeOf ω (by decide)).1] at m₁
  rw [(marksOf_edgeOf ω (by decide)).2] at m₂
  obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
    hB.markedQ.isPinned hW.isPinned hd (marksOf jc 1) (marksOf jc 0)
    ((marksOf_mapPoint jc 1).symm.trans
      (m₂.symm.trans (marksOf_adjunction hYs hY' hW.isPinned α β 3)))
    ((marksOf_mapPoint jc 0).symm.trans m₁.symm)
  obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_leftAdjoint hD c
    (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 2) (congrFun hΩ 3)
      ((image 2 3).trans e₂₃))
  refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
    (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_⟩
  rw [← IsPinned.mapPoint_edgeOf, ← hc]
  exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e

/-- **Adjunctions move into homotopy fibres**: a morphism of a homotopy fibre is a side of an
adjunction there when its image is. -/
theorem isSide_pairFibre {i j : Fin 5} (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    (g : levelPoint (pairFibre s y) 1)
    (hg : IsSide Y i j (mapPoint (pairFst s) (mapPoint (pairIncl s y) g))) :
    IsSide (pairFibre s y) i j g := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := (hY (op ⦋1⦌)).1.kanComplex_obj (op ⦋0⦌)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isSide_pairFibre_left y hX hX' hY hY' g hg.exists_right
  · exact isSide_pairFibre_right y hX hX' hY hY' g hg.exists_left

end Fibre

/-- Forgetting the second factor and the paths commutes with maps of homotopy fibre products. -/
theorem map_comp_fst {A B C A' B' C' : SimplicialObject (SimplicialObject SSet.{u})}
    {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C')
    (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') :
    hoPullbackRows.map α β γ h₁ h₂ ≫ hoPullbackRows.fst f' g' = hoPullbackRows.fst f g ≫ α :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => hoPullback.map_fst
    (f := (f.app a).app b) (g := (g.app a).app b) (f' := (f'.app a).app b) (g' := (g'.app a).app b)
    ((α.app a).app b) ((β.app a).app b) ((γ.app a).app b)
    (congrArg (fun t => (t.app a).app b) h₁) (congrArg (fun t => (t.app a).app b) h₂)))

/-- Passing to an equal map does not change the first factor. -/
theorem hoPullbackRowsCongr_hom_comp_fst {B X Y : SimplicialObject (SimplicialObject SSet.{u})}
    (s : Y ⟶ X) {g g' : B ⟶ X} (e : g = g') :
    (hoPullbackRowsCongr s e).hom ≫ hoPullbackRows.fst s g' = hoPullbackRows.fst s g :=
  (map_comp_fst (f := s) (g := g) (f' := s) (g' := g') (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (e.trans (Category.id_comp _).symm))).trans (Category.comp_id _)

section Hom

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)} (x y : X.Obj)

/-- The degenerate images of a pair of objects among the cells. -/
theorem cellsMap_eq_cellPair (k : ℕ) :
    cellsMap k (lift (X.objPoint x) (X.objPoint y)) = pointRows (cellPair k X x y) ≫ 𝟙 _ :=
  terminalRows_hom_ext ((mapPoint_pointRows (cellPair k X x y)).trans rfl).symm

/-- The cells of the strict space of morphisms in the homotopy fibre of the ends. -/
noncomputable def toFibre (k : ℕ) :
    NUpleSimplicialSpace.cells k (Hom (X := X) x y) ⟶
      pairFibre (cellEnds k X) (cellPair k X x y) :=
  cellsMap k (homTo X x y) ≫ (cellsHoPullback _ _ k).hom ≫
    (hoPullbackRowsCongr (cellEnds k X) (cellsMap_eq_cellPair x y k)).hom

/-- Forgetting the paths gives the cell itself. -/
theorem toFibre_comp_fst (k : ℕ) :
    toFibre x y k ≫ pairIncl (cellEnds k X) (cellPair k X x y) ≫ pairFst (cellEnds k X) =
      cellsMap k (homι (X := X) x y ≫ (sliceIso X).hom.app (op ⦋1⦌)) := by
  have h₁ : pairIncl (cellEnds k X) (cellPair k X x y) ≫ pairFst (cellEnds k X) =
      hoPullbackRows.fst _ _ := (map_comp_fst _ _ _ _ _).trans (Category.comp_id _)
  rw [h₁, ← homTo_comp_fst]
  refine (Category.assoc _ _ _).trans ((congrArg (cellsMap k (homTo X x y) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (hoPullbackRowsCongr_hom_comp_fst _ (cellsMap_eq_cellPair x y k))))).trans ?_)
  rfl

/-- For an injectively fibrant space the comparison is a weak homotopy equivalence at every
level. -/
theorem isWeakEquivalence_toFibre (hX : Canon.IsInjectivelyFibrant X) (k : ℕ)
    (a b : SimplexCategoryᵒᵖ) : IsWeakEquivalence (((toFibre x y k).app a).app b) :=
  (isWeakEquivalence_homTo hX x y _).comp (isWeakEquivalence_of_isIso ((((cellsHoPullback _ _ k) ≪≫
    (hoPullbackRowsCongr (cellEnds k X) (cellsMap_eq_cellPair x y k))).hom.app a).app b))

variable {x y}

/-- **Adjunctions move into strict spaces of morphisms**: in an injectively fibrant complete n-fold
Segal space a cell of a space of morphisms is a side of an adjunction there when it is one among the
cells of edges. -/
theorem isSide_hom {k : ℕ} (hX : Canon.IsInjectivelyFibrant X) (hc : IsCompleteNFoldSegal X)
    (hk : 0 < k) (hkN : k < N) {i j : Fin 5} (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    {p : levelPoint (NUpleSimplicialSpace.cells k (Hom (X := X) x y)) 1}
    (h : IsSide (NUpleSimplicialSpace.cells k (X.curry _⦋1⦌)) i j
      (mapPoint (cellsMap k (homι (X := X) x y ≫ (sliceIso X).hom.app (op ⦋1⦌))) p)) :
    IsSide (NUpleSimplicialSpace.cells k (Hom (X := X) x y)) i j p := by
  have hs : ∀ s : SimplexCategory, SatisfiesCSS (X.curry.obj (op s)) ⟨k, hkN⟩ :=
    fun s => (hc.2.2 (⟨k, hkN⟩ : Fin N).succ).curry_obj s
  have hA := DualPart.isCompleteSegalSpace_cells_row hkN ((hs ⦋0⦌).tensor (hs ⦋0⦌))
  have hB := DualPart.isCompleteSegalSpace_cells_row hkN (hs ⦋1⦌)
  have e : mapPoint (pairFst (cellEnds k X)) (mapPoint (pairIncl (cellEnds k X) (cellPair k X x y))
      (mapPoint (toFibre x y k) p)) =
        mapPoint (cellsMap k (homι (X := X) x y ≫ (sliceIso X).hom.app (op ⦋1⦌))) p :=
    congrArg (fun t => mapPoint t p) (toFibre_comp_fst x y k)
  refine .of_map (toFibre x y k) (fun a b => kanComplex_of_isInjectivelyFibrant
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX) _)
    (fun a b => (isSegalSpace_pairFibre_row _ (fun a => (hA a).1) (fun a => (hB a).1)
      a).kanComplex_obj b) (isWeakEquivalence_toFibre x y hX k)
    (isSide_pairFibre (cellPair k X x y) hA
      ((isNFoldSegal_tensor (hc.1.curry_obj _) (hc.1.curry_obj _)).1.isSegalSpace_cells_column
        hk hkN) hB ((hc.1.curry_obj _).1.isSegalSpace_cells_column hk hkN) hij _ ?_)
  rw [e]
  exact h

end Hom

end Published3.Links.FibreAdjoints
