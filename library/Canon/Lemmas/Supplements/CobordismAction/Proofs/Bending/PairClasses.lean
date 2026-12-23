import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Reading
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.Region

/-!
# Unit data from two cells

Two cells with a long side in common give a configuration of a pair. Its old data lie in a
subdiagram when the first box of the long cell, the bottom of the other cell and the second box of
the other cell do. A map out of the subdiagram gives unit data if the first two go to the unit of an
adjunction, with the arrow it belongs to, and the third to something invertible.

## Main definitions

* `Supplements.pointValue z y`: the value of a map of diagrams at a point.

## Main results

* `Supplements.readAlong_mem_unitClasses`: the old data are unit data.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare pairFace_mem pairFace_mem_old
  pairFace_mem_corner)
open HigherCat (NUpleSimplicialSpace HoArrow)
open CobordismLow.Local (pairIndex pairOld pairCell pairRegion pairOld_le pairCell_le)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- The value of a map of diagrams at a point. -/
def pointValue {J : Type} [SmallCategory J] {P M : J ⥤ SSet.{0}} (z : (mapSpace P M) _⦋0⦌) {d : J}
    (y : (P.obj d) _⦋0⦌) : (M.obj d) _⦋0⦌ :=
  (z.app d).app (op ⦋0⦌) (y, mapSpace.idSimplex (op ⦋0⦌))

variable {Y : TangleGeneral.Local.Diagram 2}

/-- A box which is idle in the first direction is invertible. -/
theorem isIso_ofEdge_σ (hY : IsPlane Y)
    (y : (((NUpleSimplicialSpace.cells 1 Y) _⦋0⦌) _⦋1⦌) _⦋0⦌) :
    (HoArrow.ofEdge ((((NUpleSimplicialSpace.cells 1 Y).σ (0 : Fin 1)).app (op ⦋1⦌)).app
      (op ⦋0⦌) y)).IsIso := by
  let H := NUpleSimplicialSpace.cells 1 Y
  let θ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0
  have hw : HigherCat.IsWeakEquivalence ((H _⦋0⦌).map θ.op) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp
      (hY.rlp_map_column θ (Function.injective_of_subsingleton (α := Fin 1) _)))
  have hy : SSet.π₀.mk y =
      SSet.π₀.mk (((H _⦋0⦌).σ (0 : Fin 1)).app (op ⦋0⦌) (((H _⦋0⦌).map θ.op).app (op ⦋0⦌) y)) := by
    refine hw.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    refine congrArg SSet.π₀.mk ?_
    have e : (H _⦋0⦌).map θ.op ≫ (H _⦋0⦌).σ (0 : Fin 1) ≫ (H _⦋0⦌).map θ.op =
        (H _⦋0⦌).map θ.op := by
      have h : (H _⦋0⦌).σ (0 : Fin 1) ≫ (H _⦋0⦌).map θ.op = 𝟙 _ :=
        (H _⦋0⦌).δ_comp_σ_self (i := (0 : Fin 1))
      rw [h, Category.comp_id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) y).symm
  refine CobordismLow.DimensionTwo.Generation.isIso_ofEdge_of_π₀_mk_eq_σ
    (fun k => (hY.isSegalSpace_row (op ⦋1⦌)).kanComplex_obj (op ⦋k⦌))
    (x := ((H.σ (0 : Fin 1)).app (op ⦋0⦌)).app (op ⦋0⦌) (((H _⦋0⦌).map θ.op).app (op ⦋0⦌) y)) ?_
  have e := congrArg (SSet.mapπ₀ ((H.σ (0 : Fin 1)).app (op ⦋1⦌))) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine e.trans (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((H.σ (0 : Fin 1)).naturality
    (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋0⦌)) _

variable {J : Type} [SmallCategory J] {φ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ J}
  {M P T : J ⥤ SSet.{0}} {η : φ ⋙ M ⟶ Y} {i : P ⟶ T}
  {w : ((φ ⋙ T).obj (op (cellIndex 1 2))) _⦋0⦌} {r : ((φ ⋙ T).obj (op (cellIndex 2 1))) _⦋0⦌}
  {p : (shape pairOld).toDiagram ⟶ φ ⋙ P}

/-- The map out of a corepresented diagram given by a point, on points. -/
theorem elementHom_app_zero {Z : TangleGeneral.Local.Diagram 2} {K : Fin 2 → SimplexCategory}
    (y : (Z.obj (op K)) _⦋0⦌) {d : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op K ⟶ d) :
    ((elementHom y).app d).app (op ⦋0⦌) f = (Z.map f).app (op ⦋0⦌) y := by
  change (Z.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
  exact (Z.obj d).map_id_apply _ _

/-- The configuration at a lower face is a face of the long cell. -/
theorem pairConfiguration_pairMap_lower {Z : TangleGeneral.Local.Diagram 2}
    {w : (Z.obj (op (cellIndex 1 2))) _⦋0⦌} {r : (Z.obj (op (cellIndex 2 1))) _⦋0⦌}
    (h : IsStacked w r) {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hf : labelledFace (pairMap α β) ∈ pairRegion) (h₀ : ∀ x, α.toOrderHom x ≠ 2)
    {α' : ⦋a⦌ ⟶ ⦋1⦌} (e : α ≫ splitLast = α') :
    ((pairConfiguration h).app (op (cellIndex a b))).app (op ⦋0⦌) ⟨pairMap α β, hf⟩ =
      (Z.map (planeMap (K := cellIndex a b) α' β).op).app (op ⦋0⦌) w := by
  rw [pairConfiguration_lower h _ _ (Or.inl fun hm => ?_), elementHom_app_zero]
  · refine congrArg (fun f => (Z.map f).app (op ⦋0⦌) w) (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact e
    | 1 => exact Category.comp_id β
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hm
    exact h₀ x hx

/-- The configuration at an upper face is a face of the upper row. -/
theorem pairConfiguration_pairMap_upper {Z : TangleGeneral.Local.Diagram 2}
    {w : (Z.obj (op (cellIndex 1 2))) _⦋0⦌} {r : (Z.obj (op (cellIndex 2 1))) _⦋0⦌}
    (h : IsStacked w r) {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hf : labelledFace (pairMap α β) ∈ pairRegion) (h₀ : ∀ x, β.toOrderHom x ≠ 0)
    {α' : ⦋a⦌ ⟶ ⦋2⦌} {β' : ⦋b⦌ ⟶ ⦋1⦌} (e : α ≫ joinFirst = α')
    (e' : β ≫ SimplexCategory.σ (0 : Fin 2) = β') :
    ((pairConfiguration h).app (op (cellIndex a b))).app (op ⦋0⦌) ⟨pairMap α β, hf⟩ =
      (Z.map (planeMap (K := cellIndex a b) α' β').op).app (op ⦋0⦌) r := by
  rw [pairConfiguration_upper h _ _ (fun hm => ?_), elementHom_app_zero]
  · refine congrArg (fun f => (Z.map f).app (op ⦋0⦌) r) (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => exact e
    | 1 => exact e'
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hm
    exact h₀ x hx

/-- Old data in a subdiagram are determined by the configuration. -/
theorem old_eq [Mono i] (h : IsStacked w r)
    (hp : shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration h =
      p ≫ Functor.whiskerLeft φ i) {d : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ d)
    (hf : labelledFace f ∈ pairOld) {y : ((φ ⋙ P).obj d) _⦋0⦌}
    (hy : ((pairConfiguration h).app d).app (op ⦋0⦌) ⟨f, pairOld_le.trans pairCell_le hf⟩ =
      (i.app _).app _ y) : (p.app d).app (op ⦋0⦌) ⟨f, hf⟩ = y := by
  refine (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    ((NatTrans.mono_iff_mono_app i).1 ‹_› (φ.obj d)) (op ⦋0⦌)) (Eq.trans ?_ hy)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hp d) (op ⦋0⦌))
    ⟨f, hf⟩).symm

/-- **The old data of two cells are unit data** for a map out of the subdiagram which makes the
lower half of the long cell, with the bottom of the upper row, the unit of an adjunction and the
second box of the upper row invertible. -/
theorem readAlong_mem_unitClasses [Mono i] (hY : IsPlane Y) (h : IsStacked w r)
    (hp : shapeMap (pairOld_le.trans pairCell_le) ≫ pairConfiguration h =
      p ≫ Functor.whiskerLeft φ i)
    {c : ((φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌} {b : ((φ ⋙ P).obj (op (cellIndex 2 0))) _⦋0⦌}
    {s : ((φ ⋙ P).obj (op (cellIndex 1 1))) _⦋0⦌}
    (hc : (i.app _).app _ c = ((φ ⋙ T).map (planeMap (K := cellIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.δ (2 : Fin 3))).op).app (op ⦋0⦌) w)
    (hb : (i.app _).app _ b = ((φ ⋙ T).map (planeMap (K := cellIndex 2 0) (𝟙 ⦋2⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) r)
    (hs : (i.app _).app _ s = ((φ ⋙ T).map (planeMap (K := cellIndex 1 1)
      (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) r)
    (z : (mapSpace P M) _⦋0⦌)
    (hu : IsUnitSquare hY.isSegalSpace_row hY.isSegalSpace_column
      ((η.app (op (cellIndex 1 1))).app (op ⦋0⦌) (pointValue z c))
      ((η.app (op (cellIndex 2 0))).app (op ⦋0⦌) (pointValue z b)))
    (hi : (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 Y) _⦋1⦌)
      ((η.app (op (cellIndex 1 1))).app (op ⦋0⦌) (pointValue z s))).IsIso) :
    SSet.π₀.mk ((readAlong η p).app _ z) ∈ unitClasses hY := by
  have key {d : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ d)
      (hf : labelledFace f ∈ pairOld) {y : ((φ ⋙ P).obj d) _⦋0⦌}
      (hy : ((pairConfiguration h).app d).app (op ⦋0⦌) ⟨f, pairOld_le.trans pairCell_le hf⟩ =
        (i.app _).app _ y) :
      faceValue ((readAlong η p).app _ z) f hf = (η.app d).app (op ⦋0⦌) (pointValue z y) :=
    congrArg (fun y => (η.app d).app (op ⦋0⦌) (pointValue z y)) (old_eq h hp f hf hy)
  refine ⟨_, rfl, .of_corner ?_ ?_ ?_⟩
  · let α : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ 0
    have hα : labelledFace (pairMap α (SimplexCategory.δ (2 : Fin 3))) ∈ pairOld :=
      pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)
    have hβ : labelledFace (pairMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
        (SimplexCategory.δ (2 : Fin 3))) ∈ pairOld :=
      pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)
    have hc : ((pairConfiguration h).app (op (cellIndex 1 1))).app (op ⦋0⦌)
        ⟨pairMap α (SimplexCategory.δ (2 : Fin 3)), pairOld_le.trans pairCell_le hα⟩ =
          (i.app _).app _ ((p.app _).app _ ⟨pairMap α (SimplexCategory.δ (2 : Fin 3)), hα⟩) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hp
        (op (cellIndex 1 1))) (op ⦋0⦌)) ⟨_, hα⟩
    have e₁ := key (pairMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3)))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
      ((pairConfiguration_pairMap_lower h _ (by decide) (by decide)).trans
        ((pairConfiguration_pairMap_lower h _ (by decide) (α' := α ≫ splitLast) rfl).symm.trans hc))
    have e₂ := key _ hα hc
    have e₃ := map_fst_pairValue ((readAlong η p).app _ z) (β := SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.σ (0 : Fin 1)) (h := hβ) (h' := hα)
    exact (congrArg (fun e => (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 Y) _⦋1⦌)
      e).IsIso) (e₁.trans (e₂.symm.trans e₃.symm))).mpr (isIso_ofEdge_σ hY _)
  · exact (congrArg (fun e => (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 Y) _⦋1⦌)
      e).IsIso) (key _ _ ((pairConfiguration_pairMap_upper h _ (by decide) (by decide)
        (by decide)).trans hs.symm))).mpr hi
  · have e₁ := key (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
      ((pairConfiguration_pairMap_lower h _ (by decide) (by decide)).trans hc.symm)
    have e₂ := key (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))
      ((pairConfiguration_pairMap_upper h _ (by decide) (by decide)
        (by decide)).trans hb.symm)
    exact (congrArg₂ (IsUnitSquare hY.isSegalSpace_row hY.isSegalSpace_column) e₁ e₂).mpr hu

end Supplements
