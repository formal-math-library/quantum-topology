import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarSettle
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.HomotopyRetract

/-!
# The levels of planar grids are homotopy discrete

The settling of the directions outside the planar pair and then the five stages on the planar
pair are homotopies, natural in the parameter, from the identity of a level of planar grids to an
endomorphism with constant values: the grid at the end only depends on the bands and on the
pattern of crossings of the centres.

## Main results

* `Canon.Bordism.isHomotopyDiscrete_planarGrids`: every level is homotopy discrete.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.Bordism

variable {j r : ℕ}

/-- A family of cuts for each stage, natural in the parameter. -/
structure CutDeformation (a b : ℕ) where
  /-- The cut at a stage. -/
  toFun : ∀ ⦃l : ℕ⦄, PlanarCut a b l → C(TopologicalSimplex l, unitInterval) → PlanarCut a b l
  reindex_toFun : ∀ {c d : SimplexCategory} (C : PlanarCut a b d.len)
    (u : C(TopologicalSimplex d.len, unitInterval)) (f : c ⟶ d),
    (toFun C u).reindex f = toFun (C.reindex f) (u.comp (TopologicalSimplex.map f))

variable (v : (MultiSimplex (r + 2 + j))ᵒᵖ)

/-- The numbers of intervals in the planar pair, less one. -/
abbrev planarLens (i : Fin (r + 2 + j)) : ℕ := (v.unop i).len

/-- The map of a level which deforms each planar pair to a fixed stage. -/
noncomputable def cutStageMap
    (Φ : CutDeformation (planarLens v (planarFst j r)) (planarLens v (planarSnd j r)))
    (t : unitInterval) : (planarGrids j r).obj v ⟶ (planarGrids j r).obj v where
  app _ := ↾fun P ↦ P.withCut fun h ↦ Φ.toFun (P.cut h) (.const _ t)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun P ↦
    (PlanarGrid.withCut_reindex P f.unop fun h _ ↦ Φ.reindex_toFun (P.cut h) _ f.unop).symm

/-- The stages of a deformation of cuts form a homotopy. -/
theorem isHomotopic_cutStageMap
    (Φ : CutDeformation (planarLens v (planarFst j r)) (planarLens v (planarSnd j r))) :
    IsHomotopic (cutStageMap v Φ 0) (cutStageMap v Φ 1) := by
  let H : (planarGrids j r).obj v ⊗ Δ[1] ⟶ (planarGrids j r).obj v :=
    { app := fun _ ↦ ↾fun x ↦
        PlanarGrid.withCut x.1 fun h ↦ Φ.toFun (PlanarGrid.cut x.1 h) (edgeParam x.2)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Eq.trans ?_ (PlanarGrid.withCut_reindex x.1 f.unop
          (G := fun h ↦ Φ.toFun (PlanarGrid.cut _ h)
            ((edgeParam x.2).comp (TopologicalSimplex.map f.unop)))
          fun h _ ↦ Φ.reindex_toFun (PlanarGrid.cut x.1 h) (edgeParam x.2) f.unop).symm
        refine congrArg (PlanarGrid.withCut _) (funext fun h ↦ ?_)
        rw [← edgeParam_map]
        rfl }
  refine IsHomotopic.of_homotopy H ?_ ?_ <;>
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
      congrArg (PlanarGrid.withCut P) (funext fun h ↦ congrArg (Φ.toFun _) ?_) <;>
    ext s
  · exact edgeParam_ι₀ P s
  · exact edgeParam_ι₁ P s

/-- Where one deformation ends the next one begins. -/
theorem cutStageMap_congr
    {Φ Ψ : CutDeformation (planarLens v (planarFst j r)) (planarLens v (planarSnd j r))}
    {t t' : unitInterval}
    (h : ∀ {l : ℕ} (C : PlanarCut _ _ l),
      Φ.toFun C (.const _ t) = Ψ.toFun C (.const _ t')) :
    cutStageMap v Φ t = cutStageMap v Ψ t' :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    congrArg (PlanarGrid.withCut P) (funext fun _ ↦ h _)

/-- The map of a level which settles the grids to a fixed stage. -/
noncomputable def settleMap (t : unitInterval) :
    (planarGrids j r).obj v ⟶ (planarGrids j r).obj v where
  app _ := ↾fun P ↦ P.settle (.const _ t)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun P ↦
    (P.settle_reindex (.const _ t) f.unop).symm

/-- Settling is a homotopy from the identity. -/
theorem isHomotopic_settleMap : IsHomotopic (settleMap v 1) (𝟙 _) := by
  let H : (planarGrids j r).obj v ⊗ Δ[1] ⟶ (planarGrids j r).obj v :=
    { app := fun _ ↦ ↾fun x ↦ PlanarGrid.settle x.1 (edgeParam x.2)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Eq.trans ?_ (PlanarGrid.settle_reindex x.1 (edgeParam x.2) f.unop).symm
        show PlanarGrid.settle _ (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map]
        rfl }
  refine (IsHomotopic.of_homotopy H ?_ ?_).symm
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
      PlanarGrid.settle_of_eq_zero P _ fun s ↦ Subtype.ext (edgeParam_ι₀ P s)
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦ congrArg
      (PlanarGrid.settle P) ?_
    ext s
    exact edgeParam_ι₁ P s

variable (a b : ℕ)

/-- The five stages as deformations. -/
noncomputable def cutStages : Fin 5 → CutDeformation a b :=
  ![⟨fun _ ↦ PlanarCut.standardized, PlanarCut.standardized_reindex⟩,
    ⟨fun _ ↦ PlanarCut.shrunk, PlanarCut.shrunk_reindex⟩,
    ⟨fun _ ↦ PlanarCut.widened, PlanarCut.widened_reindex⟩,
    ⟨fun _ ↦ PlanarCut.blended, PlanarCut.blended_reindex⟩,
    ⟨fun _ ↦ PlanarCut.slid, PlanarCut.slid_reindex⟩]

/-- Every level of the planar grids is homotopy discrete. -/
theorem isHomotopyDiscrete_planarGrids (j r : ℕ) (v : (MultiSimplex (r + 2 + j))ᵒᵖ) :
    IsHomotopyDiscrete ((planarGrids j r).obj v) := by
  let Φ := cutStages (planarLens v (planarFst j r)) (planarLens v (planarSnd j r))
  have h₀ : cutStageMap v (Φ 0) 0 = 𝟙 _ :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
      (congrArg (PlanarGrid.withCut P) (funext fun _ ↦
        PlanarCut.standardized_of_eq_zero _ _ fun _ ↦ rfl)).trans P.withCut_cut
  have h₁ : cutStageMap v (Φ 0) 1 = cutStageMap v (Φ 1) 0 :=
    cutStageMap_congr v fun C ↦ (C.shrunk_of_eq_zero _ fun _ ↦ rfl).symm
  have h₂ : cutStageMap v (Φ 1) 1 = cutStageMap v (Φ 2) 0 :=
    cutStageMap_congr v fun C ↦ (C.widened_of_eq_zero _ fun _ ↦ rfl).symm
  have h₃ : cutStageMap v (Φ 2) 1 = cutStageMap v (Φ 3) 0 :=
    cutStageMap_congr v fun C ↦ (C.blended_of_eq_zero _ fun _ ↦ rfl).symm
  have h₄ : cutStageMap v (Φ 3) 1 = cutStageMap v (Φ 4) 0 :=
    cutStageMap_congr v fun C ↦ (C.slid_of_eq_zero _ fun _ ↦ rfl).symm
  have hC : IsHomotopic (cutStageMap v (Φ 4) 1) (𝟙 _) :=
    (((((IsHomotopic.of_eq h₀.symm).trans (isHomotopic_cutStageMap v (Φ 0))).trans
      ((IsHomotopic.of_eq h₁).trans (isHomotopic_cutStageMap v (Φ 1)))).trans
      ((IsHomotopic.of_eq h₂).trans (isHomotopic_cutStageMap v (Φ 2)))).trans
      ((IsHomotopic.of_eq h₃).trans (isHomotopic_cutStageMap v (Φ 3)))).trans
      ((IsHomotopic.of_eq h₄).trans (isHomotopic_cutStageMap v (Φ 4))) |>.symm
  refine isHomotopyDiscrete_of_isHomotopic_id
    (E := settleMap v 1 ≫ cutStageMap v (Φ 4) 1) ?_ fun {L} P ↦ ?_
  · exact (hC.precomp _).trans
      ((IsHomotopic.of_eq (Category.comp_id _)).trans (isHomotopic_settleMap v))
  · let f : L.unop ⟶ L.unop := SimplexCategory.const L.unop L.unop 0
    let Q := P.settle (.const _ 1)
    let F := fun h ↦ PlanarCut.slid (Q.cut h) (.const _ 1)
    show (Q.withCut F).reindex (fun _ ↦ OrderHom.id) f = Q.withCut F
    refine PlanarGrid.ext (funext fun i ↦ ?_) (fun h h' ↦ ?_) fun h h' ↦ ?_
    · show (Q.grid.cutGrid F i).reindex OrderHom.id f = Q.grid.cutGrid F i
      by_cases hi : MeetsBothBands Q.grid ∧ (i = planarFst j r ∨ i = planarSnd j r)
      · rcases hi.2 with rfl | rfl
        · rw [IntervalGrid.cutGrid_fst F hi.1]
          exact congrArg PlanarCut.fst (PlanarCut.slid_one_reindex (Q.cut hi.1) f)
        · rw [IntervalGrid.cutGrid_snd F hi.1]
          exact congrArg PlanarCut.snd (PlanarCut.slid_one_reindex (Q.cut hi.1) f)
      · rw [IntervalGrid.cutGrid_of_ne F hi]
        exact IntervalGrid.settle_one_reindex f fun h ↦
          hi ⟨(IntervalGrid.meetsBands_settle _ P.banded le_rfl).2 h.1, h.2⟩
    · exact congrArg (fun C ↦ C.profile.width) (PlanarCut.slid_one_reindex (Q.cut _) f)
    · exact congrArg (fun C ↦ C.profile.fn) (PlanarCut.slid_one_reindex (Q.cut _) f)

end Canon.Bordism
