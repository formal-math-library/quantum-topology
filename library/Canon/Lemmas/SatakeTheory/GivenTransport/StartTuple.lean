import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators
import Canon.Lemmas.SatakeTheory.GivenTransport.GivenArrows

/-!
# The tuple of a section at the start of an operator

A section on the parts at the start of an operator has at the part of an output the tuple of the
pullbacks of its values at the inputs.

## Main results

* `SatakeTheory.exists_startEdge`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory InfinityCat.Operators
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ : ComposableArrows O 1}

section Path

variable {x y : SubOperation π σ} {f : x ⟶ y} (t : PartTransport ω β f)

/-- The path of a transport starts at the points over the first part. -/
theorem ι₀_partsPoints :
    ι₀ ≫ partsPoints (partEdge f) t.path t.path_toOperation = toPoints ω σ x := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, toPoints, pullback.lift_fst, ι₀_snd_assoc,
      SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
  · rw [Category.assoc, pullback.lift_snd, t.ι₀_path, toPoints_snd]

/-- It ends at the transported points over the second part. -/
theorem ι₁_partsPoints :
    ι₁ ≫ partsPoints (partEdge f) t.path t.path_toOperation = t.target ≫ toPoints ω σ y := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, toPoints, pullback.lift_fst,
      ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact (SSet.comp_const _ _).symm
  · rw [Category.assoc, pullback.lift_snd, t.ι₁_path, Category.assoc, toPoints_snd]

/-- Its points lie over parts of level at most that of the second part. -/
theorem level_partsPoints_le {d : SimplexCategoryᵒᵖ} (z : (partSpace ω x ⊗ Δ[1]).obj d)
    (i : Fin (d.unop.len + 1)) :
    (partAt ω σ ((partsPoints (partEdge f) t.path t.path_toOperation).app d z) i).level ≤
      y.level := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := nerveMap (SubOperation.toOperation σ)) (g := ω)
      (snd _ _ ≫ partEdge f) t.path _ : partsPoints (partEdge f) t.path t.path_toOperation ≫ _ = _)
        d) z
  refine (congrArg (fun c : ComposableArrows (SubOperation π σ) d.unop.len =>
    (c.obj i).level) h).le.trans ?_
  change ((ComposableArrows.mk₁ f).obj (stdSimplex.asOrderHom z.2 i)).level ≤ y.level
  generalize stdSimplex.asOrderHom z.2 i = j
  fin_cases j
  exacts [f.level_le, le_rfl]

end Path

/-- **The edge of sections of a map of parts at the start.** -/
theorem exists_startEdge [Quasicategory B] (hq : IsCoCartesianFamily p)
    {G : (startPoints ω σ : SSet.{w}) ⟶ E}
    (hGp : G ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ)
    (hGM : ∀ e, IsCoCartesianEdge p (G.app (op ⦋1⦌) e)) {x y : SubOperation π σ} {f : x ⟶ y}
    (hx : x.level = 0) (hy : y.level = 0) (t : PartTransport ω β f)
    {u : (sectionsOn p (partSpace.base ω β x)) _⦋0⦌}
    {v : (sectionsOn p (partSpace.base ω β y)) _⦋0⦌}
    (hu₁ : pointedSetAt p _ u = positionsVertex x) (hv₁ : pointedSetAt p _ v = positionsVertex y)
    (hu : familyAt u = inStart ω x hx ≫ G) (hv : familyAt v = inStart ω y hy ≫ G) :
    ∃ e : Edge u ((t.restrict p).app _ v),
      (PartSections.index ω β p x).IsHomLift ((SubOperation.toFinPtd σ).map f)
        (HomotopyCategory.homMk e.toTruncated :
          (HomotopyCategory.mk u : PartSections ω β p x) ⟶
            (t.pullFunctor p).obj (HomotopyCategory.mk v)) ∧
      IsUniversalArrow (PartSections.index ω β p x)
        (HomotopyCategory.homMk e.toTruncated :
          (HomotopyCategory.mk u : PartSections ω β p x) ⟶
            (t.pullFunctor p).obj (HomotopyCategory.mk v)) := by
  have := quasicategory_tensor_NFin B
  let M := partsPoints (partEdge f) t.path t.path_toOperation
  have hM : Subcomplex.range M ≤ startPoints ω σ := by
    rintro d _ ⟨z, rfl⟩
    exact Or.inr fun i => (level_partsPoints_le t z i).trans hy.le
  let N : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ (startPoints ω σ : SSet.{w}) :=
    Subcomplex.lift M hM
  have hN : N ≫ (startPoints ω σ).ι = M := Subcomplex.lift_ι _ _
  have hN₀ : ι₀ ≫ N = inStart ω x hx := by
    rw [← cancel_mono (startPoints ω σ).ι, Category.assoc, hN]
    exact (ι₀_partsPoints t).trans (Subcomplex.lift_ι _ _).symm
  have hN₁ : ι₁ ≫ N = t.target ≫ inStart ω y hy := by
    rw [← cancel_mono (startPoints ω σ).ι, Category.assoc, hN, Category.assoc]
    exact (ι₁_partsPoints t).trans (congrArg (t.target ≫ ·) (Subcomplex.lift_ι _ _).symm)
  obtain ⟨e, he, heΦ⟩ := exists_edgeBetween (p := p) (y := u) (z := (t.restrict p).app _ v) (N ≫ G)
    (partsPositions (partEdge f))
    (by
      rw [Category.assoc, hGp, reassoc_of% hN]
      exact partsPoints_base _ _ t.path_toOperation _ t.path_base)
    (by rw [reassoc_of% hN₀, hu])
    (by rw [reassoc_of% hN₁, familyAt_sectionsPullback, hv])
    ((congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _)
      ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq)).trans hu₁.symm)
    ((congrArg ((nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _)
      ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq)).trans
        (hv₁.symm.trans (pointedSetAt_sectionsPullback _ _ _).symm))
  refine ⟨e, isHomLift_homMk _ e _ (he.trans (yonedaEquiv_partsPositions f)), ?_⟩
  refine isUniversalArrow_edgeClass (sectionsCategory hq (partSpace.base ω β x)) (e := e) ?_
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_
  exact (congrArg (fun Ψ : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ E => IsCoCartesianEdge p
    (Ψ.app _ ((partSpace ω x).σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])))) heΦ).mpr (hGM _)

end SatakeTheory

end
