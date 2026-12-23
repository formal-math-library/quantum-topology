import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PartChange
import Canon.Lemmas.SatakeTheory.Existence.Middle.LiftedTransports

/-!
# Transports and their images up to homotopy

Let the points over the parts of one chain of operators lie over those of another.  The image of a
transport and a transport along the image of its map of parts are joined by a homotopy of paths, so
the arrows of a section along both are the ends of one edge of sections on a cylinder.

## Main results

* `SatakeTheory.exists_changeCylinder`: the homotopy.
* `SatakeTheory.exists_changeEdge`: the edge of sections.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {O O' : Type w} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {n m : ℕ}
  {σ : ComposableArrows O n} {σ' : ComposableArrows O' m} {W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints ω σ ⟶ partPoints ω' σ') (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β) {x y : SubOperation π σ} {f : x ⟶ y}
  (h : PartTransport ω β f) (h' : PartTransport ω' β' (F.map f))

include hΦ hΦβ in
/-- **The image of a transport and a transport of the image** are joined by a homotopy of paths. -/
theorem exists_changeCylinder (hW' : leftFibrations (lift ω' β')) :
    ∃ H : (partSpace ω x ⊗ (Δ[1] : SSet.{w})) ⊗ (Δ[1] : SSet.{w}) ⟶ W',
      H ≫ ω' = snd _ _ ≫ partEdge (F.map f) ≫ nerveMap (SubOperation.toOperation σ') ∧
      H ≫ β' = fst _ _ ≫ fst _ _ ≫ partSpace.base ω β x ∧
      ι₀ ≫ H = fst _ _ ≫ partChange Φ F hΦ x ≫ pullback.snd _ _ ∧
      ι₀ ▷ Δ[1] ≫ H = partChange Φ F hΦ x ▷ Δ[1] ≫ h'.path ∧
      ι₁ ▷ Δ[1] ≫ H =
        partsPoints (partEdge f) h.path h.path_toOperation ≫ Φ ≫ pullback.snd _ _ := by
  let u := partChange Φ F hΦ x
  let P := partsPoints (partEdge f) h.path h.path_toOperation ≫ Φ ≫ pullback.snd _ _
  let γ := partEdge (F.map f) ≫ nerveMap (SubOperation.toOperation σ')
  have hu : u ≫ partSpace.base ω' β' (F.obj x) = partSpace.base ω β x :=
    partChange_base Φ F hΦ hΦβ x
  have hP₀ : ι₀ ≫ P = u ≫ pullback.snd _ _ := by
    simp only [P]
    rw [reassoc_of% end_partsPoints h ι₀ x (𝟙 _) (by
      rw [SSet.ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq])
      (h.ι₀_path.trans (Category.id_comp _).symm)]
    exact (pullback.lift_snd _ _ _).symm
  have hPω : P ≫ ω' = snd _ _ ≫ γ := by
    simp only [P, γ]
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hΦ,
      pullback.lift_fst_assoc, Category.assoc, ← partEdge_comp_nerveMap F, Category.assoc]
  have hPβ : P ≫ β' = fst _ _ ≫ partSpace.base ω β x := by
    simp only [P]
    rw [Category.assoc, Category.assoc, hΦβ, pullback.lift_snd_assoc, h.path_base]
  obtain ⟨H, hH, h₀, h₁, h₂⟩ := exists_lift_between hW'
    (lift (snd _ _ ≫ γ) (fst _ _ ≫ fst _ _ ≫ partSpace.base ω β x))
    (fst _ _ ≫ u ≫ pullback.snd _ _) (u ▷ Δ[1] ≫ h'.path) P
    (by
      rw [← hP₀]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, hPω, ι₀_snd_assoc]
        rw [← Category.assoc, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, hPβ, ι₀_fst_assoc])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, h'.path_toOperation, whiskerRight_snd_assoc]
        rfl
      · simp only [Category.assoc, lift_snd, h'.path_base, whiskerRight_fst_assoc, ι₀_fst_assoc,
          hu])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, hPω, whiskerRight_snd_assoc]
      · simp only [Category.assoc, lift_snd, hPβ, whiskerRight_fst_assoc, ι₁_fst_assoc])
    (by rw [ι₀_comp_assoc, h'.ι₀_path, ι₀_fst_assoc]) (by rw [hP₀, ι₁_fst_assoc])
  refine ⟨H, ?_, ?_, h₀, h₁, h₂⟩
  · simpa only [Category.assoc, lift_fst] using hH =≫ fst _ _
  · simpa only [Category.assoc, lift_snd] using hH =≫ snd _ _

variable (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints ω σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (hs' : IsCorrespondenceSection ω' β' p σ' s')
  (hss : Φ ≫ s' = s)

include hF hss in
/-- **The arrows of a section along a transport and along one of its image** are the ends of one
edge of sections on a cylinder. -/
theorem exists_changeEdge (hW' : leftFibrations (lift ω' β')) :
    ∃ (r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω' (F.obj y))
      (hr : r ≫ partSpace.base ω' β' (F.obj y) = fst _ _ ≫ partSpace.base ω β x)
      (e : Edge ((sectionsPullback p (fst _ _)
          (rfl : fst _ _ ≫ partSpace.base ω β x = _)).app _ (SSet.yonedaEquiv (partValue x hs)))
        ((sectionsPullback p r hr).app _ (SSet.yonedaEquiv (partValue (F.obj y) hs')))),
      ι₀ ≫ r = partChange Φ F hΦ x ≫ h'.target ∧ ι₁ ≫ r = h.target ≫ partChange Φ F hΦ y ∧
        (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _)).app _ e.edge =
          (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).app _
            (h'.valueEdge hs').edge ∧
        (sectionsPullback p ι₁ (ι₁_fst_assoc (X := partSpace ω x) _)).app _ e.edge =
          (h.valueEdge hs).edge := by
  obtain ⟨H, hω, hβ, h₀, h₁, h₂⟩ := exists_changeCylinder Φ F hΦ hΦβ h h' hW'
  have hend : (ι₁ ≫ H) ≫ ω' =
      SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ').obj (F.obj y))) := by
    rw [Category.assoc, hω, ι₁_snd_assoc, ← Category.assoc (SSet.const _) (partEdge (F.map f)),
      SSet.const_comp _ (partEdge (F.map f)), yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq]
    exact const_nerveMap_toOperation (F.obj y)
  let r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω' (F.obj y) :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ H)
      ((SSet.comp_const _ _).trans hend.symm)
  have hrH : r ≫ pullback.snd _ _ = ι₁ ≫ H := pullback.lift_snd _ _ _
  have hr : r ≫ partSpace.base ω' β' (F.obj y) = fst _ _ ≫ partSpace.base ω β x := by
    refine (pullback.lift_snd_assoc _ _ _ β').trans ?_
    rw [Category.assoc, hβ, ι₁_fst_assoc]
  have hP₀ : ι₀ ≫ partsPoints (partEdge (F.map f)) H hω = fst _ _ ≫ toPoints ω σ x ≫ Φ := by
    rw [← partChange_toPoints Φ F hΦ x]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_snd_assoc, SSet.const_comp,
        yonedaEquiv_symm_app_zero, (nerve.edgeMk _).src_eq, Category.assoc, Category.assoc,
        toPoints, pullback.lift_fst]
      exact ((congrArg (fst _ _ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).symm
    · rw [Category.assoc, pullback.lift_snd, h₀, Category.assoc, Category.assoc, toPoints_snd]
  have hP₁ : ι₁ ≫ partsPoints (partEdge (F.map f)) H hω = r ≫ toPoints ω' σ' (F.obj y) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_snd_assoc, SSet.const_comp,
        yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq, Category.assoc, toPoints,
        pullback.lift_fst]
      exact (SSet.comp_const _ _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, toPoints_snd, hrH]
  have hv : positionsVertex (F.obj x) = positionsVertex x :=
    (positionsVertex_eq _).trans ((congrArg nerveEquiv.symm
      (CategoryTheory.Functor.congr_obj hF x)).trans (positionsVertex_eq _).symm)
  obtain ⟨e, he, heH⟩ := exists_edgeBetween (p := p) (a := fst _ Δ[1] ≫ partSpace.base ω β x)
    (y := (sectionsPullback p (fst _ _) rfl).app _ (SSet.yonedaEquiv (partValue x hs)))
    (z := (sectionsPullback p r hr).app _ (SSet.yonedaEquiv (partValue (F.obj y) hs')))
    (partsPoints (partEdge (F.map f)) H hω ≫ s') (partsPositions (partEdge (F.map f)))
    (by rw [Category.assoc, hs'.1, partsPoints_base _ _ _ _ hβ])
    (by
      rw [reassoc_of% hP₀, familyAt_sectionsPullback, familyAt_partValue, hss])
    (by rw [reassoc_of% hP₁, familyAt_sectionsPullback, familyAt_partValue])
    (by
      rw [pointedSetAt_sectionsPullback, pointedSetAt_partValue, ← hv]
      exact congrArg ((nerveMap (SubOperation.toFinPtd σ')).app _)
        ((yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk (F.map f)).src_eq))
    (by
      rw [pointedSetAt_sectionsPullback, pointedSetAt_partValue]
      exact congrArg ((nerveMap (SubOperation.toFinPtd σ')).app _)
        ((yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (F.map f)).tgt_eq))
  refine ⟨r, hr, e, ?_, ?_, ?_, ?_⟩
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, hrH, Category.assoc, ← h'.ι₁_path]
    have e₁ : ι₀ ≫ ι₁ ≫ H = ι₁ ≫ ι₀ ▷ Δ[1] ≫ H := (ι₁_comp_assoc _ _).symm
    rw [e₁, h₁, ι₁_comp_assoc]
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    have e₁ : ι₁ ≫ ι₁ ≫ H = ι₁ ≫ ι₁ ▷ Δ[1] ≫ H := (ι₁_comp_assoc _ _).symm
    rw [Category.assoc, hrH, Category.assoc, e₁, h₂, reassoc_of% end_partsPoints h ι₁ y h.target
      (by rw [SSet.ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one,
        (nerve.edgeMk f).tgt_eq]) h.ι₁_path]
    exact congrArg (h.target ≫ ·) (pullback.lift_snd _ _ _).symm
  · refine edgeFamily_ext ?_ ?_
    · rw [proj_sectionsPullback, proj_sectionsPullback, he, proj_valueEdge]
    · rw [edgeFamily_sectionsPullback, edgeFamily_sectionsPullback, heH, edgeFamily_valueEdge,
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ s') (pullback.hom_ext ?_ ?_)
      · simp only [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc]
      · simp only [Category.assoc, pullback.lift_snd, h₁]
  · refine edgeFamily_ext ?_ ?_
    · rw [proj_sectionsPullback, he, proj_valueEdge, ← partEdge_comp_nerveMap F]
      exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (partEdge f ≫ ·) (congrArg nerveMap hF)))
    · rw [edgeFamily_sectionsPullback, heH, edgeFamily_valueEdge, ← hss, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (· ≫ s') (pullback.hom_ext ?_ ?_)
      · rw [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc, Category.assoc, hΦ,
          pullback.lift_fst_assoc, Category.assoc, partEdge_comp_nerveMap F]
      · rw [Category.assoc, pullback.lift_snd, h₂, Category.assoc]

end SatakeTheory
