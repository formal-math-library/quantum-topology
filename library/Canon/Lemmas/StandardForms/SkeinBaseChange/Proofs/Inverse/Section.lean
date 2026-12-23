/-
Recolouring along a choice of objects followed by the projection.
-/
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.NaturalMap
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.ComparedTarget

/-!
# The section of the projection given by a choice of objects

A choice of an object of the source over every object of the target gives a functor from the
target to compared objects with the morphisms of the target. A graph recoloured along it projects
back to itself: the comparisons of the recolouring project to identities, as the comparison of
duals does by its compatibility with evaluations.

## Main results

* `StandardForms.SkeinBaseChange.mapGraph_proj_of_isRecolouring`: the recoloured graph projects
  to the graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {F : C ⥤ V} [F.Monoidal] (ch : V → C) (ι : ∀ v, F.obj (ch v) ≅ v)

/-- The comparison of duals of the choice of objects projects to the identity. -/
theorem dualComparison_chooseObjects_hom (X : V) :
    (dualComparison (chooseObjects ch ι) X).hom.hom = 𝟙 (Xᘁ : V) := by
  let g : (Xᘁ : V) ⟶ (Xᘁ : V) := (dualComparison (chooseObjects ch ι) X).hom.hom
  have h : (g ▷ X) ≫ ε_ X (Xᘁ : V) = 𝟙 _ ≫ ε_ X (Xᘁ : V) ≫ 𝟙 _ :=
    congrArg InducedCategory.Hom.hom
      (Compared.dualComparison_evaluation (F := chooseObjects ch ι) X)
  rw [Category.id_comp, Category.comp_id] at h
  change g = 𝟙 _
  refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := X) ?_
  rw [id_whiskerRight, Category.id_comp]
  exact h

/-- The comparison of a compared object of the choice of objects projects to the identity. -/
def IsPlain (P : Compared (chooseObjects ch ι)) : Prop :=
  P.right.right = P.left ∧ P.iso.hom.hom ≍ 𝟙 P.left

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [F.Monoidal] in
/-- Lifted objects are plain. -/
theorem isPlain_lift (X : V) : IsPlain ch ι (Compared.lift (chooseObjects ch ι) X) :=
  ⟨rfl, HEq.rfl⟩

omit [RightRigidCategory C] [RightRigidCategory V] [BraidedCategory V] in
/-- The unit is plain. -/
theorem isPlain_unit : IsPlain ch ι (𝟙_ (Compared (chooseObjects ch ι))) :=
  ⟨rfl, HEq.rfl⟩

variable {ch ι}

omit [RightRigidCategory C] [RightRigidCategory V] [BraidedCategory V] in
/-- Products of plain objects are plain. -/
theorem IsPlain.tensor {P Q : Compared (chooseObjects ch ι)} (hP : IsPlain ch ι P)
    (hQ : IsPlain ch ι Q) : IsPlain ch ι (P ⊗ Q) := by
  refine ⟨congrArg₂ (fun A B : V => A ⊗ B) hP.1 hQ.1, ?_⟩
  change 𝟙 (P.left ⊗ Q.left) ≫ (P.iso.hom.hom ⊗ₘ Q.iso.hom.hom) ≍ 𝟙 (P.left ⊗ Q.left)
  rw [Category.id_comp]
  exact (tensorHom_heq rfl hP.1 rfl hQ.1 hP.2 hQ.2).trans
    (heq_of_eq (id_tensorHom_id P.left Q.left))

/-- Duals of plain objects are plain. -/
theorem IsPlain.dual {P : Compared (chooseObjects ch ι)} (hP : IsPlain ch ι P) :
    IsPlain ch ι (Pᘁ : Compared (chooseObjects ch ι)) := by
  refine ⟨congrArg (fun A : V => (Aᘁ : V)) hP.1, ?_⟩
  have key : ∀ {A B : V} (f : A ⟶ B) (g : B ⟶ A), B = A → f ≍ 𝟙 A → g ≫ f = 𝟙 B →
      rightAdjointMate g ≍ 𝟙 (Aᘁ : V) := by
    intro A B f g hB hf hfg
    subst hB
    rw [eq_of_heq hf, Category.comp_id] at hfg
    rw [hfg, rightAdjointMate_id]
  have hinv : (Compared.dualIso P.iso).hom.hom = rightAdjointMate P.iso.inv.hom := by
    refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := P.right.right)
      (B' := (P.right.rightᘁ : V)) ?_
    rw [rightAdjointMate_comp_evaluation]
    exact congrArg InducedCategory.Hom.hom (rightAdjointMate_comp_evaluation P.iso.inv)
  change (dualComparison (chooseObjects ch ι) P.left).hom.hom ≫
    (Compared.dualIso P.iso).hom.hom ≍ _
  rw [dualComparison_chooseObjects_hom, hinv]
  exact (heq_of_eq (Category.id_comp _)).trans (key P.iso.hom.hom P.iso.inv.hom hP.1 hP.2
    (congrArg InducedCategory.Hom.hom P.iso.inv_hom_id))

variable (ch ι)

/-- Objects at the bases of coupons in lifted colours are plain. -/
theorem isPlain_baseColour_lift (Γ : RibbonGraphB) (col : Fin Γ.ribbons → V) (c : Fin Γ.coupons)
    (top : Bool) : IsPlain ch ι
      (Γ.baseColour (Compared.lift (chooseObjects ch ι) ∘ col) c top) := by
  have hleg : ∀ b, IsPlain ch ι
      (Γ.legColour (Compared.lift (chooseObjects ch ι) ∘ col) (!top) b) := fun b => by
    simp only [legColour]
    split
    · exact isPlain_lift ch ι _
    · exact (isPlain_lift ch ι _).dual
  unfold baseColour
  induction Γ.legs c top with
  | nil => exact isPlain_unit ch ι
  | cons b l ih =>
    cases l with
    | nil => exact hleg b
    | cons b' l => exact (hleg b).tensor ih

/-- The lifted colour of a coupon projects to the colour. -/
theorem proj_mapArrow_liftColouring {Γ : RibbonGraphB} (K : Γ.Colouring V) (c : Fin Γ.coupons) :
    (ComparedTarget.proj F).mapArrow.obj ((Compared.snd _).mapArrow.obj
        (Arrow.mk ((liftColouring (chooseObjects ch ι) K).coupon c))) =
      (Compared.fst _).mapArrow.obj
        (Arrow.mk ((liftColouring (chooseObjects ch ι) K).coupon c)) := by
  have h0 := isPlain_baseColour_lift ch ι Γ K.ribbon c false
  have h1 := isPlain_baseColour_lift ch ι Γ K.ribbon c true
  refine arrow_mk_eq_of_heq h0.1 h1.1 ?_
  refine (heq_comp h0.1 rfl h1.1 ?_ (heq_comp rfl rfl h1.1 HEq.rfl h1.2)).trans
    (heq_of_eq ((Category.id_comp _).trans (Category.comp_id _)))
  exact inv_heq ((ComparedTarget.proj F).mapIso _) (Iso.refl _) rfl h0.1 h0.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- **A graph recoloured along the choice of objects projects back to itself.** -/
theorem mapGraph_proj_of_isRecolouring {T : InManifold V o}
    {R : InManifold (ComparedTarget F) o} (h : IsRecolouring (chooseObjects ch ι) T R)
    (hproj : IsStrictOnObjects (ComparedTarget.proj F)) :
    mapGraph hproj R = T := by
  refine InManifold.ext_figure ?_
  rw [figure_mapGraph, h.eq_mapGraph, figure_mapGraph]
  rcases isEmpty_or_nonempty M with hM | hM
  · refine Prod.ext ?_ ?_
    · ext z
      exact hM.elim z.1
    · ext w
      exact hM.elim (w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
  obtain ⟨P, hP, hl⟩ := exists_drawing_liftGraph (chooseObjects ch ι) T
  rw [← mapFigure_fst_liftGraph (chooseObjects ch ι) T, hl, figure_graph_drawing,
    mapFigure_image, mapFigure_image, mapFigure_image]
  refine congrArg _ ?_
  refine Prod.ext ?_ ?_
  · simp only [mapSpaceFigure, image_image]
    refine image_congr ?_
    rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    rfl
  · simp only [mapSpaceFigure, image_image]
    refine image_congr ?_
    rintro _ ⟨c, rfl⟩
    exact Prod.ext rfl (proj_mapArrow_liftColouring ch ι P.diagram.colouring c)

end StandardForms.SkeinBaseChange

end
