import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Tower
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedOfUniversalArrow

/-!
# Twisted cohomology along maps that keep the structure sheaf

Cohomology twisted by a sheaf is unique up to natural equivalence.  If pullback along a map of
prestacks does not change maps out of the structure sheaf, cohomology is computed after pullback.

## Main results

* `MainEquivalence.VacuumUnique.isTwistedCohomology_comp`: restriction of the parameters.
* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_of_isTwistedCohomology`: uniqueness.
* `MainEquivalence.VacuumUnique.isTwistedCohomology_pullback`: pullback.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry LanglandsStatement
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k] {Z Z' : Prestack k}

/-- Twisted cohomology restricts along maps of the parameters. -/
theorem isTwistedCohomology_comp {X Y : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh Z}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c) (g : Y ⟶ X) :
    IsTwistedCohomology (g ≫ Q) x n (g ≫ c) := by
  have hP := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hP.quasicategory
  obtain ⟨T, c₀, hT, ⟨ε, h₀, h₁, hε⟩, h⟩ := isTwistedCohomology_iff.1 hc
  refine isTwistedCohomology_iff.2
    ⟨g ≫ T, g ≫ c₀, hT.comp_left g, ⟨g ▷ Δ[1] ≫ ε, ?_, ?_, fun y => ?_⟩, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, h₁]
  · obtain ⟨v, hv, hb, hh⟩ := hε (g.app _ y)
    refine ⟨v, hv, hb, hh.trans ?_⟩
    rw [← SSet.const_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  · have hp (y : Y _⦋0⦌) : PreservesSmallColimits.{u} ((MonoidalClosed.pre g).app
        (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ≫ SSet.evalAt _ y) := by
      rw [InfinityFoundations.pre_comp_evalAt]
      exact (preservesSmallColimits_iff _).2 fun _ hL _ _ hh => hh.evalAt (fun _ =>
        hasColimitsOfShape_of_isCocomplete (Prestack.isCocomplete_qcoh _) hL _) _
    have := (isStableCategory_ihom X hP).quasicategory
    have h' := h.map (F := (MonoidalClosed.pre g).app _) fun a b => isSuspension_map_ihom hP
      (fun y => (preservesSmallColimits_iff _).1 (hp y) _ fun _ => inferInstance)
      (fun y v => isZeroVertex_app_of_preservesSmallColimits (hp y) hP.exists_zero)
    rwa [pre_app_homVertexEquiv, pre_app_homVertexEquiv] at h'

/-- The components of a constant homotopy are isomorphisms. -/
theorem isIso_component_fst {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (h : ι₁ ≫ fst C.obj Δ[1] ≫ f.hom = g.hom) (x : C.obj _⦋0⦌) :
    IsIso (HoCat.component (f := f) (g := g) (fst C.obj Δ[1] ≫ f.hom) (ι₀_fst_assoc _ _) h x) := by
  obtain rfl : f = g := ObjectProperty.hom_ext _ ((ι₁_fst_assoc _ _).symm.trans h)
  rw [HoCat.component_fst]
  infer_instance

/-- Pullback from the point has a right adjoint. -/
theorem exists_adjunction_toPoint [hZq : Quasicategory (Prestack.QCoh Z : SSet.{u + 1})]
    [hP : Quasicategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})]
    (hZ : HasSmallFillers.{u} (Prestack.QCoh Z : SSet.{u + 1})) :
    ∃ G : (⟨(Prestack.QCoh Z : SSet.{u + 1}), hZq⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hP⟩,
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (Prestack.underlyingPullback (Prestack.toPoint Z))) G) :=
  exists_adjunction_of_overObjects _ fun d =>
    exists_isStronglyFinal_overObjects (Prestack.isPresentable_qcoh_point inferInstance) hZ _
      ((preservesSmallColimits_iff _).1
        (Prestack.preservesSmallColimits_underlyingPullback_field _)) d

/-- **Twisted cohomology is unique.** -/
theorem areNaturallyEquivalent_of_isTwistedCohomology
    (hZ : HasSmallFillers.{u} (Prestack.QCoh Z : SSet.{u + 1})) {X : SSet.{u + 1}}
    {Q Q' : X ⟶ Prestack.QCoh Z} {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c c' : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c)
    (hc' : IsTwistedCohomology Q' x' n c') (hQ : AreNaturallyEquivalent Q Q')
    (hx : Nonempty (hoObj x ≅ hoObj x')) : AreNaturallyEquivalent c c' := by
  have := quasicategory_dgAlgebra k
  have hpt := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hpt.quasicategory
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  obtain ⟨T, c₀, hT, hc₀, h⟩ := isTwistedCohomology_iff.1 hc
  obtain ⟨T', c₀', hT', hc₀', h'⟩ := isTwistedCohomology_iff.1 hc'
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_toPoint hZ
  obtain ⟨i⟩ := hx
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  have h₁ : AreNaturallyEquivalent T T' :=
    hT.unique (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z)
      hT' hQ (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge he)
  have h₂ : AreNaturallyEquivalent c₀ c₀' :=
    ((isRightAdjointOn_iff adj T c₀).1 hc₀).trans
      ((h₁.comp_right G.hom).trans ((isRightAdjointOn_iff adj T' c₀').1 hc₀').symm)
  obtain ⟨j⟩ := areNaturallyEquivalent_iff_vertexIso.1 h₂
  exact areNaturallyEquivalent_iff_vertexIso.2
    (IsShift.nonempty_iso (isStableCategory_ihom X hpt) j h h')

/-- **Cohomology is computed after pullback**, when maps out of the structure sheaf do not
change. -/
theorem isTwistedCohomology_pullback
    (hZ : HasSmallFillers.{u} (Prestack.QCoh Z : SSet.{u + 1}))
    (hZ' : HasSmallFillers.{u} (Prestack.QCoh Z' : SSet.{u + 1})) (f : Z' ⟶ Z)
    (hf : ∀ G, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (Prestack.underlyingPullback f) (Prestack.structureSheaf Z) G))
    {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh Z} {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} {c : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c) :
    IsTwistedCohomology (Q ≫ Prestack.underlyingPullback f)
      ((Prestack.underlyingPullback f).app _ x) n c := by
  have := quasicategory_dgAlgebra k
  have hstP := Prestack.isStableCategory_qcoh (Prestack.point k)
  have hstZ := Prestack.isStableCategory_qcoh Z
  have hstZ' := Prestack.isStableCategory_qcoh Z'
  have := hstP.quasicategory
  have := hstZ.quasicategory
  have := hstZ'.quasicategory
  obtain ⟨T, c₀, hT, hc₀, h⟩ := isTwistedCohomology_iff.1 hc
  refine isTwistedCohomology_iff.2 ⟨T ≫ Prestack.underlyingPullback f, c₀,
    hT.pullback (isCoCartesianFamily_moduleFamilyProj k) f, ?_, h⟩
  obtain ⟨G₁, ⟨adj₁⟩⟩ := exists_adjunction_toPoint hZ
  obtain ⟨G₂, ⟨adj₂⟩⟩ := exists_adjunction_toPoint hZ'
  let P : SSet.QCat.{u + 1} :=
    ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hstP.quasicategory⟩
  let H : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), hstZ.quasicategory⟩
  let Y : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z' : SSet.{u + 1}), hstZ'.quasicategory⟩
  let F₁ : P ⟶ H := ObjectProperty.homMk (Prestack.underlyingPullback (Prestack.toPoint Z))
  let F₂ : P ⟶ Y := ObjectProperty.homMk (Prestack.underlyingPullback (Prestack.toPoint Z'))
  let R : H ⟶ Y := ObjectProperty.homMk (Prestack.underlyingPullback f)
  have hcH : SSet.IsCocomplete.{u} H.obj := Prestack.isCocomplete_qcoh Z
  have hcY : SSet.IsCocomplete.{u} Y.obj := Prestack.isCocomplete_qcoh Z'
  obtain ⟨hG₁, hG₁₀⟩ := adj₁.preservesPushouts_and_zero_of_stable hstP hstZ
    (hasColimitsOfShape_of_isCocomplete hcH fun _ => inferInstance)
  obtain ⟨hG₂, hG₂₀⟩ := adj₂.preservesPushouts_and_zero_of_stable hstP hstZ'
    (hasColimitsOfShape_of_isCocomplete hcY fun _ => inferInstance)
  have hR : SSet.PreservesSmallColimits.{u} R.hom :=
    Prestack.preservesSmallColimits_underlyingPullback_field f
  have hR₂ : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (R.hom ≫ G₂.hom) := fun h x hh => by
    rw [← Category.assoc]
    exact hG₂ _ _ ((preservesSmallColimits_iff _).1 hR _ (fun _ => inferInstance) h x hh)
  have hF : F₁ ≫ R = F₂ := by
    refine ObjectProperty.hom_ext _ ?_
    change Prestack.underlyingPullback _ ≫ Prestack.underlyingPullback _ = _
    rw [← Prestack.underlyingPullback_comp, comp_toPoint_eq]
    rfl
  have key : AreNaturallyEquivalent G₁.hom (R.hom ≫ G₂.hom) := by
    refine adj₁.areNaturallyEquivalent_of_bijective_on_generator.{u} adj₂ hstP hstZ
      (hasColimitsOfShape_of_isCocomplete hcH fun _ => inferInstance) hG₁ hG₁₀ hR₂
      (fun d hd => hG₂₀ _ (isZeroVertex_app_of_preservesSmallColimits hR hstZ'.exists_zero hd))
      (fst _ _ ≫ F₂.hom) (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hF.symm))
      Prestack.isCompactGenerator_structureSheaf_point fun d => ?_
    have hi := isIso_component_fst (f := F₂) (g := F₁ ≫ R)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hF.symm)) (Prestack.structureSheaf _)
    have ho : F₁.hom.app _ (Prestack.structureSheaf (Prestack.point k)) =
        Prestack.structureSheaf Z :=
      Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))
    have hb := MappingClass.bijective_map_of_isHomotopyEquivalence
      (x := F₁.hom.app _ (Prestack.structureSheaf (Prestack.point k))) _ (ho.symm ▸ hf d)
    let i := asIso (HoCat.component (f := F₂) (g := F₁ ≫ R) (fst P.obj Δ[1] ≫ F₂.hom)
      (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hF.symm))
      (Prestack.structureSheaf _))
    exact i.symm.homFromEquiv.bijective.comp hb
  refine (isRightAdjointOn_iff adj₂ _ _).2 (((isRightAdjointOn_iff adj₁ T c₀).1 hc₀).trans ?_)
  rw [Category.assoc]
  exact key.comp_left T

end MainEquivalence.VacuumUnique

end
