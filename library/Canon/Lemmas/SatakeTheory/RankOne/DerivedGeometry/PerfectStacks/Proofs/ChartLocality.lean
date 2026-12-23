import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartSheaf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LocalisationTorsion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.Proofs.PushforwardCriterion

/-!
# The structure sheaves of affine opens are local for the opens they lie in

The structure sheaf of an affine open inside another is local for the larger one, and the product
of those of two affine opens is local for their intersection: the part of it that vanishes on the
intersection is local for both opens, so it is a pushforward from the second whose values at the
first are read at the intersection, hence zero.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.isIso_whiskerRight_chartSheaf`: inclusions.
* `DerivedGeometry.PerfectStacks.isIso_whiskerRight_chartSheaf_tensor`: intersections.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X)) (hdiag : HasAffineDiagonal X.proj)

/-- The structure sheaf of an affine open is local for an affine open containing it. -/
theorem isIso_whiskerRight_chartSheaf {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hy : IsAffineOpenPoint X y.1.1) (hz : IsAffineOpenPoint X z.1.1) (e : SSet.Edge y z) :
    IsIso (η[chartSheaf hY hdiag hy] ▷ chartSheaf hY hdiag hz) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra X).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra X).app _ z = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let d := e.map (dgPoints.algebra X)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := S)
    (SSet.Edge.mk d.edge (d.src_eq.trans hR) (d.tgt_eq.trans hS))
  have h := isIso_pointFunctor_map_chartUnit hY hdiag hy hR hS φ e hφ.symm
  obtain ⟨K, hK, ⟨i⟩, -⟩ := exists_pointFunctor_iso hY hS
  have := hK
  rw [← NatIso.naturality_1 i, Functor.comp_map] at h
  simp only [isIso_comp_left_iff, isIso_comp_right_iff] at h
  have := h
  have : IsIso ((evaluationColours hY z).map η[chartSheaf hY hdiag hy]) :=
    isIso_of_reflects_iso _ K
  exact (chartAdjunction hY hdiag hz).isIso_whiskerRight_of_local
    (isIso_chartAdjunction_unit_tensor hY hdiag hz) _
    (inferInstanceAs (IsIso ((chartAdjunction hY hdiag hz).unit.app
      ((chartPushforward hY hdiag hz).obj (𝟙_ _)))))

/-- A sheaf local for one affine open that vanishes at a dg point through which the points of
both opens factor is zero at the other. -/
theorem isZero_evaluation_of_local {a b w : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (ha : IsAffineOpenPoint X a.1.1) (hb : IsAffineOpenPoint X b.1.1)
    (hw : ∀ x, Nonempty (SSet.Edge a x) → Nonempty (SSet.Edge b x) → Nonempty (SSet.Edge w x))
    (M : HomotopyQCoh X hY) (hM : IsIso ((chartAdjunction hY hdiag hb).unit.app M))
    (h : letI := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
      IsZero ((hoFunctor.map (underlyingEvaluation X w)).toFunctor.obj
        ((underlyingToColours (qcohTensorCategory X hY)).inv.obj M))) :
    letI := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
    IsZero ((hoFunctor.map (underlyingEvaluation X a)).toFunctor.obj
      ((underlyingToColours (qcohTensorCategory X hY)).inv.obj M)) := by
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated (k := k)
  let LC := underlyingToColours (qcohTensorCategory X hY)
  let LD := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra X).app _ b))
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  have : LD.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨P, hP, hbP, hbi⟩ := id hb
  obtain ⟨Q, hQ, haQ, hai⟩ := id ha
  obtain ⟨G₀, -, ⟨adj₀⟩, -, -, hval⟩ := exists_chart_pushforward hT hdiag hP hbP hbi
  obtain ⟨w', hw', -, hG⟩ := hval hQ haQ hai
  have hwm : w'.1.1 ∈ P ∩ Q := (vertex_mem_fullSubcomplex_iff _).1 hw'
  obtain ⟨hb', hbb⟩ := isStronglyInitial_dgPoints_of_open hT hP hbP hbi
  obtain ⟨ha', haa⟩ := isStronglyInitial_dgPoints_of_open hT hQ haQ hai
  obtain ⟨eb⟩ := hbb.nonempty_edge ⟨w', (vertex_mem_fullSubcomplex_iff _).2 hwm.1⟩
  obtain ⟨ea⟩ := haa.nonempty_edge ⟨w', (vertex_mem_fullSubcomplex_iff _).2 hwm.2⟩
  obtain ⟨ew⟩ := hw w' ⟨ea.map (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) _).ι⟩
    ⟨eb.map (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) _).ι⟩
  -- the sheaf is a pushforward from the second open
  let adjC : LC.inv ⊣ LC := LC.asEquivalence.symm.toAdjunction
  let adjD : LD ⊣ LD.inv := LD.asEquivalence.toAdjunction
  let adj := (adjC.comp (adj₀.comp adjD)).ofNatIsoLeft (evaluationColoursIso hY b)
  let x := LD.inv.obj ((evaluationColours hY b).obj M)
  let i : LC.inv.obj M ≅ (hoFunctor.map G₀).toFunctor.obj x :=
    LC.inv.mapIso (asIso ((chartAdjunction hY hdiag hb).unit.app M) ≪≫
      ((chartAdjunction hY hdiag hb).rightAdjointUniq adj).app _) ≪≫
      (LC.asEquivalence.unitIso.app _).symm
  let := hoPreadditive (isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ a))
  let := hoPreadditive (isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ w))
  refine IsZero.of_iso ?_ ((hoFunctor.map (underlyingEvaluation X a)).toFunctor.mapIso i)
  refine (isZero_evaluation_iff _).2 fun n => (hG x.as.as n).2 ?_
  exact homologyVanishes_of_edge _ ew ((isZero_evaluation_iff _).1 (h.of_iso
    ((hoFunctor.map (underlyingEvaluation X w)).toFunctor.mapIso i).symm)) n

variable [Preadditive (HomotopyQCoh X hY)] [HasShift (HomotopyQCoh X hY) ℤ]
  [HasZeroObject (HomotopyQCoh X hY)]
  [∀ n : ℤ, (shiftFunctor (HomotopyQCoh X hY) n).Additive]
  [Pretriangulated (HomotopyQCoh X hY)]
  [∀ Z : HomotopyQCoh X hY, (MonoidalCategory.tensorRight Z).CommShift ℤ]
  [∀ Z : HomotopyQCoh X hY, (MonoidalCategory.tensorRight Z).IsTriangulated]

/-- **The product over two affine opens is local for their intersection.** -/
theorem isIso_whiskerRight_chartSheaf_tensor {a b w : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (ha : IsAffineOpenPoint X a.1.1) (hb : IsAffineOpenPoint X b.1.1)
    (hwo : IsAffineOpenPoint X w.1.1)
    (hw : ∀ x, Nonempty (SSet.Edge a x) → Nonempty (SSet.Edge b x) → Nonempty (SSet.Edge w x)) :
    IsIso (η[chartSheaf hY hdiag hwo] ▷ (chartSheaf hY hdiag ha ⊗ chartSheaf hY hdiag hb)) := by
  have := quasicategory_dgAlgebra k
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  let Ew := chartSheaf hY hdiag hwo
  let Z := chartSheaf hY hdiag ha ⊗ chartSheaf hY hdiag hb
  obtain ⟨K, g, δ, hK⟩ := Pretriangulated.distinguished_cocone_triangle η[Ew]
  refine (Triangle.isZero₃_iff_isIso₁ _ ((MonoidalCategory.tensorRight Z).map_distinguished _ hK)).1
    ?_
  have hKw : IsZero (K ⊗ Ew) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((MonoidalCategory.tensorRight Ew).map_distinguished _ hK)).2
      (show IsIso (η[Ew] ▷ Ew) by
        rw [chartSheaf_one]
        exact (isIdempotentObject_chartUnit hY hdiag hwo).1)
  change IsZero (K ⊗ Z)
  have hlocal : ∀ {c : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hc : IsAffineOpenPoint X c.1.1),
      IsIso ((chartAdjunction hY hdiag hc).unit.app (chartSheaf hY hdiag hc)) := fun hc =>
    inferInstanceAs (IsIso ((chartAdjunction hY hdiag hc).unit.app
      ((chartPushforward hY hdiag hc).obj (𝟙_ _))))
  have hZa := (chartAdjunction hY hdiag ha).isIso_unit_app_tensor_right
    (isIso_chartAdjunction_unit_tensor hY hdiag ha) K
    (isIso_chartAdjunction_unit_tensor hY hdiag ha _ (chartSheaf hY hdiag hb) (hlocal ha))
  have hZb := (chartAdjunction hY hdiag hb).isIso_unit_app_tensor_right
    (isIso_chartAdjunction_unit_tensor hY hdiag hb) K
    ((chartAdjunction hY hdiag hb).isIso_unit_app_tensor_right
      (isIso_chartAdjunction_unit_tensor hY hdiag hb) (chartSheaf hY hdiag ha) (hlocal hb))
  -- it vanishes at the point of the intersection
  let Φ : ∀ c : (dgPoints X : SSet.{u + 1}) _⦋0⦌, HomotopyQCoh X hY ⥤ _ := fun c =>
    LC.inv ⋙ (hoFunctor.map (underlyingEvaluation X c)).toFunctor
  have hval : ∀ c, (underlyingToColours (moduleTensorCategoryAt
      ((dgPoints.algebra X).app _ c))).IsEquivalence := fun c => isEquivalence_underlyingToColours _
  have hleft : ∀ {c} (_ : IsAffineOpenPoint X c.1.1), (Φ c).IsLeftAdjoint := fun {c} hc => by
    let LD := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra X).app _ c))
    have := hval c
    exact (((chartAdjunction hY hdiag hc).comp LD.asEquivalence.symm.toAdjunction).ofNatIsoLeft
      ((Functor.isoWhiskerRight (evaluationColoursIso hY c).symm LD.inv) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LC.inv
          (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ LD.asEquivalence.unitIso.symm ≪≫
            Functor.rightUnitor _))).isLeftAdjoint
  have hzero : IsZero ((Φ w).obj (K ⊗ Z)) := by
    let := hoPreadditive (isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ w))
    let LD := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra X).app _ w))
    have := hval w
    have := hleft hwo
    let f : (K ⊗ Z) ⊗ 𝟙_ _ ⟶ (K ⊗ Z) ⊗ Ew := (K ⊗ Z) ◁ η[Ew]
    have : IsIso ((evaluationColours hY w).map f) := by
      rw [Functor.Monoidal.map_whiskerLeft]
      infer_instance
    have h1 : IsIso (LD.map ((Φ w).map f)) := by
      have h2 := this
      rw [← NatIso.naturality_1 (evaluationColoursIso hY w)] at h2
      simp only [Functor.comp_map, isIso_comp_left_iff, isIso_comp_right_iff] at h2
      exact h2
    have : IsIso ((Φ w).map f) :=
      (Functor.FullyFaithful.ofFullyFaithful LD).isIso_of_isIso_map _
    refine IsZero.of_iso ?_ ((Φ w).mapIso (ρ_ _).symm ≪≫ asIso ((Φ w).map f))
    exact (Φ w).map_isZero (((MonoidalCategory.tensorRight Z).map_isZero hKw).of_iso
      (α_ _ _ _ ≪≫ whiskerLeftIso K (β_ Z Ew) ≪≫ (α_ _ _ _).symm))
  -- hence at the first open
  have hA : IsZero ((Φ a).obj (K ⊗ Z)) :=
    isZero_evaluation_of_local hY hdiag ha hb hw _ hZb hzero
  -- and so it is zero
  let := hoPreadditive (isStableCategory_underlying_modProj (v := (dgPoints.algebra X).app _ a))
  let LA := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra X).app _ a))
  have := hval a
  have := hleft ha
  rw [IsZero.iff_id_eq_zero] at hA ⊢
  refine ((chartAdjunction hY hdiag ha).bijective_map_of_local (K ⊗ Z)).1 ?_
  refine (cancel_epi ((evaluationColoursIso hY a).hom.app (K ⊗ Z))).1 ?_
  rw [← (evaluationColoursIso hY a).hom.naturality, ← (evaluationColoursIso hY a).hom.naturality]
  refine congrArg (· ≫ _) (congrArg LA.map ?_)
  exact ((Φ a).map_id _).trans (hA.trans ((Φ a).map_zero _ _).symm)

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
