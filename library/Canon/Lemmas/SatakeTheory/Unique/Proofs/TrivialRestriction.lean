import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.RestrictedFamily
import Canon.Lemmas.SatakeTheory.Existence.StrictOnTuples
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Restriction of representations along a section

A section of the spaces on which representations live over the tuples, such as the trivial bundles,
restricts the families of representations to the families of sheaves on tuples.  Restriction
preserves values and colimits.  Over tuples of base colours there is no formal neighbourhood, and
restriction is an isomorphism there.

## Main definitions and results

* `SatakeTheory.restrictToTuples s`: restriction along a section `s`.
* `SatakeTheory.representationPullback_restrictToTuples`: sheaves on tuples.
* `SatakeTheory.preservesValuesAndColimits_restrictToTuples`: values and colimits.
* `SatakeTheory.isIso_fibreMap_restrictToTuples`: tuples of base colours.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsSpectral SSet Opposite Limits Simplicial

noncomputable section

namespace SatakeTheory

/-- Maps to the mapping object out of nothing are determined by their image in the base. -/
theorem eq_of_noSupport {S T : SSet.{u}} {b : T ⟶ S} {N W : Over S}
    (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌), vertexOf e (0 : Fin 2) = b.app _ t →
      vertexOf e (1 : Fin 2) = N.hom.app _ z → False)
    (f g : Over.mk b ⟶ mappingFibration N W) : f = g := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun t => ?_))
  have key : ∀ f : Over.mk b ⟶ mappingFibration N W,
      MappingSimplex.base (f.left.app n t) = SSet.yonedaEquiv.symm (b.app n t) := fun f =>
    SSet.yonedaEquiv.injective ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n)
      t).trans (Equiv.apply_symm_apply _ _).symm)
  refine MappingSimplex.eq_of_map_eq ((key f).trans (key g).symm) (Over.OverMorphism.ext
    (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)))
  have he := mappingFibration.isEmpty_arrowsOut b h t m
  rw [← key f] at he
  exact (he.false w).elim

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

/-- Restriction to the section and pulling back keeps the operation. -/
theorem hom_section_toOperation : ((representationPoints X W).hom ≫ s.left) ≫
    representationPoints.toOperation X W = representationPoints.toOperation X W :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Over.w s)).trans (Category.id_comp _))))

/-- Restriction to the section and pulling back keeps the algebra. -/
theorem hom_section_toAlgebras : ((representationPoints X W).hom ≫ s.left) ≫
    representationPoints.toAlgebras X W = representationPoints.toAlgebras X W :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Over.w s)).trans (Category.id_comp _))))

/-- **Over colours of base kind the points of representations are those of a section.** -/
theorem partPoints_map_section {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    (hσ : ∀ i a, ((σ.obj i).colour a).isHecke = false)
    (hω : dgPointsOverMap ((representationPoints X W).hom ≫ s.left) (hom_section_toAlgebras s) ≫
      pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W =
      pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W) :
    partPoints.map (dgPointsOverMap ((representationPoints X W).hom ≫ s.left)
      (hom_section_toAlgebras s)) hω σ = 𝟙 _ := by
  let u : partPoints (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
      representationPoints.toOperation X W) σ ⟶ (representationPoints X W).left :=
    pullback.snd _ _ ≫ pullback.fst _ _
  have hu : u ≫ (representationPoints X W).hom ≫ s.left = u := by
    refine congrArg (fun f : Over.mk (u ≫ (representationPoints X W).hom) ⟶
      representationPoints X W => f.left) (eq_of_noSupport (fun e t z h₀ h₁ => ?_)
        (Over.homMk (u ≫ (representationPoints X W).hom ≫ s.left) ?_) (Over.homMk u rfl))
    · refine not_incidence_of_base X e z ?_ h₁
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation σ))
        (g := pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
          representationPoints.toOperation X W)) (op ⦋0⦌)) t
      rw [h₀]
      refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
        (FactorisationOperation.colour (c.obj 0)).isHecke) h).symm.trans ?_
      exact hσ _ _
    · exact (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Over.w s)).trans (Category.comp_id _))))
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans (Eq.trans (pullback.hom_ext ?_ ?_) (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans hu
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

/-- **Restriction of representations along a section** over the tuples. -/
def restrictToTuples : representationFamily X W ⟶ tupleFamily X :=
  sheafFamily.pullback s.left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w s)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w s)))

/-- It lies over the operators. -/
theorem restrictToTuples_proj :
    restrictToTuples s ≫ tupleFamily.proj X = representationFamily.proj X W :=
  sheafFamily.pullback_proj _ _ _

omit [CharZero k] in
/-- **It is the identity of the sheaves on tuples** over base colours. -/
theorem representationPullback_restrictToTuples :
    representationPullback X W ≫ restrictToTuples s = (tupleSheaves X).ι :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((LanglandsTheory.sheafFamily_pullback_comp
    (Over.w s) rfl rfl _ _ (Category.id_comp _) (Category.id_comp _)).trans
      (LanglandsTheory.sheafFamily_pullback_eq_id rfl _ _))).trans (Category.comp_id _))

/-- **Restriction to the tuples** preserves values and colimits. -/
theorem preservesValuesAndColimits_restrictToTuples :
    PreservesValuesAndColimits (representationFamily.proj X W) (tupleFamily.proj X)
      (restrictToTuples s) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  refine ⟨restrictToTuples_proj s, fun e he => ?_, fun v => ?_⟩
  · rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hT]
    rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR] at he
    exact Sections.isCoCartesianEdge_pullback (leftFibrations_dgPointsOver X W)
      (liftsAlongOutputs_representationPoints X W) (leftFibrations_tuplePoints X)
      (liftsAlongOutputs_tuplePoints X) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)
      _ _ (Limits.pullback.lift_snd _ _ _) he
  · exact @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hR.1 hT.1 _ _
      (Limits.pullback.lift_snd _ _ _) v

omit [CharZero k] in
/-- Over colours of base kind a sheaf is pulled back from its restriction. -/
theorem pullback_section_app {Δ : SimplexCategoryᵒᵖ} (x : (representationFamily X W).obj Δ)
    (hx : ∀ i a, ((x.1.obj i).colour a).isHecke = false) :
    (sheafFamily.pullback ((representationPoints X W).hom ≫ s.left) (hom_section_toOperation s)
      (hom_section_toAlgebras s)).app Δ x = x :=
  CorrespondenceSimplex.mk_congr
    ((congrArg (· ≫ x.2.1) (partPoints_map_section s hx _)).trans (Category.id_comp _)) _ _

/-- **Over a tuple of base colours restriction is an isomorphism.** -/
theorem isIso_fibreMap_restrictToTuples (v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)
    (hv : ∀ a, ((v.obj 0).colour a).isHecke = false) :
    IsIso (fibreMap (restrictToTuples s) (restrictToTuples_proj s) v) := by
  let G : tupleFamily X ⟶ representationFamily X W :=
    sheafFamily.pullback (representationPoints X W).hom rfl rfl
  have hG : G ≫ representationFamily.proj X W = tupleFamily.proj X :=
    sheafFamily.pullback_proj _ _ _
  have hGs : G ≫ restrictToTuples s = 𝟙 _ :=
    (LanglandsTheory.sheafFamily_pullback_comp (Over.w s) rfl rfl _ _ (Category.id_comp _)
      (Category.id_comp _)).trans (LanglandsTheory.sheafFamily_pullback_eq_id rfl _ _)
  have hsG : restrictToTuples s ≫ G = sheafFamily.pullback
      ((representationPoints X W).hom ≫ s.left) (hom_section_toOperation s)
      (hom_section_toAlgebras s) :=
    LanglandsTheory.sheafFamily_pullback_comp rfl _ _ _ _ _ _
  refine ⟨fibreMap G hG v, NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _
    fun y => Subtype.ext ((congrArg (fun f : representationFamily X W ⟶ _ => f.app Δ y.1)
      hsG).trans (pullback_section_app s y.1 fun i a => ?_))),
    (cancel_mono (fibre _ v).ι).1 ?_⟩
  · have e : (representationFamily.proj X W).app Δ y.1 = (SSet.const v : Δ[0] ⟶ _).app Δ
        (stdSimplex.isTerminalObj₀.from _ |>.app Δ y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibre_ι_comp (representationFamily.proj X W) v) Δ) y
    revert a
    change ∀ a, ((((representationFamily.proj X W).app Δ y.1).obj i).colour a).isHecke = false
    rw [e]
    exact hv
  · rw [Category.assoc]
    exact (congrArg ((fibre _ v).ι ≫ ·) hGs).trans (Category.comp_id _)

end SatakeTheory

end
