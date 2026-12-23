import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops

/-!
# Transfer along an equivalence of the loops

The criterion for connected loops of rigidified families may be checked after composing the loops
`G` with a map to another left fibration that is a weak equivalence on all fibres.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_postcomp_postcomp`
* `InfinityCat.mappingFibration.subsingleton_π₀_loops_rigidified_of_fibrewise`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.ArrowRetraction
open SSet.modelCategoryQuillen HomotopicalAlgebra HigherCat InfinityCat.mapOver

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat _root_.InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W W' T : Over S}

/-- A fibrewise weak equivalence gives one of maps into the mapping objects. -/
theorem isWeakEquivalence_postcomp_postcomp (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (u : W ⟶ W')
    (hu : ∀ a : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullbackFibreMap u.left (Over.w u) (SSet.const (X := Δ[0]) a))) (T : Over S) :
    HigherCat.IsWeakEquivalence
      (mapOver.postcomp T.hom (mappingFibration.postcomp N u).left
        (Over.w (mappingFibration.postcomp N u))) := by
  have := hW.kanComplex_mapOver (arrowTriples.hom T.hom N.hom)
  have := hW'.kanComplex_mapOver (arrowTriples.hom T.hom N.hom)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (curriedMap T N W')) ?_
  rw [curriedMap_postcomp]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (mapOver.isWeakEquivalence_postcomp_of_fibrewise _ hW hW' _ _ fun _ => hu _)

/-- Values of sections on cylinders under a map. -/
theorem postcomp_sectionCylinderPoint {M M' : Over S} (c : Over.mk (𝟙 S) ⟶ M) (e : M ⟶ M')
    {A : SSet.{u}} (K : A ⟶ S) :
    (mapOver.postcomp K e.left (Over.w e)).app _ (sectionCylinderPoint c K) =
      sectionCylinderPoint (c ≫ e) K :=
  Subtype.ext ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)))

/-- Connectedness of a fibre is reflected by a weak equivalence of fibrations. -/
theorem subsingleton_π₀_fibre_of_square {A B A' B' : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex A'] [SSet.KanComplex B'] {p : A ⟶ B} {p' : A' ⟶ B'}
    [Fibration p] [Fibration p'] {f : A ⟶ A'} {g : B ⟶ B'} (hf : HigherCat.IsWeakEquivalence f)
    (hg : HigherCat.IsWeakEquivalence g) (h : p ≫ g = f ≫ p') {b : Δ[0] ⟶ B} {b' : Δ[0] ⟶ B'}
    (hb : b ≫ g = b') [Subsingleton (π₀ (pullback p' b'))] :
    Subsingleton (π₀ (pullback p b)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have h₁ := isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback p b)
  have h₂ := isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback p' b')
  have : Subsingleton (π₀ (hoPullback p' b')) := h₂.bijective_mapπ₀.2.subsingleton
  exact (h₁.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hf (isWeakEquivalence_id _)
    hg h (hb.trans (Category.id_comp _).symm))).bijective_mapπ₀.1.subsingleton

/-- **Connected loops of rigidified families, checked after a fibrewise equivalence.** -/
theorem subsingleton_π₀_loops_rigidified_of_fibrewise [Quasicategory S]
    (hW : leftFibrations W.hom) (hT : leftFibrations T.hom) (hW' : leftFibrations W'.hom)
    (π : T ⟶ W) (τ : Over.mk (𝟙 S) ⟶ T) (σ : Over.mk (𝟙 S) ⟶ N)
    (cM : Over.mk (𝟙 S) ⟶ mappingFibration N (pathFibreProduct (τ ≫ π) (τ ≫ π)))
    (u : pathFibreProduct (τ ≫ π) (τ ≫ π) ⟶ W')
    (hu : ∀ a : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullbackFibreMap u.left (Over.w u) (SSet.const (X := Δ[0]) a)))
    {s t : S _⦋0⦌} (hT₀ : HigherCat.IsWeakEquivalence
      (toUnit (pullback T.hom (SSet.const (X := Δ[0]) s))))
    {K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S} (h₀ : ι₀ ≫ K = SSet.const s)
    (h₁ : ι₁ ≫ K = SSet.const t)
    (hC : Subsingleton (π₀ (hoPullback (sectionFibrePoint (reflLoopsSection (τ ≫ π) ≫ u) s)
      (sectionFibrePoint (reflLoopsSection (τ ≫ π) ≫ u) s))))
    (ht : ∀ v : (pullback (mappingFibration N W').hom (SSet.const (X := Δ[0]) t)) _⦋0⦌,
      SSet.mapπ₀ (pullbackFibreMap (evalSection σ W').left (Over.w _) _) (π₀.mk v) =
        π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (reflLoopsSection (τ ≫ π) ≫ u) t)) →
      π₀.mk v = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint (cM ≫ mappingFibration.postcomp N u) t)))
    [Subsingleton (π₀ (pullback (mapOver.precomp ι₁ h₁ (mappingFibration N W').hom)
      (SSet.const (X := Δ[0])
        (sectionCylinderPoint (cM ≫ mappingFibration.postcomp N u) (SSet.const (X := Δ[0]) t)))))] :
    Subsingleton (π₀ (hoPullback (sectionFibrePoint (constantsRigidSection π τ σ) s)
      (sectionFibrePoint (constantsRigidSection π τ σ) s))) := by
  let g := τ ≫ π
  have hS : leftFibrations (Over.mk (𝟙 S)).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  have hG := pathFibreProduct.leftFibrations_hom g g hS hS hW
  have hMG := mappingFibration.leftFibrations_hom (N := N) hG
  have hMW := mappingFibration.leftFibrations_hom (N := N) hW'
  have := InfinityCat.kanComplex_fibre_of_leftFibration hG s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW' s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hMG t
  have := InfinityCat.kanComplex_fibre_of_leftFibration hMW t
  have := kanComplex_stdSimplex_zero.{u}
  have := hMG.kanComplex_mapOver K
  have := hMW.kanComplex_mapOver K
  have := hMG.kanComplex_mapOver (SSet.const (X := Δ[0]) t)
  have := hMW.kanComplex_mapOver (SSet.const (X := Δ[0]) t)
  have hut : HigherCat.IsWeakEquivalence (pullbackFibreMap (mappingFibration.postcomp N u).left
    (Over.w _)
      (SSet.const (X := Δ[0]) t)) :=
    (mapOver.isWeakEquivalence_postcomp_const_iff t _ _).1
      (isWeakEquivalence_postcomp_postcomp hG hW' u hu (Over.mk (SSet.const (X := Δ[0]) t)))
  have := hMG.fibration_precomp (ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) h₁
  have := hMW.fibration_precomp (ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) h₁
  have := subsingleton_π₀_fibre_of_square
    (p := mapOver.precomp ι₁ h₁ (mappingFibration N (pathFibreProduct g g)).hom)
    (p' := mapOver.precomp ι₁ h₁ (mappingFibration N W').hom)
    (isWeakEquivalence_postcomp_postcomp hG hW' u hu (Over.mk K))
    (isWeakEquivalence_postcomp_postcomp hG hW' u hu (Over.mk (SSet.const (X := Δ[0]) t)))
    (postcomp_precomp ι₁ h₁ _ _).symm
    (b := SSet.const (sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)))
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (postcomp_sectionCylinderPoint cM (mappingFibration.postcomp N u)
        (SSet.const (X := Δ[0]) t))))
  refine subsingleton_π₀_loops_rigidified hW hT π τ σ cM hT₀ h₀ h₁ ?_ fun v hv => ?_
  · exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) (hu s)
      ((sectionFibrePoint_comp _ u s).trans (Category.id_comp _).symm)
      ((sectionFibrePoint_comp _ u s).trans
        (Category.id_comp _).symm)).bijective_mapπ₀.1.subsingleton
  · refine hut.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk _ (SSet.yonedaEquiv _), ← SSet.yonedaEquiv_comp, sectionFibrePoint_comp,
      SSet.mapπ₀_mk]
    refine ht _ ?_
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply,
      pathFibreProduct.fibreMap_comm (postcomp_comp_evalSection σ u) t,
      SSet.mapπ₀_comp_apply, hv, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, sectionFibrePoint_comp]

end SatakeTheory.RankOne.InfinityCat.mappingFibration

end
