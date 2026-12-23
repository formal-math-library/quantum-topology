import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints

/-!
# The projective line over another ring

The projective line over an `R`-algebra `A` is the base change of the projective line over `R`.

## Main results

* `SatakeTheory.Transforms.isPullback_lineBaseMap`
-/

noncomputable section

universe u

open CategoryTheory HomogeneousLocalization MvPolynomial HomogeneousIdeal Limits AlgebraicGeometry
  AlgebraicGeometry.projectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

namespace SatakeTheory.Transforms

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Homogeneous polynomials over another ring. -/
def lineBaseHom : grading 1 R →+*ᵍ grading 1 A where
  __ := MvPolynomial.map (algebraMap R A)
  map_mem hp := IsHomogeneous.map hp _

theorem lineBaseHom_C (r : R) : lineBaseHom R A (C r) = C (algebraMap R A r) :=
  MvPolynomial.map_C _ r

theorem lineBaseHom_X (i : Fin 2) : lineBaseHom R A (X i) = X i :=
  MvPolynomial.map_X _ i

theorem irrelevant_le_map_lineBaseHom :
    irrelevant (grading 1 A) ≤ (irrelevant (grading 1 R)).map (lineBaseHom R A) := by
  refine (irrelevant_le _).2 fun n hn x hx => ?_
  rw [← support_sum_monomial_coeff x]
  refine sum_mem fun d hd => ?_
  have h1 : monomial d 1 ∈ irrelevant (grading 1 R) :=
    mem_irrelevant_of_mem _ hn (isHomogeneous_monomial 1 (by
      rw [Finsupp.degree_eq_weight_one]
      exact hx (mem_support_iff.1 hd)))
  have h2 := Ideal.mem_map_of_mem (lineBaseHom R A).toRingHom h1
  rw [show (lineBaseHom R A).toRingHom (monomial d 1) = monomial d 1 by
    exact (map_monomial _ _ _).trans (by rw [map_one])] at h2
  have h3 := Ideal.mul_mem_left _ (C (x.coeff d)) h2
  rw [C_mul_monomial, mul_one] at h3
  exact h3

/-- The projection to the projective line over the smaller ring. -/
def lineBaseMap : (projectiveLine A).left ⟶ (projectiveLine R).left :=
  Proj.map (lineBaseHom R A) (irrelevant_le_map_lineBaseHom R A)

/-- The projection in a chart. -/
@[reassoc]
theorem chart_lineBaseMap (i : Fin 2) : chart A i ≫ lineBaseMap R A =
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R A))) ≫ chart R i := by
  have h1 : Submonoid.powers (X i : MvPolynomial (Fin 2) R) ≤
      (Submonoid.powers (X i : MvPolynomial (Fin 2) A)).comap (lineBaseHom R A) := by
    rw [Submonoid.powers_le]
    exact ⟨1, by simp [lineBaseHom_X]⟩
  have h2 : Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos ≫ lineBaseMap R A =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (lineBaseHom R A) h1)) ≫
        Proj.awayι (grading 1 R) (X i) (coordinate_mem 1 R i) one_pos := by
    have h3 (t : MvPolynomial (Fin 2) A) (ht : t ∈ grading 1 A 1) (h : lineBaseHom R A (X i) = t)
        (h' : Submonoid.powers (X i : MvPolynomial (Fin 2) R) ≤
          (Submonoid.powers t).comap (lineBaseHom R A)) :
        Proj.awayι (grading 1 A) t ht one_pos ≫ lineBaseMap R A =
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (lineBaseHom R A) h')) ≫
            Proj.awayι (grading 1 R) (X i) (coordinate_mem 1 R i) one_pos := by
      subst h
      exact Proj.awayι_comp_map _ _ one_pos _ (coordinate_mem 1 R i)
    exact h3 _ _ (lineBaseHom_X R A i) h1
  have h3 : (HomogeneousLocalization.map (lineBaseHom R A) h1).comp (chartEquiv R i).toRingHom =
      (chartEquiv A i).toRingHom.comp (MvPolynomial.map (algebraMap R A)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
    · change HomogeneousLocalization.map _ h1 (chartHom R i (C r)) =
        chartHom A i (MvPolynomial.map _ (C r))
      rw [map_C, chartHom, eval₂Hom_C, chartHom, eval₂Hom_C]
      refine HomogeneousLocalization.val_injective _ ?_
      change Localization.mk (lineBaseHom R A (C r)) ⟨lineBaseHom R A 1, _⟩ =
        Localization.mk (C (algebraMap R A r)) ⟨1, _⟩
      congr 1
      · exact map_C _ r
      · exact Subtype.ext (map_one (lineBaseHom R A))
    · change HomogeneousLocalization.map _ h1 (chartHom R i (X j)) =
        chartHom A i (MvPolynomial.map _ (X j))
      rw [map_X, chartHom, eval₂Hom_X', chartHom, eval₂Hom_X']
      refine HomogeneousLocalization.val_injective _ ?_
      change Localization.mk (lineBaseHom R A (X (i + 1) ^ 1)) ⟨lineBaseHom R A (X i ^ 1), _⟩ =
        Localization.mk (X (i + 1) ^ 1) ⟨X i ^ 1, _⟩
      congr 1
      · simp [lineBaseHom_X]
      · exact Subtype.ext (by simp [lineBaseHom_X])
  change (Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos) ≫ lineBaseMap R A =
      Spec.map _ ≫ Spec.map (chartEquiv R i).symm.toCommRingCatIso.hom ≫
        Proj.awayι (grading 1 R) (X i) (coordinate_mem 1 R i) one_pos
  refine (Category.assoc _ _ _).trans ((congrArg (Spec.map _ ≫ ·) h2).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  obtain ⟨p, rfl⟩ := (chartEquiv R i).surjective p
  have h4 := RingHom.congr_fun h3 p
  change (chartEquiv A i).symm (HomogeneousLocalization.map _ h1 (chartEquiv R i p)) =
    MvPolynomial.map _ ((chartEquiv R i).symm (chartEquiv R i p))
  rw [RingEquiv.symm_apply_eq, RingEquiv.symm_apply_apply]
  exact h4

/-- The part of the other projective line over a chart is the chart. -/
theorem isPullback_chart (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) (algebraMap R A))))
      (chart A i) (chart R i) (lineBaseMap R A) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (chart_lineBaseMap R A i) ?_
  rw [opensRange_chart, opensRange_chart]
  refine (Proj.map_preimage_basicOpen _ _ _).trans ?_
  exact congrArg (Proj.basicOpen (grading 1 A)) (lineBaseHom_X R A i)

/-- The affine line over another ring is a base change. -/
theorem isPullback_affineLine :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) (algebraMap R A))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R (MvPolynomial (Fin 1) R) A (MvPolynomial (Fin 1) A))

/-- **The projective line over another ring** is a base change. -/
theorem isPullback_lineBaseMap :
    IsPullback (lineBaseMap R A) (projectiveLine A).hom (projectiveLine R).hom
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let U : (projectiveLine R).left.OpenCover :=
    .mkOfCovers (Fin 2) (fun _ => Spec (.of (MvPolynomial (Fin 1) R))) (chart R)
      (fun x => by
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
          ((iSup_opensRange_chart R).ge (Set.mem_univ x))
        exact ⟨i, hi⟩) fun i => inferInstance
  refine Scheme.isPullback_of_openCover _ _ _ _ U fun i => ?_
  have h1 := isPullback_chart R A i
  have h2 : IsPullback (pullback.snd (lineBaseMap R A) (chart R i))
      (pullback.fst (lineBaseMap R A) (chart R i)) (chart R i) (lineBaseMap R A) :=
    (IsPullback.of_hasPullback _ _).flip
  have h4 : IsPullback (pullback.snd (lineBaseMap R A) (chart R i))
      (pullback.fst (lineBaseMap R A) (chart R i) ≫ (projectiveLine A).hom)
      (chart R i ≫ (projectiveLine R).hom) (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    refine (isPullback_affineLine R A).of_iso (h1.isoIsPullback _ _ h2) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (h1.isoIsPullback_hom_fst _ _ h2).symm
    · rw [← Category.assoc, h1.isoIsPullback_hom_snd _ _ h2]
      exact (Category.comp_id _).trans (chart_hom A i).symm
    · exact (Category.comp_id _).trans ((chart_hom R i).symm.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact h4

end SatakeTheory.Transforms

end
