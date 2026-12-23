import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc

/-!
# A curve is glued from a disc and the complement of a point

Let `x` be a rational point of a curve with a uniformiser `t` and let `R` be an algebra.  The
punctured disc `Spec R((t))` is the part off `x` of the disc `Spec R⟦t⟧`, and on a smooth
projective curve over an algebraically closed field the disc and the part off `x` have gluing
charts in the product with `Spec R`.

## Main results

* `AlgebraicGeometry.IsUniformizerAt.isPullback_puncturedDiscMapOver`: the punctured disc.
* `AlgebraicGeometry.IsUniformizerAt.hasGlueCharts_discMapOver`: the gluing charts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.BeilinsonDrinfeld (chartMap)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)
open ClassicalLanglands
open SatakeTheory.PointFibre (constantPoint exists_discEquiv)
open scoped PowerSeries TensorProduct

namespace AlgebraicGeometry.IsUniformizerAt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- A point of the disc that lies off the rational point is one where the parameter is
invertible. -/
theorem mem_basicOpen_X [LocallyOfFiniteType X.hom] (ht : IsUniformizerAt x t)
    (R : Type u) [CommRing R] [Algebra k R] (z : PrimeSpectrum R⟦X⟧)
    (hz : (discMapOver ht R ≫ fst X _).left z ≠ ratPointImage x) :
    z ∈ PrimeSpectrum.basicOpen (PowerSeries.X : R⟦X⟧) := by
  obtain ⟨A, _, _, w, e, t₀, -, -, he, hdisc, -, hzero⟩ := ht.exists_parameterChart
  have h : discMapOver ht R ≫ fst X _ =
      algHomEquivSpec ((expansionWith e R).comp Algebra.TensorProduct.includeRight) ≫ w := by
    refine (congrArg (· ≫ fst X _) (algHomEquivSpec_expansionWith_comp ht hdisc R).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) (algHomEquivSpec_comp _ _).symm)
  refine fun hX => hz ((congrArg (fun f => f.left z) h).trans ((hzero _).2 ?_))
  show expansionWith e R ((1 : R) ⊗ₜ[k] t₀) ∈ z.asIdeal
  rwa [expansionWith_one_tmul R he]

/-- **The punctured disc is the part of the disc off the rational point.** -/
theorem isPullback_puncturedDiscMapOver [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (ht : IsUniformizerAt x t) (R : CommAlgCat.{u} k) :
    IsPullback (puncturedDiscMapOver R ht) (puncturedDiscInclusion k R)
      (openInclusion (punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))))
      (discMapOver ht R) := by
  have : IsLocalization.Away (PowerSeries.X : R⟦X⟧) (LaurentSeries R) :=
    LaurentSeries.of_powerSeries_localization
  have : IsOpenImmersion (puncturedDiscInclusion k R).left :=
    IsOpenImmersion.of_isLocalization (PowerSeries.X : R⟦X⟧)
  have : IsOpenImmersion (openInclusion (punctureAt x
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))))).left :=
    inferInstanceAs (IsOpenImmersion (punctureAt x _).ι)
  refine (isPullback_of_preimage (puncturedDiscMapOver_comp ht R).symm fun z y hy => ?_).flip
  exact (PrimeSpectrum.localization_away_comap_range (LaurentSeries R) PowerSeries.X).ge
    (ht.mem_basicOpen_X R z fun h => y.2 ((congrArg (fst X _).left hy).trans h))

variable (x) in
/-- The points of the product over the rational point are those of the graph of the constant
point. -/
theorem fst_eq_iff_mem_range (R : Type u) [CommRing R] [Algebra k R]
    (y : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left) :
    (fst X ((Spec (.of R)).asOver (Spec (.of k)))).left y = ratPointImage x ↔
      y ∈ Set.range (lift (constantPoint x R) (𝟙 _)).left := by
  constructor
  · intro hy
    obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback
      ((isPullback_map_fst x ((Spec (.of R)).asOver (Spec (.of k)))).map (Over.forget _)) y
      (IsLocalRing.closedPoint k) hy
    refine ⟨(snd (Over.mk (𝟙 (Spec (.of k)))) ((Spec (.of R)).asOver (Spec (.of k)))).left q,
      Eq.trans (congrArg (fun f => f.left q) (?_ : snd _ _ ≫ lift (constantPoint x R) (𝟙 _) =
        lift (fst _ _ ≫ x) (snd _ _))) hq⟩
    rw [comp_lift, Category.comp_id]
    congr 1
    refine Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.left) ?_))
    exact (Over.w (snd (Over.mk (𝟙 _)) _)).trans
      ((Over.w (fst _ _)).symm.trans (Category.comp_id _))
  · rintro ⟨q, rfl⟩
    exact (congrArg (fun f => f.left q) (lift_fst (constantPoint x R) (𝟙 _))).trans
      (congrArg x.left (Subsingleton.elim (α := PrimeSpectrum k) _ _))

variable (x) in
/-- The part of the product off the rational point is the complement of the graph of the constant
point. -/
theorem punctureAt_eq_graphsComplementOpens [IsSeparated X.hom] (R : Type u) [CommRing R]
    [Algebra k R] : punctureAt x ((Spec (.of R)).asOver (Spec (.of k))) =
      graphsComplementOpens fun _ : PUnit.{u + 1} => constantPoint x R := by
  ext y
  refine (not_iff_not.2 (fst_eq_iff_mem_range x R y)).trans (Iff.trans ?_
    (mem_graphsComplementOpens (fun _ : PUnit.{u + 1} => constantPoint x R) y).symm)
  rw [forall_const, Over.lift_left]
  rfl

/-- **The part off a rational point and the disc at it have gluing charts.** -/
theorem hasGlueCharts_discMapOver [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (ht : IsUniformizerAt x t) (R : Type u) [CommRing R] [Algebra k R] :
    HasGlueCharts
      (openInclusion (punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))))
      (discMapOver ht R) := by
  let p : PUnit.{u + 1} → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X) := fun _ => constantPoint x R
  obtain ⟨e, -, he, -⟩ := exists_discEquiv ht (p := p) rfl
  have : IsOpenImmersion (𝟙 (X ⊗ (Spec (.of R)).asOver (Spec (.of k))) : X ⊗ _ ⟶ X ⊗ _).left := by
    rw [Over.id_left]
    infer_instance
  have : IsIso (algHomEquivSpec (k := k) e.toAlgHom) :=
    ⟨algHomEquivSpec e.symm.toAlgHom,
      (algHomEquivSpec_comp _ _).symm.trans
        ((congrArg algHomEquivSpec (AlgHom.ext e.apply_symm_apply)).trans algHomEquivSpec_id),
      (algHomEquivSpec_comp _ _).symm.trans
        ((congrArg algHomEquivSpec (AlgHom.ext e.symm_apply_apply)).trans algHomEquivSpec_id)⟩
  have h (O : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens)
      (hO : O = graphsComplementOpens p) : HasGlueCharts (openInclusion O) (discMapOver ht R) := by
    subst hO
    exact (hasGlueCharts_discι p).of_isPullback (c₀ := 𝟙 _) (pU := 𝟙 _)
      (pD := algHomEquivSpec e.toAlgHom)
      (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
      (IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩)
  exact h _ (punctureAt_eq_graphsComplementOpens x R)

end AlgebraicGeometry.IsUniformizerAt

end
