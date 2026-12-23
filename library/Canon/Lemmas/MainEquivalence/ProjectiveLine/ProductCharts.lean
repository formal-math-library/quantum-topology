import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.ChartValues
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LaurentPair

/-!
# Charts of the product of an affine scheme with the projective line

The product of `Spec B` with the projective line is covered by two open parts `Spec B[X]`. Their
intersection is the spectrum of the Laurent polynomials.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.spec`: the spectrum of an algebra.
* `SatakeTheory.CoarseFunctor.Joint.productChart`: the charts of the product.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.productChart_comp`: the projection to the spectrum.
* `SatakeTheory.CoarseFunctor.Joint.mem_range_productChart`: the charts cover the product.
* `SatakeTheory.CoarseFunctor.Joint.isPullback_specMap_productChart`: their intersection.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial DerivedGeometry
open LanglandsStatement LanglandsStatement.ProjectiveLine

/-- Polynomials over an algebra are a base change of polynomials over the ring. -/
theorem Polynomial.isPushout_eval₂Hom (k B : Type u) [CommRing k] [CommRing B] [Algebra k B] :
    IsPushout (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)))
      (CommRingCat.ofHom (algebraMap k B))
      (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k B[X]) fun _ => X))
      (CommRingCat.ofHom C) := by
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext fun a => ?_)⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s =>
    CommRingCat.ofHom (eval₂RingHom s.inr.hom (s.inl.hom (MvPolynomial.X 0)))) (fun s => ?_)
      (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · exact MvPolynomial.eval₂Hom_C _ _ a
  · refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_)
    · simpa using (congrArg (fun f => f.hom a) s.condition).symm
    · simp [Subsingleton.elim j 0]
  · exact CommRingCat.hom_ext (RingHom.ext fun b => eval₂_C _ _)
  · refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun b => ?_) ?_)
    · simp [← h₂]
    · simp [← h₁]

/-- **The two coordinates** of a point of the projective line are inverse to each other. -/
theorem LanglandsStatement.ProjectiveLine.chartPointOf_comp_chartIncl {k : Type u} [CommRing k]
    {R : CommAlgCat.{u} k} {x y : R} (h : x * y = 1) :
    chartPointOf x ≫ chartIncl k 0 = chartPointOf y ≫ chartIncl k 1 := by
  obtain ⟨p, hp, -⟩ := existsUnique_overlapPoint (IsUnit.of_mul_eq_one y h)
  have h₁ : (p ≫ pullback.fst _ _) ≫ chartIncl k 0 = (p ≫ pullback.snd _ _) ≫ chartIncl k 1 := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h₂ := chartCoordinateAt_mul_eq_one _ _ h₁
  rw [← chartPointOf_chartCoordinateAt (p ≫ pullback.fst _ _),
    ← chartPointOf_chartCoordinateAt (p ≫ pullback.snd _ _), hp] at h₁
  rw [hp] at h₂
  rwa [← left_inv_eq_right_inv ((mul_comm _ _).trans h₂) h]

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

variable (k B) in
/-- The spectrum of an algebra, as a scheme over the field. -/
abbrev spec : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B))

section

variable {C : Type u} [CommRing C] [Algebra k C]

/-- The map of spectra of a homomorphism of algebras. -/
abbrev specMap (f : B →ₐ[k] C) : spec k C ⟶ spec k B :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op

/-- The map of spectra of a composite. -/
theorem specMap_comp {C' : Type u} [CommRing C'] [Algebra k C'] (g : C →ₐ[k] C')
    (f : B →ₐ[k] C) : specMap g ≫ specMap f = specMap (g.comp f) := by
  rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]

/-- Different homomorphisms have different maps of spectra. -/
theorem specMap_injective :
    Function.Injective (specMap : (B →ₐ[k] C) → (spec k C ⟶ spec k B)) := fun f g h => by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  exact congrArg CommAlgCat.Hom.hom
    (Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective h))

/-- Maps of spectra come from homomorphisms. -/
theorem exists_specMap (f : spec k C ⟶ spec k B) : ∃ g : B →ₐ[k] C, specMap g = f := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  obtain ⟨g, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective f
  exact ⟨g.unop.hom, rfl⟩

/-- The coordinate of the image of a point of the affine line. -/
theorem specMap_comp_chartPointOf (f : B →ₐ[k] C) (x : B) :
    specMap f ≫ chartPointOf (R := CommAlgCat.of k B) x =
      chartPointOf (R := CommAlgCat.of k C) (f x) := by
  rw [← chartPointOf_chartCoordinateAt (specMap f ≫ _)]
  exact congrArg chartPointOf ((chartCoordinateAt_map (CommAlgCat.ofHom f) _).trans
    (congrArg f (chartCoordinateAt_chartPointOf _)))

end

variable (k B)

/-- The coordinate of the line over an algebra. -/
abbrev lineCoordinate : spec k B[X] ⟶ chartLine k :=
  chartPointOf (R := CommAlgCat.of k B[X]) X

/-- The line over an algebra is the product with the affine line. -/
theorem isPullback_lineCoordinate : IsPullback (lineCoordinate k B) (specMap CAlgHom)
    (Over.mkIdTerminal.from (chartLine k)) (Over.mkIdTerminal.from (spec k B)) := by
  refine IsPullback.of_map (Over.forget _) (Over.mkIdTerminal.hom_ext _ _) ?_
  have h (Y : Over (Spec (CommRingCat.of k))) :
      (Over.forget _).map (Over.mkIdTerminal.from Y) = Y.hom :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from Y))
  rw [h, h]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_eval₂Hom k B)

/-- The product of the spectrum of an algebra with the projective line. -/
abbrev lineProduct : Over (Spec (CommRingCat.of k)) :=
  Over.mk (pullback.fst (spec k B).hom (projectiveLine k).hom ≫ (spec k B).hom)

/-- The projection to the projective line. -/
abbrev lineProjection : lineProduct k B ⟶ projectiveLine k :=
  Over.homMk (pullback.snd _ _) pullback.condition.symm

variable {k} in
/-- The product of two schemes. -/
theorem isPullback_product (Y Q : Over (Spec (CommRingCat.of k))) :
    IsPullback (Over.homMk (pullback.snd Y.hom Q.hom) pullback.condition.symm :
        Over.mk (pullback.fst Y.hom Q.hom ≫ Y.hom) ⟶ Q)
      (productProjection Y Q.hom) (Over.mkIdTerminal.from Q) (Over.mkIdTerminal.from Y) := by
  convert! isPullback_productProjection Y Q.hom using 1 <;> exact Over.mkIdTerminal.hom_ext _ _

/-- **The charts** `Spec B[X]` of the product with the projective line. -/
def productChart (l : Fin 2) : spec k B[X] ⟶ lineProduct k B :=
  (isPullback_product (spec k B) (projectiveLine k)).lift (lineCoordinate k B ≫ chartIncl k l)
    (specMap CAlgHom) (Over.mkIdTerminal.hom_ext _ _)

/-- **The projection to the base** on a chart. -/
theorem productChart_comp (l : Fin 2) :
    productChart k B l ≫ productProjection (spec k B) (projectiveLine k).hom = specMap CAlgHom :=
  IsPullback.lift_snd _ _ _ _

/-- The charts of the product lie over those of the projective line. -/
theorem isPullback_productChart (l : Fin 2) : IsPullback (lineCoordinate k B) (productChart k B l)
    (chartIncl k l) (lineProjection k B) := by
  refine IsPullback.of_bot ?_ (IsPullback.lift_fst _ _ _ _).symm
    (isPullback_product (spec k B) (projectiveLine k))
  rw [productChart_comp]
  convert! isPullback_lineCoordinate k B using 1
  exact Over.mkIdTerminal.hom_ext _ _

instance (l : Fin 2) : IsOpenImmersion (productChart k B l).left :=
  MorphismProperty.of_isPullback ((isPullback_productChart k B l).map (Over.forget _))
    (isOpenImmersion_chartIncl k l)

/-- The part of the product that a chart covers. -/
theorem range_productChart (l : Fin 2) : Set.range (productChart k B l).left =
    (lineProjection k B).left ⁻¹' Set.range (chartIncl k l).left := by
  have h := (isPullback_productChart k B l).map (Over.forget _)
  change Set.range ((Over.forget _).map (productChart k B l)) = _
  rw [← h.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ]
  exact Scheme.Pullback.range_snd _ _

/-- **The two charts cover the product.** -/
theorem mem_range_productChart (x : (lineProduct k B).left) :
    x ∈ Set.range (productChart k B 0).left ∨ x ∈ Set.range (productChart k B 1).left := by
  rw [range_productChart, range_productChart]
  exact (range_chartIncl_union k).ge trivial

variable {k B} {C : Type u} [CommRing C] [Algebra k C] {f₀ f₁ : B[X] →ₐ[k] C}

/-- **The intersection of the two charts.** -/
theorem isPullback_specMap_productChart (h : IsLaurentPair f₀ f₁) :
    IsPullback (specMap f₀) (specMap f₁) (productChart k B 0) (productChart k B 1) := by
  have sq : specMap f₀ ≫ productChart k B 0 = specMap f₁ ≫ productChart k B 1 := by
    refine (isPullback_product (spec k B) (projectiveLine k)).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) (isPullback_productChart k B 0).w.symm).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (isPullback_productChart k B 1).w))
      rw [← Category.assoc, ← Category.assoc, specMap_comp_chartPointOf, specMap_comp_chartPointOf]
      exact chartPointOf_comp_chartIncl h.apply_X
    · rw [Category.assoc, Category.assoc, productChart_comp, productChart_comp, specMap_comp,
        specMap_comp]
      exact congrArg specMap (AlgHom.ext h.apply_C)
  let := f₀.toRingHom.toAlgebra
  have := h.away₀
  have : IsOpenImmersion (specMap f₀).left := IsOpenImmersion.of_isLocalization (S := C) (X : B[X])
  refine IsPullback.of_map (Over.forget _) sq (IsOpenImmersion.isPullback (specMap f₁).left
    (specMap f₀).left (productChart k B 1).left (productChart k B 0).left
      (congrArg (Over.forget _).map sq) (TopologicalSpace.Opens.ext ?_)).flip
  refine Eq.trans ?_ (PrimeSpectrum.localization_away_comap_range C (X : B[X])).symm
  refine Set.ext fun (x : PrimeSpectrum B[X]) => ?_
  change (productChart k B 0).left x ∈ Set.range (productChart k B 1).left ↔ X ∉ x.asIdeal
  have h' : (lineProjection k B).left ((productChart k B 0).left x) =
      (chartIncl k 0).left ((lineCoordinate k B).left x) :=
    congrArg (fun f : spec k B[X] ⟶ projectiveLine k => f.left x)
      (isPullback_productChart k B 0).w.symm
  rw [range_productChart, Set.mem_preimage, h']
  exact (chart_zero_mem_opensRange_one_iff k _).trans (not_congr (iff_of_eq
    (congrArg (· ∈ x.asIdeal) (MvPolynomial.eval₂Hom_X' (algebraMap k B[X]) (fun _ => X) 0))))

end SatakeTheory.CoarseFunctor.Joint

end
