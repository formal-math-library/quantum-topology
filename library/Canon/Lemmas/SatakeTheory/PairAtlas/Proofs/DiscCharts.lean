import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.OffCharts

/-!
# The disc in a chart

A chart at a point of a curve contains the disc at the point, and the chart without the point
contains the punctured disc. So do the products with an affine scheme, and loops in the coordinate
on the chart without the point restrict to loops on the punctured disc.

## Main results

* `SatakeTheory.PointedCover.exists_discChart`
* `SatakeTheory.HeckeSlices.discChart_chartIncl`: the disc over an algebra.
* `SatakeTheory.PointedCover.exists_offLoop`, `SatakeTheory.PointedCover.exists_puncturedDisc`: loops in
  the coordinate.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry BunUnipotent BunUnipotent.Cospan
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace LaurentPolynomial

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Values at an invertible element. -/
theorem exists_algHom (i : A →ₐ[k] B) {b : B} (hb : IsUnit b) :
    ∃ φ : LaurentPolynomial A →ₐ[k] B, (∀ a, φ (C a) = i a) ∧ φ (T 1) = b :=
  ⟨⟨eval₂ i.toRingHom hb.unit, fun c ↦ (eval₂_C _ _ _).trans (i.commutes c)⟩,
    eval₂_C _ _, (eval₂_T _ _ 1).trans (by rw [zpow_one]; rfl)⟩

theorem algHom_ext_one {φ ψ : LaurentPolynomial A →ₐ[k] B} (h : ∀ a, φ (C a) = ψ (C a))
    (h' : φ (T 1) = ψ (T 1)) : φ = ψ := by
  refine AlgHom.coe_ringHom_injective (AddMonoidAlgebra.ringHom_ext' (RingHom.ext h) ?_)
  exact MonoidHom.ext_mint h'

end LaurentPolynomial

namespace SatakeTheory.HeckeSlices

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : specOver (.of k k) ⟶ X}

section Disc

variable {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {R A : CommAlgCat.{u} k}

omit [IsAlgClosed k] in
/-- The disc in an affine scheme, given by power series. -/
def seriesMap (d : R →ₐ[k] PowerSeries A) : discOver k A ⟶ affineBase R :=
  algHomEquivSpec d

variable (d : R →ₐ[k] PowerSeries k) (f : CommAlgCat.of k k →ₐ[k] A)

/-- The disc in a chart over an algebra. -/
def discChart : discOver k A ⟶ affineBase ((chartFunctor R).obj A) :=
  seriesMap (R := .of k (R ⊗[k] A)) (Algebra.TensorProduct.productMap
    ((PowerSeries.mapAlgHom f).comp d) (IsScalarTower.toAlgHom k A (PowerSeries A)))

omit [IsAlgClosed k] in
theorem discChart_left : discChart d f ≫ affineMap (chartLeft R A) =
    discOverMap (CommAlgCat.ofHom f) ≫ seriesMap (A := .of k k) d :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (Algebra.TensorProduct.productMap_left _ _)).trans (algHomEquivSpec_comp _ _))

variable {d} in
theorem discChart_chartIncl {j : affineBase R ⟶ X}
    (h : seriesMap (A := .of k k) d ≫ j = seriesDisc hV hs hx ≫ fst X _) :
    discChart d f ≫ chartIncl j A = seriesDisc hV hs (le_preimage_paramTuple hx f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, chartIncl_fst, ← Category.assoc, discChart_left, Category.assoc, h,
      ← Category.assoc, ← seriesDisc_comp hV hs hx (le_preimage_paramTuple hx f)
        (CommAlgCat.ofHom f) rfl, Category.assoc, whiskerLeft_fst]
    rfl
  · refine Eq.trans ?_ (pointCover_discι_snd _ _ _).symm
    rw [Category.assoc, chartIncl_snd]
    exact (algHomEquivSpec_comp _ _).symm.trans
      (congrArg algHomEquivSpec (Algebra.TensorProduct.productMap_right _ _))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The punctured disc in a smaller chart over an algebra. -/
theorem exists_puncturedChart {R' : CommAlgCat.{u} k} (r : R ⟶ R')
    {d' : R' →ₐ[k] LaurentSeries A} (h : d'.comp r.hom =
      (LaurentSeries.ofPowerSeriesAlgHom k A).comp ((PowerSeries.mapAlgHom f).comp d)) :
    ∃ p : R' ⊗[k] A →ₐ[k] LaurentSeries A,
      (algHomEquivSpec p : puncturedDiscOver k A ⟶ affineBase ((chartFunctor R').obj A)) ≫
        affineMap ((chartMap r).app A) = puncturedDiscInclusion k A ≫ discChart d f ∧
      (∀ a, p (1 ⊗ₜ a) = HahnSeries.C a) ∧ ∀ b, p (b ⊗ₜ 1) = d' b := by
  let o := LaurentSeries.ofPowerSeriesAlgHom k A
  let c := o.comp (IsScalarTower.toAlgHom k A (PowerSeries A))
  refine ⟨Algebra.TensorProduct.productMap d' c, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · refine (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec ?_).trans
      (algHomEquivSpec_comp _ _))
    refine AlgHom.ext fun z : R ⊗[k] A ↦ TensorProduct.induction_on z ?_ (fun b a ↦ ?_)
      fun z w hz hw ↦ ?_
    · rw [map_zero, map_zero]
    · exact (congrArg (· * c a) (AlgHom.congr_fun h b)).trans (map_mul o _ _).symm
    · rw [map_add, map_add, hz, hw]
  · exact (congrArg (· * c a) (map_one d')).trans
      ((one_mul _).trans (HahnSeries.ofPowerSeries_C a))
  · exact (congrArg (d' b * ·) (map_one c)).trans (mul_one _)

section Punctured

variable {d f} {R' : CommAlgCat.{u} k} {r : R ⟶ R'}
  {p : puncturedDiscOver k A ⟶ affineBase ((chartFunctor R').obj A)}
  (hp : p ≫ affineMap ((chartMap r).app A) = puncturedDiscInclusion k A ≫ discChart d f)

include hp

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem puncturedChart_comp {Z : Over (Spec (CommRingCat.of k))} (g : affineBase R ⟶ Z) :
    p ≫ affineMap (chartLeft R' A) ≫ affineMap r ≫ g = puncturedDiscInclusion k A ≫
      discOverMap (CommAlgCat.ofHom f) ≫ seriesMap (A := .of k k) d ≫ g := by
  rw [← affineMap_comp_assoc, ← chartLeft_chartMap, affineMap_comp_assoc, ← Category.assoc, hp,
    Category.assoc, ← Category.assoc (discChart d f), discChart_left, Category.assoc]

theorem puncturedChart_chartIncl {j : affineBase R ⟶ X}
    (h : seriesMap (A := .of k k) d ≫ j = seriesDisc hV hs hx ≫ fst X _) :
    p ≫ chartIncl (affineMap r ≫ j) A =
      puncturedDiscInclusion k A ≫ seriesDisc hV hs (le_preimage_paramTuple hx f) := by
  rw [← chartMap_chartIncl, ← Category.assoc, hp, Category.assoc, discChart_chartIncl f h]
  rfl

end Punctured

end Disc

end SatakeTheory.HeckeSlices

namespace SatakeTheory.PointedCover

open SatakeTheory.HeckeSlices

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : specOver (.of k k) ⟶ X} (D : PointedCover x)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The coordinate vanishes at the point. -/
theorem curveValue_coordinate : curveValue x D.le_preimage D.coordinate = 0 := by
  by_contra h
  have h₁ : IsUnit (x.left.appLE D.U₁ ⊤ D.le_preimage D.coordinate) :=
    (MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv).1 (Ne.isUnit h)
  have h₂ := Scheme.basicOpen_appLE x.left ⊤ D.U₁ D.le_preimage D.coordinate
  rw [Scheme.basicOpen_of_isUnit _ h₁, top_inf_eq] at h₂
  let p : Spec (.of k) := (⊥ : PrimeSpectrum k)
  exact (D.notMem_basicOpen_iff _ (D.le_preimage (Set.mem_univ p))).2 ⟨p, rfl⟩
    (h₂.le (Set.mem_univ p))

/-- The disc at the point lies in the second chart. -/
theorem exists_discChart : ∃ d : D.R₁ →ₐ[k] PowerSeries k, d D.coordinate = PowerSeries.X ∧
    algHomEquivSpec d ≫ chartι D.isAffineOpen₁ =
      seriesDisc D.isAffineOpen₁ D.isCoordinate D.le_preimage ≫ fst X _ := by
  let d : D.R₁ →ₐ[k] PowerSeries k :=
    { toRingHom := curveValue (discPoint D.le_preimage D.isAffineOpen₁ D.isCoordinate)
        (le_preimage_discPoint _ _ _)
      commutes' := curveValue_constants _ _ }
  refine ⟨d, ?_, ?_⟩
  · refine (curveValue_discPoint_coordinate D.le_preimage D.isAffineOpen₁ D.isCoordinate).trans ?_
    rw [curveValue_coordinate, map_zero, zero_add]
  · refine Eq.trans ?_ (pointCover_discι_fst D.le_preimage D.isAffineOpen₁ D.isCoordinate).symm
    exact Over.OverMorphism.ext (left_eq_curveValue _ _).symm

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The coordinate has an inverse off the point. -/
theorem exists_offPower {B : Type u} [CommRing B] [Algebra k B] (g : D.R₁ →ₐ[k] B)
    (hg : IsUnit (g D.coordinate)) :
    ∃ g' : chartAlg X.hom D.offChart →ₐ[k] B, g'.comp D.toOff.hom = g := by
  let _ : Algebra D.R₁ (chartAlg X.hom D.offChart) := D.toOff.hom.toAlgebra
  have : IsLocalization.Away (R := D.R₁) D.coordinate (chartAlg X.hom D.offChart) :=
    D.isAffineOpen₁.isLocalization_of_eq_basicOpen D.coordinate
      (homOfLE (X.left.basicOpen_le _)) rfl
  have h (a) : IsLocalization.Away.lift (R := D.R₁) D.coordinate (g := g.toRingHom) hg
      (D.toOff.hom a) = g a := IsLocalization.Away.lift_eq _ hg a
  exact ⟨{ toRingHom := IsLocalization.Away.lift (R := D.R₁) D.coordinate (g := g.toRingHom) hg
           commutes' := fun c ↦ by
             rw [← D.toOff.hom.commutes]
             exact (h _).trans (g.commutes c) }, AlgHom.ext h⟩

variable {D} {A : CommAlgCat.{u} k}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Loops in the coordinate extend to the second chart without the point. -/
theorem exists_offLoop {φ : LaurentPolynomial A →ₐ[k] D.R ⊗[k] A}
    (hφ : ∀ a, φ (LaurentPolynomial.C a) = 1 ⊗ₜ a)
    (hφT : φ (LaurentPolynomial.T 1) = D.a₁ D.coordinate ⊗ₜ 1) :
    ∃ φ' : LaurentPolynomial A →ₐ[k] chartAlg X.hom D.offChart ⊗[k] A,
      (∀ a, φ' (LaurentPolynomial.C a) = 1 ⊗ₜ a) ∧
      φ' (LaurentPolynomial.T 1) = D.toOff D.coordinate ⊗ₜ 1 ∧
      ((chartMap D.offRes).app A).hom.comp φ' = φ := by
  have hu : IsUnit (D.toOff D.coordinate ⊗ₜ 1 : chartAlg X.hom D.offChart ⊗[k] A) :=
    (X.left.toRingedSpace.isUnit_res_basicOpen D.coordinate).map
      (Algebra.TensorProduct.includeLeft : chartAlg X.hom D.offChart →ₐ[k] _ ⊗[k] A)
  obtain ⟨φ', hφ', hφT'⟩ := LaurentPolynomial.exists_algHom (Algebra.TensorProduct.includeRight :
    A →ₐ[k] chartAlg X.hom D.offChart ⊗[k] A) hu
  refine ⟨φ', hφ', hφT', LaurentPolynomial.algHom_ext_one (fun a ↦ ?_) ?_⟩
  · refine (congrArg ((chartMap D.offRes).app A).hom (hφ' a)).trans (Eq.trans ?_ (hφ a).symm)
    exact congrArg (· ⊗ₜ a) (map_one D.offRes.hom)
  · refine (congrArg ((chartMap D.offRes).app A).hom hφT').trans (Eq.trans ?_ hφT.symm)
    exact congrArg (· ⊗ₜ 1) (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom D.toOff_offRes) _)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The punctured disc in the second chart without the point, with the loops in the coordinate. -/
theorem exists_puncturedDisc {d : D.R₁ →ₐ[k] PowerSeries k} (hd : d D.coordinate = PowerSeries.X)
    (f : CommAlgCat.of k k →ₐ[k] A)
    {φ : LaurentPolynomial A →ₐ[k] chartAlg X.hom D.offChart ⊗[k] A}
    (hφ : ∀ a, φ (LaurentPolynomial.C a) = 1 ⊗ₜ a)
    (hφT : φ (LaurentPolynomial.T 1) = D.toOff D.coordinate ⊗ₜ 1)
    {ψ : LaurentPolynomial A →ₐ[k] LaurentSeries A}
    (hψ : ∀ a, ψ (LaurentPolynomial.C a) = HahnSeries.C a)
    (hψT : ψ (LaurentPolynomial.T 1) = HahnSeries.single 1 1) :
    ∃ p : chartAlg X.hom D.offChart ⊗[k] A →ₐ[k] LaurentSeries A, p.comp φ = ψ ∧
      (algHomEquivSpec p : puncturedDiscOver k A ⟶ affineBase ((chartFunctor _).obj A)) ≫
        affineMap ((chartMap D.toOff).app A) = puncturedDiscInclusion k A ≫ discChart d f := by
  let o := LaurentSeries.ofPowerSeriesAlgHom k A
  have hdT : o (PowerSeries.mapAlgHom f (d D.coordinate)) = HahnSeries.single 1 1 := by
    rw [hd]
    exact (congrArg o (PowerSeries.map_X f.toRingHom)).trans HahnSeries.ofPowerSeries_X
  obtain ⟨d', hd'⟩ := D.exists_offPower (o.comp ((PowerSeries.mapAlgHom f).comp d))
    (IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1) ((congrArg (· * _) hdT).trans
      (by simp [HahnSeries.single_mul_single])))
  obtain ⟨p, hp, hpC, hpT⟩ := exists_puncturedChart d f D.toOff hd'
  exact ⟨p, LaurentPolynomial.algHom_ext_one
    (fun a ↦ (congrArg p (hφ a)).trans ((hpC a).trans (hψ a).symm))
    ((congrArg p hφT).trans ((hpT _).trans ((AlgHom.congr_fun hd' _).trans (hdT.trans hψT.symm)))),
    hp⟩

end SatakeTheory.PointedCover

end
