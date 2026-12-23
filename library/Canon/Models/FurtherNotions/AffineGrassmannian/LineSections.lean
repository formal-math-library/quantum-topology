import Canon.ClassicalLanglands.FormalDiscAtPoint.Sanity
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.AdditiveSections
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Functions on the affine line without the origin

The coordinate `x` of the affine line over a field is a section of `𝔾_m` away from the origin, and
for `r` in an algebra `R` the function `r / x` is a section of `𝔾_a` away from the origin, with
parameters in `R`.  On the punctured disc at the origin they are the series `t` and `r t⁻¹`.

## Main definitions

* `AlgebraicGeometry.AffineGrassmannianTests.coordinate`: the coordinate as a map to `𝔾_m`.
* `AlgebraicGeometry.AffineGrassmannianTests.polar`: the function `r / x` as a map to `𝔾_a`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HopfAlgebra
open scoped LaurentPolynomial TensorProduct PowerSeries

namespace AlgebraicGeometry.AffineGrassmannianTests

open FormalDiscAtPointTests

variable (k : Type u) [Field k]

instance : IsSeparated (line k).hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))))

/-- The inclusion of `𝔾_m` in the affine line. -/
def gmToLine : Spec (CommRingCat.of k[T;T⁻¹]) ⟶ (line k).left :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) k[T;T⁻¹]))

instance : IsOpenImmersion (gmToLine k) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial k)

/-- The complement of `0 × S` maps into `𝔾_m` by the coordinate. -/
theorem range_coordinate_subset (S : Over (Spec (CommRingCat.of k))) :
    Set.range ((punctureAt (point k 0) S).ι ≫ (fst (line k) S).left) ⊆
      Set.range (gmToLine k) := by
  rintro _ ⟨q, rfl⟩
  have hq : (fst (line k) S).left ((punctureAt (point k 0) S).ι q) ≠
      ratPointImage (point k 0) :=
    (mem_punctureAt_iff (x := point k 0) S _).1 q.2
  change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial k) k[T;T⁻¹]))
  rw [PrimeSpectrum.localization_away_comap_range k[T;T⁻¹] (Polynomial.X : Polynomial k)]
  intro hX
  refine hq (PrimeSpectrum.ext ?_)
  have h0 := asIdeal_point k (0 : k)
  rw [map_zero, sub_zero] at h0
  have hmax : (Ideal.span {(Polynomial.X : Polynomial k)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact ((hmax.eq_of_le (Ideal.IsPrime.ne_top (PrimeSpectrum.isPrime _))
    ((Ideal.span_singleton_le_iff_mem _).2 hX)).symm).trans h0.symm

/-- The coordinate on the affine line without `0`, as a map of schemes to `𝔾_m`. -/
def coordinateMap (S : Over (Spec (CommRingCat.of k))) :
    (punctureAt (point k 0) S).toScheme ⟶ Spec (CommRingCat.of k[T;T⁻¹]) :=
  IsOpenImmersion.lift (gmToLine k)
    ((punctureAt (point k 0) S).ι ≫ (fst (line k) S).left) (range_coordinate_subset k S)

theorem coordinateMap_fac (S : Over (Spec (CommRingCat.of k))) :
    coordinateMap k S ≫ gmToLine k = (punctureAt (point k 0) S).ι ≫ (fst (line k) S).left :=
  IsOpenImmersion.lift_fac _ _ _

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The affine line without `0`, with parameters in `R`. -/
abbrev puncturedLine : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((punctureAt (point k 0) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι ≫
    (line k ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom)

/-- The coordinate on the affine line without `0`, as a map to `𝔾_m`. -/
def coordinate :
    puncturedLine k R ⟶ (Spec (CommRingCat.of k[T;T⁻¹])).asOver (Spec (CommRingCat.of k)) :=
  Over.homMk (coordinateMap k _) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = _
    rw [show CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) = CommRingCat.ofHom Polynomial.C ≫
        CommRingCat.ofHom (algebraMap (Polynomial k) k[T;T⁻¹]) from CommRingCat.hom_ext
          (RingHom.ext fun c => (Polynomial.toLaurent_C c).symm), Spec.map_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (line k).hom)
      (coordinateMap_fac k _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Over.w (fst (line k) _))))))

section Disc

variable {k} {s : (line k).left.presheaf.stalk (ratPointImage (point k 0))}
  (hs : IsUniformizerAt (point k 0) s)

/-- The value of the coordinate on the disc at `0` given by a uniformiser `s`: its expansion in
powers of `s`. -/
def coordinateSeries : LaurentSeries R :=
  HahnSeries.ofPowerSeries ℤ R (PowerSeries.map (algebraMap k R)
    (hs.expansion (germAt k 0 Polynomial.X)))

variable (k) in
/-- In powers of the coordinate itself the expansion is the variable. -/
theorem coordinateSeries_line :
    coordinateSeries R (isUniformizerAt_line k 0) = HahnSeries.single 1 1 := by
  rw [coordinateSeries, show germAt k 0 Polynomial.X = germAt k 0 (Polynomial.X - Polynomial.C 0) by
    rw [map_zero, sub_zero], (isUniformizerAt_line k 0).expansion_self, PowerSeries.map_X,
    HahnSeries.ofPowerSeries_X]

/-- On the punctured disc at `0` the coordinate is its expansion. -/
theorem puncturedDiscMapOver_coordinate (f : k[T;T⁻¹] →ₐ[k] LaurentSeries R)
    (hf : f (LaurentPolynomial.T 1) = coordinateSeries R hs) :
    puncturedDiscMapOver R hs ≫ coordinate k R = algHomEquivSpec f := by
  refine Over.OverMorphism.ext ((cancel_mono (gmToLine k)).1 ?_)
  change ((puncturedDiscMapOver R hs).left ≫ coordinateMap k _) ≫ gmToLine k = _
  rw [Category.assoc, coordinateMap_fac, ← Category.assoc, puncturedDiscMapOver_ι hs R]
  change (puncturedDiscInclusion k R).left ≫
    ((discMapOver hs R).left ≫ (fst (line k) _).left) = _
  rw [← Over.comp_left, discMapOver_fst]
  have h : (discMap hs).left = Spec.map (CommRingCat.ofHom (hs.expansion.comp (germAt k 0))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact congrArg (_ ≫ ·)
      (Spec.fromSpecStalk_eq' (CommRingCat.of (Polynomial k)) (ratPointImage (point k 0)))
  rw [h]
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  simp only [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · have hc : hs.expansion (germAt k 0 (Polynomial.C c)) = PowerSeries.C c := by
      have h := hs.constantsToStalk_comp_expansion
      rw [constantsToStalk_line] at h
      exact congrArg (fun φ => φ.hom c) h
    suffices LaurentSeries.ofPowerSeriesAlgHom k R (PowerSeries.C (algebraMap k R c)) =
      f (LaurentPolynomial.C c) by simpa [hc]
    rw [← PowerSeries.algebraMap_apply]
    exact ((LaurentSeries.ofPowerSeriesAlgHom k R).commutes c).trans (f.commutes c).symm
  · suffices LaurentSeries.ofPowerSeriesAlgHom k R (PowerSeries.map (algebraMap k R)
      (hs.expansion (germAt k 0 Polynomial.X))) = f (LaurentPolynomial.T 1) by simpa
    exact hf.symm

end Disc

/-- The function `r / x` on the affine line without `0`, with parameters in `R`, as a map to
`𝔾_a`. -/
def polar (r : R) : puncturedLine k R ⟶
    (Spec (CommRingCat.of (SymmetricAlgebra k k))).asOver (Spec (CommRingCat.of k)) :=
  lift (coordinate k R) (Over.homMk (punctureAt (point k 0) _).ι ≫ snd (line k) _) ≫
    (specTensorIso k[T;T⁻¹] R).inv ≫
      algHomEquivSpec (gaHom k (LaurentPolynomial.T (-1) ⊗ₜ[k] r))

variable {k} {s : (line k).left.presheaf.stalk (ratPointImage (point k 0))}
  (hs : IsUniformizerAt (point k 0) s)

/-- On the punctured disc at `0` the function `r / x` is the quotient by the expansion of `x`. -/
theorem puncturedDiscMapOver_polar (t : (LaurentSeries R)ˣ) (ht : t = coordinateSeries R hs)
    (r : R) : puncturedDiscMapOver R hs ≫ polar k R r =
      algHomEquivSpec (gaHom k (t.inv * HahnSeries.C r)) := by
  let f : k[T;T⁻¹] →ₐ[k] LaurentSeries R :=
    AddMonoidAlgebra.lift k _ ℤ ((Units.coeHom _).comp (zpowersHom _ t))
  have hf (n : ℤ) : f (LaurentPolynomial.T n) = (t ^ n : (LaurentSeries R)ˣ) := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
    simp
  let g : R →ₐ[k] LaurentSeries R := (LaurentSeries.ofPowerSeriesAlgHom k R).comp
    (IsScalarTower.toAlgHom k R R⟦X⟧)
  have h₁ := puncturedDiscMapOver_coordinate R hs f (by rw [hf, zpow_one, ht])
  have h₂ : puncturedDiscMapOver R hs ≫ Over.homMk (punctureAt (point k 0) _).ι ≫
      snd (line k) _ = algHomEquivSpec g := by
    refine Over.OverMorphism.ext ?_
    change (puncturedDiscMapOver R hs).left ≫
      (punctureAt (point k 0) _).ι ≫ (snd (line k) _).left = _
    rw [← Category.assoc, puncturedDiscMapOver_ι hs R]
    change (puncturedDiscInclusion k R).left ≫
      ((discMapOver hs R).left ≫ (snd (line k) _).left) = _
    rw [← Over.comp_left, discMapOver_snd]
    exact (Spec.map_comp _ _).symm
  rw [polar, ← Category.assoc, comp_lift, h₁, h₂]
  refine (lift_comp_gaHom f g _ r).trans ?_
  rw [hf, zpow_neg_one, show g r = HahnSeries.C r from HahnSeries.ofPowerSeries_C r]
  rfl

end AlgebraicGeometry.AffineGrassmannianTests
