import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.NaturalMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSign
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.EulerVectors

/-!
# Translations of a product with the multiplicative group

The multiplicative group acts on a chart, and one of its elements `ζ` acts as an element of the
centre.  Then there is a translation of the product of the chart with the group by `ζ`.  On the
modules of crystals it multiplies the vectors of a weight by a power of `ζ` and a common function.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.Scaling.exists_translation`: the translation.
* `SatakeTheory.CoarseFunctor.Joint.crystalCohomology`: the cohomology modules of crystals on charts.
* `SatakeTheory.CoarseFunctor.Joint.exists_translation_eq_smul`,
  `SatakeTheory.CoarseFunctor.Joint.exists_units`: translations on the modules.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped LaurentPolynomial
open SmoothCrystals (inverseImage inverseImageUnit functionsModule)

/-- **Translations of the product** of a point with the multiplicative group by a scalar `ζ` that
acts as an element of the centre. -/
theorem DerivedGeometry.ClassicalPrestack.Scaling.exists_translation {k : Type u} [Field k]
    {X : ClassicalPrestack k} {w w' : X.obj} (s : Scaling w) {β : X.baseCenter} {ζ : kˣ}
    (hζ : ∀ ⦃y : X.obj⦄ (f : w ⟶ y),
      s.smul (Units.map (algebraMap k (X.p.obj y)) ζ) f = β.1.app w ≫ f)
    {j a : w ⟶ w'} {E : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w'}
    (hj : ∀ r, E (.C r) = (X.p.map j).hom r) {t : (X.p.obj w')ˣ} (ht : ↑t = E (.T 1))
    (ha : a = s.smul t j) :
    ∃ τ : w' ⟶ w', Function.Bijective (X.p.map τ).hom ∧ j ≫ τ = j ∧ a ≫ τ = β.1.app w ≫ a ∧
      ∀ n : ℤ, (X.p.map τ).hom (E (.T n)) = (↑(ζ ^ n) : k) • E (.T n) := by
  obtain ⟨σ, hσ, hσT⟩ := LaurentPolynomial.exists_algEquiv_smul E ζ
  obtain ⟨τ, hτ, hjτ⟩ := X.exists_factor j j (CommAlgCat.ofHom σ.toAlgHom) (by
    ext r
    exact (hj r).symm.trans ((hσ r).symm.trans (congrArg σ (hj r))))
  have hτ' (r) : (X.p.map τ).hom r = σ r := by
    rw [hτ]
    rfl
  refine ⟨τ, ?_, hjτ, ?_, fun n => (hτ' _).trans (hσT n)⟩
  · rw [show ⇑(X.p.map τ).hom = σ from funext hτ']
    exact σ.bijective
  · rw [← hζ, ha, s.smul_comp, hjτ, ← s.mul_smul]
    refine congrArg (s.smul · j) (Units.ext ?_)
    rw [Units.coe_map, Units.val_mul]
    change (X.p.map τ).hom ↑t = _
    rw [hτ', ht, hσT, zpow_one, Algebra.smul_def]
    rfl

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The cohomology modules of crystals on the chart of a point. -/
abbrev crystalCohomology (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ) :
    ChartCrystal w ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
  chartOperators w ⋙ DerivedCategory.homologyFunctor _ i

/-- Along smooth maps of points they are inverse images. -/
theorem nonempty_crystalCohomology_iso {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] (g : w ⟶ w') (hg : (X.p.map g).hom.toRingHom.Smooth) (i : ℤ) :
    letI := (X.p.map g).hom.toRingHom.toAlgebra
    haveI : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    Nonempty (crystalCohomology w i ⋙ inverseImage k (X.p.obj w) (X.p.obj w') ≅
      chartPull g ⋙ crystalCohomology w' i) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hg
  have : Module.Flat (X.p.obj w) (X.p.obj w') := inferInstance
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := X.p.obj w) (S := X.p.obj w')
  obtain ⟨e⟩ := nonempty_chartPull_iso g
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback (X.p.map g).hom)
  let H := DerivedCategory.homologyFunctor
    (ModuleCat.{u} (differentialOperators k (X.p.obj w'))) i
  exact ⟨Functor.isoWhiskerLeft (chartOperators w)
    (((inverseImage k (X.p.obj w) (X.p.obj w')).mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerRight d.symm H) ≪≫ Functor.isoWhiskerRight e H⟩

/-- Along an isomorphism of points the modules of crystals have the same elements. -/
theorem exists_maps_of_bijective {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] {g : w ⟶ w'} (hg : Function.Bijective (X.p.map g).hom) (i : ℤ) :
    ∃ t : ∀ N : ChartCrystal w, (crystalCohomology w i).obj N →+
        (crystalCohomology w' i).obj ((chartPull g).obj N),
      (∀ {N N' : ChartCrystal w} (f : N ⟶ N') (x : (crystalCohomology w i).obj N),
        t N' ((crystalCohomology w i).map f x) =
          (crystalCohomology w' i).map ((chartPull g).map f) (t N x)) ∧
      (∀ (N : ChartCrystal w) (r : X.p.obj w) (x : (crystalCohomology w i).obj N),
        t N (r • x) = (X.p.map g).hom r • t N x) ∧
      ∀ N, Function.Injective (t N) := by
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  have h : (X.p.map g).hom.toRingHom.Smooth := .of_bijective hg
  refine (nonempty_crystalCohomology_iso g h i).elim fun e => ?_
  let b : Module.Basis Unit (X.p.obj w) (X.p.obj w') := (Module.Basis.singleton Unit _).map
    (LinearEquiv.ofBijective (Algebra.linearMap (X.p.obj w) (X.p.obj w')) hg)
  refine ⟨fun N => (e.hom.app N).hom.toAddMonoidHom.comp (inverseImageUnit (X.p.obj w') _),
    fun {N N'} f x => ConcreteCategory.congr_hom (e.hom.naturality f)
      (inverseImageUnit (X.p.obj w') ((crystalCohomology w i).obj N) x), fun N r x => ?_,
    fun N => SmoothCrystals.injective_inverseImageUnit (e.app N) b⟩
  exact (congrArg (e.hom.app N).hom (SmoothCrystals.inverseImageUnit_smul _ r x)).trans
    ((e.hom.app N).hom.map_smul (mulOperator ((X.p.map g).hom r)) _)

section Translation

variable {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')] {g : w ⟶ w'}
  {E : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w'} (hE : ∀ r, E (.C r) = (X.p.map g).hom r) (i : ℤ)
  {τ : w' ⟶ w'} {t : ∀ N : ChartCrystal w', (crystalCohomology w' i).obj N →+
    (crystalCohomology w' i).obj ((chartPull τ).obj N)}
  (ht : ∀ {N N' : ChartCrystal w'} (f : N ⟶ N') (x : (crystalCohomology w' i).obj N),
    t N' ((crystalCohomology w' i).map f x) =
      (crystalCohomology w' i).map ((chartPull τ).map f) (t N x))
  (hts : ∀ (N : ChartCrystal w') (r : X.p.obj w') (x : (crystalCohomology w' i).obj N),
    t N (r • x) = (X.p.map τ).hom r • t N x)

include hE ht hts

/-- **Translations** of a product with the multiplicative group multiply the vectors of a weight by
a power and a common function. -/
theorem exists_translation_eq_smul (h : g ≫ τ = g) {ζ : kˣ}
    (hζ : ∀ n : ℤ, (X.p.map τ).hom (E (.T n)) = (↑(ζ ^ n) : k) • E (.T n))
    {θ : differentialOperators k (X.p.obj w')} (hθ : ∀ r, θ.1 ((X.p.map g).hom r) = 0)
    (hθT : ∀ (n : ℤ) s, θ.1 (E (.T n) * s) = E (.T n) * (n • s + θ.1 s)) :
    ∃ s : X.p.obj w', ∀ {M : ChartCrystal w} {N : ChartCrystal w'} (_ : (chartPull g).obj M = N)
      (hT : (chartPull τ).obj N = N) {n : ℤ} {z : (crystalCohomology w' i).obj N}, θ • z = n • z →
        (crystalCohomology w' i).map (eqToHom hT) (t N z) =
          algebraMap k (X.p.obj w') ↑(ζ ^ n) • s • z := by
  have hg := LaurentPolynomial.smooth_of_algEquiv hE
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  refine (nonempty_crystalCohomology_iso g hg i).elim fun e => ?_
  have hb1 : ∃ b : Module.Basis ℤ (X.p.obj w) (X.p.obj w'), ∀ n, b n = E (.T n) :=
    LaurentPolynomial.exists_basis hE
  refine hb1.elim fun b hb => ?_
  have h1 : chartPull g = chartPull g ⋙ chartPull τ :=
    (congrArg chartPull h.symm).trans (chartPull_chartPull g τ).symm
  have h2 (r) : (X.p.map τ).hom ((X.p.map g).hom r) = (X.p.map g).hom r :=
    (congrArg (fun f => f.hom r) (X.p.map_comp g τ)).symm.trans
      (congrArg (fun f => (X.p.map f).hom r) h)
  have h3 (n : ℤ) : (X.p.map τ).hom (b n) = algebraMap k (X.p.obj w') ↑(ζ ^ n) * b n := by
    rw [hb, hζ, Algebra.smul_def]
  exact SmoothCrystals.exists_translation_eq_smul (O := chartOperators w) (i := i)
    (H := crystalCohomology w' i) (G := chartPull g) (T := chartPull τ) e b
    (fun m n => by rw [hb, hb, hb, LaurentPolynomial.T_add, map_mul])
    ((hb 0).trans (by rw [LaurentPolynomial.T_zero, map_one])) h1 (t := t) ht
    (fun N r x => (hts N _ x).trans (congrArg (· • t N x) (h2 r)))
    (fun N n x => (hts N _ x).trans ((congrArg (· • t N x) (h3 n)).trans (mul_smul _ _ _))) hθ
    fun n s => by rw [hb]; exact hθT n s

/-- **The units of the modules of crystals** along a projection of a product with the multiplicative
group, and translations of the product. -/
theorem exists_units {B : ChartCrystal w ⥤ ChartCrystal w}
    (h : B ⋙ chartPull g = chartPull g ⋙ chartPull τ) (ν : 𝟭 (ChartCrystal w) ≅ B)
    (hτ : ∀ r, (X.p.map τ).hom ((X.p.map g).hom r) = (X.p.map g).hom r) :
    ∃ (u : ∀ (M : ChartCrystal w) (N : ChartCrystal w'), (chartPull g).obj M = N →
      (crystalCohomology w i).obj M →+ (crystalCohomology w' i).obj N) (s : X.p.obj w'),
      ∀ (M : ChartCrystal w) (N : ChartCrystal w') (hN : (chartPull g).obj M = N),
        (∀ (P : differentialOperators k (X.p.obj w')) (D : differentialOperators k (X.p.obj w)),
          (∀ r, P.1 ((X.p.map g).hom r) = (X.p.map g).hom (D.1 r)) →
            ∀ x, P • u M N hN x = u M N hN (D • x)) ∧
        Function.Injective (u M N hN) ∧
        (∀ x, (∀ r : X.p.obj w, r • x = 0 → r = 0) →
          ∀ s : X.p.obj w', s • u M N hN x = 0 → s = 0) ∧
        ∀ (hT : (chartPull τ).obj N = N) (hB : M = B.obj M) (φ : M ⟶ M),
          ν.hom.app M = φ ≫ eqToHom hB → ∀ x, (crystalCohomology w' i).map (eqToHom hT)
            (t N (u M N hN x)) = s • u M N hN ((crystalCohomology w i).map φ x) := by
  have hg := LaurentPolynomial.smooth_of_algEquiv hE
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  refine (nonempty_crystalCohomology_iso g hg i).elim fun e => ?_
  have hb1 : ∃ b : Module.Basis ℤ (X.p.obj w) (X.p.obj w'), ∀ n, b n = E (.T n) :=
    LaurentPolynomial.exists_basis hE
  exact hb1.elim fun b _ => SmoothCrystals.exists_units (O := chartOperators w) (i := i)
    (H := crystalCohomology w' i) (G := chartPull g) (T := chartPull τ) (B := B) e b h ν
      (t := t) ht fun N r x => (hts N _ x).trans (congrArg (· • t N x) (hτ r))

end Translation

end SatakeTheory.CoarseFunctor.Joint

end
