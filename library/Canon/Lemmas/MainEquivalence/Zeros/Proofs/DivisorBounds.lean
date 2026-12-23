import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GroundLocalSystem
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientBound
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Zeros.TupleDegree

/-!
# Upper bounds for crystals at the lines of divisors

A crystal on the stack of lines on a curve is bounded above near the lines of degree `d` when every
line of degree `d` has an open neighbourhood in each smooth chart where the crystal is. Then its
inverse image to the tuples of `d` points is bounded above.

## Main definition

* `MainEquivalence.IsLENearDegree`: bounds near the lines of a degree.

## Main result

* `MainEquivalence.isLE_chartComplex_divisorMap`: the crystal at the lines of divisors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory SatakeTheory.CoarseFunctor.Joint

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- **Principal open parts of a chart**: where a function on a smooth chart is invertible. -/
theorem exists_away_chart {Y : ClassicalPrestack k} (a : Y.obj) [Algebra.Smooth k (Y.p.obj a)]
    (f : Y.p.obj a) : ∃ (b : Y.obj) (_ : Algebra.Smooth k (Y.p.obj b)) (m : a ⟶ b),
      (Y.p.map m).hom.toRingHom.Smooth ∧ IsUnit ((Y.p.map m).hom f) ∧
        (Y.HasInfinitesimalLifting a → Y.HasInfinitesimalLifting b) ∧
          ∀ {c : Y.obj} (n : a ⟶ c), IsUnit ((Y.p.map n).hom f) → ∃ g : b ⟶ c, m ≫ g = n := by
  obtain ⟨b, m, e, hm⟩ := Y.exists_lift_iso a (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (Y.p.obj a) (Localization.Away f)))
  let := (Y.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj a) (Y.p.obj b) :=
    .of_algebraMap_eq fun r => ((Y.p.map m).hom.commutes r).symm
  have : IsLocalization.Away f (Y.p.obj b) :=
    IsLocalization.isLocalization_of_algEquiv (.powers f) (AlgEquiv.ofRingEquiv
      (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (congrArg (fun g => g.hom r) hm).symm : Localization.Away f ≃ₐ[_] Y.p.obj b)
  have hs : Algebra.Smooth (Y.p.obj a) (Y.p.obj b) := .of_isLocalization_Away f
  refine ⟨b, .comp k (Y.p.obj a) _, m, hs, IsLocalization.Away.algebraMap_isUnit (S := Y.p.obj b) f,
    fun h => h.away m f e hm, fun {c} n hn => ?_⟩
  obtain ⟨g, -, hg⟩ := Y.exists_factor m n (CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom f hn))
    (CommAlgCat.hom_ext (AlgHom.ext fun r => (IsLocalization.Away.lift_eq f hn r).symm))
  exact ⟨g, hg⟩

variable [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- A crystal on the stack of lines is bounded above by `b` near the lines of degree `d`. -/
def IsLENearDegree (P : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham))
    (d b : ℤ) : Prop :=
  ∀ (ℓ : (bunStack X (lineUnits k)).obj) [Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ)],
    (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ →
      ∀ {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
        (q : ℓ ⟶ ⟨.of k k, T⟩), (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
          (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d →
      ∃ f, ((bunStack X (lineUnits k)).p.map q).hom f ≠ 0 ∧ ∀ (ℓ' : (bunStack X (lineUnits k)).obj)
        [Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ')] (g : ℓ ⟶ ℓ'),
          (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ' →
            IsUnit (((bunStack X (lineUnits k)).p.map g).hom f) → ((chartComplex ℓ').obj P).IsLE b

/-- **A crystal on the lines that is bounded above near the lines of degree `d`** is so at the
lines of the divisors of degree `d`. -/
theorem isLE_chartComplex_divisorMap
    {P : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)} {b : ℤ}
    {ι : Type u} [Fintype ι] (h : IsLENearDegree P (Fintype.card ι) b)
    (w : (pointsStack X ι).obj) [Algebra.Smooth k ((pointsStack X ι).p.obj w)] :
    ((chartComplex w).obj
      ((sheafPullback (ClassicalPrestack.deRhamMap (divisorMap X ι))).obj P)).IsLE b := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  let B : ClassicalPrestack k := bunStack X (lineUnits k)
  let v : B.obj := (divisorMap X ι).obj w
  have : Algebra.Smooth k (B.p.obj v) := ‹Algebra.Smooth k ((pointsStack X ι).p.obj w)›
  suffices h₀ : ((chartComplex v).obj P).IsLE b by
    let φ : (pointsStack X ι).p.obj w ⟶ (pointsStack X ι).p.obj w := 𝟙 _
    obtain ⟨e⟩ := nonempty_hoPull_chartComplex_iso (divisorMap X ι) (𝟙 v) (φ := φ)
      (hφ := IsHomLift.id (p := B.p) rfl)
    have h₁ := isLE_derivedPullback φ.hom h₀
    exact (DerivedCategory.isLE_iff _ _).2 fun i hi => ((DerivedCategory.isLE_iff _ _).1
      h₁ i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso (e.app P))
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved X (AddMonoidAlgebra k ℤ)
    (LanglandsSpectral.isReductive_multiplicative k)
  obtain ⟨I, a, ha, hl, hr⟩ := exists_smooth_bunCharts hΔ hd
  refine (DerivedCategory.isLE_iff _ _).2 fun i hi => ?_
  obtain ⟨e⟩ := nonempty_chartModule_shift_iso v P i
  refine (SatakeTheory.MainEquivalence.isZero_chartModule_of_smooth fun p => ?_).of_iso e.symm
  obtain ⟨q, hq, hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  obtain ⟨y, m, hm, ⟨z, hz⟩, j, ⟨n⟩⟩ := hr v ⟨q, hq.isPrime⟩
  have : Algebra.Smooth k (B.p.obj y) := SatakeTheory.CoarseFunctor.smooth_of_hom (V := B) m hm
  -- a closed point and the line of a tuple of points there
  obtain ⟨r, hr, hzr⟩ := Ideal.exists_le_maximal z.asIdeal z.isPrime.ne_top
  obtain ⟨χ, hχ⟩ := OpenOrbit.exists_ker_eq (k := k) r
  obtain ⟨c, hc, -⟩ := B.exists_factor m
    (divisorHom (x := w.2) (B.p.map m ≫ CommAlgCat.ofHom χ) fun i => rfl) (CommAlgCat.ofHom χ) rfl
  have : Algebra.Smooth k (B.p.obj (a j)) := ha j
  obtain ⟨f, hf, hP⟩ := h (a j) (hl j) (n ≫ c) (hasLineDegree_divisorLine _)
  obtain ⟨ℓ, _, g₁, -, hg₁, hlℓ, hu₁⟩ := exists_away_chart (Y := B) (a j) f
  obtain ⟨y', _, g₂, hg₂', hg₂, -, hu₂⟩ := exists_away_chart y ((B.p.map n).hom f)
  obtain ⟨s, -⟩ := hu₁ (n ≫ g₂)
    ((congrArg (fun φ => IsUnit (φ.hom f)) (B.p.map_comp n g₂)).mpr hg₂)
  obtain ⟨c', hc'⟩ := hu₂ c (isUnit_iff_ne_zero (G₀ := k).2
    ((congrArg (fun φ => φ.hom f ≠ 0) (B.p.map_comp n c)).mp hf))
  have hs : (B.p.map (m ≫ g₂)).hom.toRingHom.Smooth :=
    (congrArg (fun φ => φ.hom.toRingHom.Smooth) (B.p.map_comp m g₂)).mpr (hm.comp hg₂')
  obtain ⟨i₁⟩ := nonempty_chartComplex_iso s
  obtain ⟨i₂⟩ := nonempty_chartModule_shift_iso y' P i
  have hb := isLE_derivedPullback (B.p.map s).hom (hP ℓ g₁ (hlℓ (hl j)) hg₁)
  refine ⟨y', ‹_›, m ≫ g₂, hs, hs.flat.generalizingMap_comap.stableUnderGeneralization_range
    ((PrimeSpectrum.le_iff_specializes p ⟨q, hq.isPrime⟩).1 hpq) ?_,
    ((DerivedCategory.isLE_iff _ _).1 hb i hi).of_iso
      (i₂ ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso (i₁.app _).symm)⟩
  refine ⟨PrimeSpectrum.comap (B.p.map c').hom.toRingHom (⊥ : PrimeSpectrum k),
    PrimeSpectrum.ext (hq.eq_of_le (PrimeSpectrum.isPrime _).ne_top fun x hx => ?_).symm⟩
  have h₁ : χ ((B.p.map m).hom x) = 0 :=
    (hχ.symm ▸ hzr ((congrArg PrimeSpectrum.asIdeal hz).symm.le hx) : _ ∈ RingHom.ker χ)
  have h₂ : B.p.map (m ≫ g₂) ≫ B.p.map c' = B.p.map m ≫ CommAlgCat.ofHom χ :=
    (B.p.map_comp _ _).symm.trans ((congrArg B.p.map ((Category.assoc _ _ _).trans
      (congrArg (m ≫ ·) hc'))).trans ((B.p.map_comp m c).trans (congrArg (_ ≫ ·) hc)))
  exact (congrArg (fun φ => φ.hom x) h₂).trans h₁

end MainEquivalence

end
