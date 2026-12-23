/-
Deep families of torsors from families that are deep near a point.
-/
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.SubmersiveLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLift

/-!
# Deep families near a point

A family of torsors of a split torus, with rows of negative roots, can have the properties of a deep
family near one point only: the rows are a basis of the cohomology where a function is not zero, and
this function is in the smooth ideal of the twisted family. After this function is inverted, they
are a deep family.

## Main results

* `SatakeTheory.CoarseFunctor.exists_deepFamily_away`
* `SatakeTheory.CoarseFunctor.exists_deepFamily_of_mem_smoothIdeal`
-/

noncomputable section

open HopfAlgebra (PointDerivation adjointCoact antipode BorelTorus IsReductive)
open ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong ChartFamily)

universe u

namespace LanglandsSpectral.FamilyAlong

variable {k H H' R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {C : TwoChartCurve k} {π : H →ₐc[k] H'} {T : TwoChartTorsor H C R}
  {U : TwoChartTorsor H' C R} {T' : TwoChartTorsor H C R'} {U' : TwoChartTorsor H' C R'}
  {T'' : TwoChartTorsor H C R''} {U'' : TwoChartTorsor H' C R''} {r : FamilyAlong π T U}
  {r' : FamilyAlong π T' U'} {r'' : FamilyAlong π T'' U''} {φ : R →ₐ[k] R'} {ψ : R' →ₐ[k] R''}
  {h : TwoChartTorsor.Hom φ T T'} {u : TwoChartTorsor.Hom φ U U'} {h' : TwoChartTorsor.Hom ψ T' T''}
  {u' : TwoChartTorsor.Hom ψ U' U''}

/-- Composites of commuting maps commute. -/
theorem Commutes.trans (e : r.Commutes r' h u) (e' : r'.Commutes r'' h' u') :
    r.Commutes r'' (h'.comp h) (u'.comp u) where
  comp₀ := (congrArg (·.comp h.map₀) e'.comp₀).trans (congrArg u'.map₀.comp e.comp₀)
  comp₁ := (congrArg (·.comp h.map₁) e'.comp₁).trans (congrArg u'.map₁.comp e.comp₁)
  comp := (congrArg (·.comp h.map) e'.comp).trans (congrArg u'.map.comp e.comp)

end LanglandsSpectral.FamilyAlong

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H)

variable {C : TwoChartCurve k} {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **A deep family from a family that is one off the zeros of a function on the base**: invert this
function. -/
theorem exists_deepFamily_away {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.Smooth k B] {m : ℕ} (c : CoordinateSystem k B (Fin m))
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B}
    (hU : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ ψ : B →ₐ[k] R)
      (V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R), Nonempty (TwoChartTorsor.Hom φ U V) →
        Nonempty (TwoChartTorsor.Hom ψ U V) → φ = ψ)
    {l : Λ →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, 0 < l α)
    (hmaps : ∀ (F : Type u) [Field F] [Algebra k F] (φ ψ : B →ₐ[k] F)
      (U₁ U₂ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F), Nonempty (TwoChartTorsor.Hom φ U U₁) →
        Nonempty (TwoChartTorsor.Hom ψ U U₂) → ∀ χ χ', l χ' < l χ → HasNoMaps U₁ U₂ χ χ')
    {T : TwoChartTorsor H C B} (r : FamilyAlong P.torus T U) {s : ℕ} {χ : Fin s → Λ}
    (hχ : ∀ i, -χ i ∈ P.positiveRoots) (hχ₀ : ∀ i, χ i ≠ 0)
    {v : Fin s → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    {g : B} (hg : g ≠ 0)
    (hbasis : ∀ φ : B →ₐ[k] k, φ g ≠ 0 → ∀ {T₁ : TwoChartTorsor H C k}
      {U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₁ : FamilyAlong P.torus T₁ U₁)
      (p : TwoChartTorsor.Hom φ T T₁) (u : TwoChartTorsor.Hom φ U U₁), r.Commutes r₁ p u →
        ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₁.hom _ ψ, ∃! a : Fin s → k,
          (∀ i, χ i ≠ ψ → a i = 0) ∧
            w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₁.cech _ 0))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin s) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin s) B)) T T')
    {η : Fin s → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ₀ i) (hv i)).1 a))
    (hsm : .C g ∈ smoothIdeal (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i))))) :
    ∃ (D : DeepFamily C P hd) (f : B →ₐ[k] D.Base) (e : Fin s ≃ Fin D.rank)
      (p : (⟨.of k (MvPolynomial (Fin s) B),
        T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ : ChartFamily H C) ⟶ D.family),
      (letI := f.toRingHom.toAlgebra; IsLocalization.Away g D.Base) ∧
      Nonempty (TwoChartTorsor.Hom f U D.torus) ∧ (∀ i, D.weight (e i) = χ i) ∧
      (∀ x, p.base.hom (.C x : MvPolynomial (Fin s) B) =
        (.C (f x) : MvPolynomial (Fin D.rank) D.Base)) ∧
      ∀ i, p.base.hom (.X i : MvPolynomial (Fin s) B) =
        (.X (e i) : MvPolynomial (Fin D.rank) D.Base) := by
  let S := Localization.Away g
  let f : B →ₐ[k] S := IsScalarTower.toAlgHom k B S
  have hpow : .powers g ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have : IsDomain S := IsLocalization.isDomain_localization hpow
  have : Algebra.Smooth k S := .comp k B S
  obtain ⟨-, -, ⟨μ, hμ⟩, hH⟩ := hG.exists_representation
  obtain ⟨US, ⟨u⟩⟩ := U.exists_hom f
  obtain ⟨TS, ⟨t⟩⟩ := T.exists_hom f
  obtain ⟨rS, hrS⟩ := r.exists_familyAlong_hom t u
  have hv' (i) : t.homOverlap.mapRows (v i) ∈ weightRows rS.hom _ (χ i) :=
    map_mem_weightRows (u := u.homOverlap) hrS.comp (hv i)
  obtain ⟨E, ⟨i⟩⟩ := TS.exists_hom (IsScalarTower.toAlgHom k S (MvPolynomial (Fin s) S))
  choose ξ hξ using fun l ↦ exists_nilpotentDerivation i.homOverlap
    (weightDerivation rS hd (hχ₀ l) (hv' l))
  obtain ⟨q⟩ := nonempty_hom_twist_map t (δ := fun l ↦ weightDerivation r hd (hχ₀ l) (hv l))
    (δ' := fun l ↦ weightDerivation rS hd (hχ₀ l) (hv' l))
    (fun l a ↦ apply_adjointDerivation hd t.homOverlap (v l) a) j hη i hξ
  have hsub : IsSubmersive (E.twist (paramWord (List.ofFn fun i ↦ (.X i, ξ i)))) := by
    refine isSubmersive_of_isUnit ?_ q hsm ?_
    · let : Algebra (MvPolynomial (Fin s) B) (MvPolynomial (Fin s) S) :=
        MvPolynomial.algebraMvPolynomial
      have : Algebra.FormallySmooth (MvPolynomial (Fin s) B) (MvPolynomial (Fin s) S) :=
        .of_isLocalization ((Submonoid.powers g).map MvPolynomial.C)
      exact RingHom.formallySmooth_algebraMap.2 this
    · exact (congrArg IsUnit (MvPolynomial.map_C (f : B →+* S) g)).mpr
        ((IsLocalization.Away.algebraMap_isUnit g).map MvPolynomial.C)
  have : Algebra.FormallySmooth S (MvPolynomial (Fin s) S) := inferInstance
  have : Algebra.FormallySmooth k (MvPolynomial (Fin s) S) := .comp k S _
  have hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g S := by
    have h := (isLocalization_iff_isLocalizationMap (.powers g) S).1 inferInstance
    let := f.toRingHom.toAlgebra
    exact (isLocalization_iff_isLocalizationMap _ _).2 h
  exact ⟨{
    Base := S
    dim := m
    coordinates := c.localization (.powers g) S
    torus := US
    eq_of_nonempty_hom := fun R _ _ φ ψ V ⟨a⟩ ⟨a'⟩ ↦ IsLocalization.algHom_ext (.powers g)
      (hU R _ _ V ⟨a.comp u⟩ ⟨a'.comp u⟩)
    degree := l
    degree_pos := hl
    hasNoMaps := fun F _ _ φ ψ U₁ U₂ ⟨a⟩ ⟨a'⟩ ↦ hmaps F _ _ U₁ U₂ ⟨a.comp u⟩ ⟨a'.comp u⟩
    split := TS
    reduction := rS
    rank := s
    weight := χ
    neg_weight_mem := hχ
    weight_ne_zero := hχ₀
    row := fun i ↦ t.homOverlap.mapRows (v i)
    row_mem := hv'
    existsUnique_sub_sum_mem := fun φ T₁ U₁ r₁ p u' h ψ hψ w hw ↦ hbasis (φ.comp f) (by
      exact ((IsLocalization.Away.algebraMap_isUnit g).map φ).ne_zero) r₁ (p.comp t) (u'.comp u)
      (hrS.trans h) ψ hψ w hw
    constant := E
    inclusion := i
    field := ξ
    field_map := hξ
    hasInfinitesimalLifting := hsub.hasInfinitesimalLifting hμ (a := ⟨.of k _, _⟩) }, f, .refl _,
    ⟨CommAlgCat.ofHom (MvPolynomial.mapAlgHom f), q⟩, hloc, ⟨u⟩, fun _ ↦ rfl,
    MvPolynomial.map_C (f : B →+* S), MvPolynomial.map_X (f : B →+* S)⟩

include hG in
/-- **A deep family from a family that is one near a point**: invert a function of the base. -/
theorem exists_deepFamily_of_mem_smoothIdeal {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.Smooth k B] {m : ℕ} (c : CoordinateSystem k B (Fin m)) {z : B →ₐ[k] k}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B}
    (hU : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ ψ : B →ₐ[k] R)
      (V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R), Nonempty (TwoChartTorsor.Hom φ U V) →
        Nonempty (TwoChartTorsor.Hom ψ U V) → φ = ψ)
    {l : Λ →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, 0 < l α)
    (hmaps : ∀ (F : Type u) [Field F] [Algebra k F] (φ ψ : B →ₐ[k] F)
      (U₁ U₂ : TwoChartTorsor (AddMonoidAlgebra k Λ) C F), Nonempty (TwoChartTorsor.Hom φ U U₁) →
        Nonempty (TwoChartTorsor.Hom ψ U U₂) → ∀ χ χ', l χ' < l χ → HasNoMaps U₁ U₂ χ χ')
    {T : TwoChartTorsor H C B} (r : FamilyAlong P.torus T U) {s : ℕ} {χ : Fin s → Λ}
    (hχ : ∀ i, -χ i ∈ P.positiveRoots) (hχ₀ : ∀ i, χ i ≠ 0)
    {v : Fin s → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    {g : B} (hg : z g ≠ 0)
    (hbasis : ∀ φ : B →ₐ[k] k, φ g ≠ 0 → ∀ {T₁ : TwoChartTorsor H C k}
      {U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₁ : FamilyAlong P.torus T₁ U₁)
      (p : TwoChartTorsor.Hom φ T T₁) (u : TwoChartTorsor.Hom φ U U₁), r.Commutes r₁ p u →
        ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₁.hom _ ψ, ∃! a : Fin s → k,
          (∀ i, χ i ≠ ψ → a i = 0) ∧
            w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₁.cech _ 0))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin s) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin s) B)) T T')
    {η : Fin s → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ₀ i) (hv i)).1 a))
    (hsm : .C g ∈ smoothIdeal (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i))))) :
    ∃ (D : DeepFamily C P hd) (z' : D.Base →ₐ[k] k) (f : B →ₐ[k] D.Base),
      z'.comp f = z ∧ Nonempty (TwoChartTorsor.Hom f U D.torus) := by
  obtain ⟨D, f, -, -, hf, hu, -⟩ := exists_deepFamily_away hG hd c hU hl hmaps r hχ hχ₀ hv
    (fun h ↦ hg (by rw [h, map_zero])) hbasis j hη hsm
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k B D.Base := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  refine ⟨D, IsLocalization.liftAlgHom (M := .powers g) (f := z) fun y ↦ ?_, f,
    AlgHom.ext fun b ↦ IsLocalization.lift_eq _ b, hu⟩
  obtain ⟨m, hm⟩ := y.2
  rw [← hm, map_pow]
  exact (IsUnit.mk0 _ hg).pow m

end SatakeTheory.CoarseFunctor
