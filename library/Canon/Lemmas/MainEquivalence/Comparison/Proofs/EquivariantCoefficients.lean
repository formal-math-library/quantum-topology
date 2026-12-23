import Canon.Lemmas.MainEquivalence.Comparison.Proofs.EquivariantFactors
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CentralCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CorepresentedCoefficients
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.LinearCoefficients

/-!
# Coefficients in the factors of a product are equivariant

The coefficient of half-twisted crystals in one factor of a product of groups respects the other
factor: it is linear, it commutes with central points, and its compositions with compactly
corepresented coefficients have Langlands functors.

## Main results

* `SatakeTheory.MainEquivalence.ProductCoefficients.isEquivariant_toRight`,
  `SatakeTheory.MainEquivalence.ProductCoefficients.isEquivariant_toLeft`: the two coefficients.
* `SatakeTheory.MainEquivalence.ProductCoefficients.exists_isEquivariant`: both, with their Langlands
  functors.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement HopfAlgebra
  SatakeTheory.CoarseFunctor TensorProduct
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open _root_.MainEquivalence (representationRestriction)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The affine space of a chart. -/
theorem HasSmallDescent.of_coordinates {k : Type u} [Field k] {Y : ClassicalPrestack k}
    {L : StackLine Y} {r : SquareRootPoint L} {n : ℕ}
    (e : CommAlgCat.of k (MvPolynomial (Fin n) k) ≅ (squareRootGerbe L).p.obj r) :
    HasSmallDescent (schemePointsPrestack (pointSpec (X := squareRootGerbe L) r)) := by
  have h : Algebra.FiniteType k ((squareRootGerbe L).p.obj r) :=
    .of_surjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2
  have : LocallyOfFiniteType (pointSpec (X := squareRootGerbe L) r).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := (squareRootGerbe L).p.obj r)).2 h)
  exact .schemePoints _

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k (H₁ ⊗[k] H₂) Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {D : LanglandsDatum X P Pd} {D₁ : LanglandsDatum X P₁ Pd₁}
  {D₂ : LanglandsDatum X P₂ Pd₂} [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (C : ProductCoefficients D D₁ D₂) (hG : IsReductive k (H₁ ⊗[k] H₂)) (hGd : IsReductive k Hd)
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd}

include hG hGd

section Coefficients

variable {E : LanglandsDatum.FactorFunctors π₁ π₂ D D₁ D₂}
  {E' : LanglandsDatum.FactorFunctors π₂ π₁ D D₂ D₁}

/-- **The coefficient in the first factor** respects the second factor. -/
theorem ProductCoefficients.isEquivariant_toRight [ConnectedSpace (PrimeSpectrum H₂)]
    [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] (hG₂ : IsReductive k H₂)
    (hGd₂ : IsReductive k Hd₂) (hE : E.κ₂ = StableHomotopy.map _ _ C.toRight)
    (hE' : E'.κ₁ = StableHomotopy.map _ _ C.toRight)
    (h : CarriesColours (representationRestriction X E.q₂ ≫ D.S) D₂.S C.toRight) :
    E.IsEquivariant (FDComod.includeLeftBialgHom k H₁ H₂)
      (FDComod.includeRightBialgHom k H₁ H₂) where
  linear := by
    have := quasicategory_dgAlgebra k
    exact hE ▸ linear_map_of_isMapsAlong C.isMapsAlong_toRight
  isRightAdjoint := hE ▸ hE' ▸ ⟨_, ⟨E'.adj⟩⟩
  exists_compactFunctor C₂ := by
    have := quasicategory_dgAlgebra k
    obtain ⟨C', -, ⟨i⟩⟩ := LanglandsDatum.exists_compactFunctor_comp E.adj₂ hG hGd hG₂ hGd₂ h C₂
      (isCompactlyCorepresented_comp_rootTimes C.lineIso (.roots hG D.L) (.roots hG₂ D₂.L)
        (.of_coordinates C.left.coordinates) (hasCompactUnits_deRhamSpec C.left.coordinates)
        C.left.isTensorWith C.isMapsAlong_toRight (hE' ▸ E'.adj) C₂.isCompactlyCorepresented)
    exact ⟨C', ⟨eqToIso (congrArg (· ⋙ C₂.functor) hE) ≪≫ i⟩⟩
  map_pointAction hj h₂ z M hz := by
    rw [hE]
    exact map_centralAction_rootTimes D₂.isDetLine D.isDetLine ⟨invTransformation C.toPair⟩
      C.lineIso hj z hz C.isMapsAlong_toRight M

/-- **The coefficient in the second factor** respects the first factor. -/
theorem ProductCoefficients.isEquivariant_toLeft [ConnectedSpace (PrimeSpectrum H₁)]
    [Algebra.FiniteType k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] (hG₁ : IsReductive k H₁)
    (hGd₁ : IsReductive k Hd₁) (hE : E.κ₁ = StableHomotopy.map _ _ C.toLeft)
    (hE' : E'.κ₂ = StableHomotopy.map _ _ C.toLeft)
    (h : CarriesColours (representationRestriction X E'.q₂ ≫ D.S) D₁.S C.toLeft) :
    E'.IsEquivariant (FDComod.includeRightBialgHom k H₁ H₂)
      (FDComod.includeLeftBialgHom k H₁ H₂) where
  linear := by
    have := quasicategory_dgAlgebra k
    exact hE' ▸ linear_map_of_isMapsAlong C.isMapsAlong_toLeft
  isRightAdjoint := hE' ▸ hE ▸ ⟨_, ⟨E.adj⟩⟩
  exists_compactFunctor C₁ := by
    have := quasicategory_dgAlgebra k
    obtain ⟨C', -, ⟨i⟩⟩ := LanglandsDatum.exists_compactFunctor_comp E'.adj₂ hG hGd hG₁ hGd₁ h C₁
      (isCompactlyCorepresented_comp_timesRoot C.lineIso (.roots hG D.L) (.roots hG₁ D₁.L)
        (.of_coordinates C.right.coordinates)
        (hasCompactUnits_deRhamSpec C.right.coordinates)
        C.right.isTensorWith C.isMapsAlong_toLeft (hE ▸ E.adj) C₁.isCompactlyCorepresented)
    exact ⟨C', ⟨eqToIso (congrArg (· ⋙ C₁.functor) hE') ≪≫ i⟩⟩
  map_pointAction hj h₂ z M hz := by
    rw [hE']
    exact map_centralAction_timesRoot D₁.isDetLine D.isDetLine ⟨invTransformation C.toPair⟩
      C.lineIso hj z hz C.isMapsAlong_toLeft M

end Coefficients

variable [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  [Algebra.FiniteType k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]

/-- **Coefficients in both factors**, with their Langlands functors.  They respect the other factor
if they carry colours and vacuum coefficients. -/
theorem ProductCoefficients.exists_isEquivariant (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁)
    (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) {q₁ : D.BG ⟶ D₁.BG}
    (hq₁ : IsInducedClassifyingMap π₁ D.η D₁.η q₁) {q₂ : D.BG ⟶ D₂.BG}
    (hq₂ : IsInducedClassifyingMap π₂ D.η D₂.η q₂)
    (hcol₁ : CarriesColours (representationRestriction X q₁ ≫ D.S) D₁.S C.toLeft)
    (hcol₂ : CarriesColours (representationRestriction X q₂ ≫ D.S) D₂.S C.toRight)
    (hcoeff₁ : AreNaturallyEquivalent (C.toLeft ≫ D₁.coeff) D.coeff)
    (hcoeff₂ : AreNaturallyEquivalent (C.toRight ≫ D₂.coeff) D.coeff) :
    ∃ (E : LanglandsDatum.FactorFunctors π₁ π₂ D D₁ D₂)
      (E' : LanglandsDatum.FactorFunctors π₂ π₁ D D₂ D₁),
      (E.q₁ = q₁ ∧ E.q₂ = q₂ ∧ E.κ₁ = StableHomotopy.map _ _ C.toLeft ∧
        E.κ₂ = StableHomotopy.map _ _ C.toRight) ∧
      (E'.q₁ = q₂ ∧ E'.q₂ = q₁ ∧ E'.κ₁ = StableHomotopy.map _ _ C.toRight ∧
        E'.κ₂ = StableHomotopy.map _ _ C.toLeft) ∧
      E.IsEquivariant (FDComod.includeLeftBialgHom k H₁ H₂)
        (FDComod.includeRightBialgHom k H₁ H₂) ∧
      E'.IsEquivariant (FDComod.includeRightBialgHom k H₁ H₂)
        (FDComod.includeLeftBialgHom k H₁ H₂) := by
  obtain ⟨⟨E, rfl, rfl, h₁, h₂⟩, E', hq, hq', h₃, h₄⟩ := C.exists_factorFunctors hG hGd hG₁ hGd₁
    hG₂ hGd₂ hq₁ hq₂ hcol₁ hcol₂ hcoeff₁ hcoeff₂
  exact ⟨E, E', ⟨rfl, rfl, h₁, h₂⟩, ⟨hq, hq', h₃, h₄⟩,
    C.isEquivariant_toRight hG hGd hG₂ hGd₂ h₂ h₃ hcol₂,
    C.isEquivariant_toLeft hG hGd hG₁ hGd₁ h₁ h₄ (hq' ▸ hcol₁)⟩

end SatakeTheory.MainEquivalence

end
