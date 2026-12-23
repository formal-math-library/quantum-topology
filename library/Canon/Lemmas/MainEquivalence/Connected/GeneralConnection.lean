import Canon.Lemmas.MainEquivalence.Connected.VersalConnections
import Canon.Lemmas.MainEquivalence.GenusOne.GeneralConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.OpenLocus

/-!
# A versal family has a member with a connection

The general member of a versal family of torsors under a semisimple group on a curve of positive
genus has a connection.  The connections on the members are the solutions of linear equations over
the parameters.  So these equations have a solution over the fraction field, and a member over the
ground field has a connection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsVersalFamily.exists_member_connection`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (exists_algHom_ne_zero)

universe u

/-- Linear equations over a domain with a solution in a field over it have a solution up to a
denominator. -/
theorem Matrix.exists_sum_mul_eq_mul {R K F m n : Type*} [CommRing R] [IsDomain R] [Field K]
    [FunLike F R K] [RingHomClass F R K] {f : F} (hf : Function.Injective f) [Fintype n]
    {M : Matrix m n R} {s : m → R} {x : n → K} (hx : ∀ i, ∑ j, f (M i j) * x j = f (s i)) :
    ∃ d ≠ 0, ∃ y : n → R, ∀ i, ∑ j, M i j * y j = d * s i := by
  let _ := (f : R →+* K).toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hf
  let L := FractionRing R
  let _ : Algebra L K := FractionRing.liftAlgebra R K
  obtain ⟨π, hπ⟩ := (Algebra.linearMap L K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap L K).injective)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ
    fun j => π (x j)
  choose y hy using fun j => hd j (Finset.mem_univ j)
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, y, fun i => IsFractionRing.injective R L ?_⟩
  have hR (r : R) (c : K) : π (f r * c) = algebraMap R L r * π c := by
    rw [show f r = algebraMap R K r from rfl, IsScalarTower.algebraMap_apply R L K,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have h₁ : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  have h := congrArg π (hx i)
  rw [map_sum, ← mul_one (f (s i)), hR, h₁, mul_one] at h
  rw [map_sum, map_mul, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hy, hR, Algebra.smul_def]
  ring

/-- A solution up to a denominator gives one where the denominator is not zero. -/
theorem Matrix.sum_map_mul_div_eq {R K F m n : Type*} [CommRing R] [Field K] [FunLike F R K]
    [RingHomClass F R K] {f : F} [Fintype n] {M : Matrix m n R} {s : m → R} {d : R} {y : n → R}
    (hd : f d ≠ 0) (hy : ∀ i, ∑ j, M i j * y j = d * s i) (i : m) :
    ∑ j, f (M i j) * (f (y j) / f d) = f (s i) := by
  have h := congrArg f (hy i)
  rw [map_sum, map_mul, mul_comm] at h
  rw [← mul_div_cancel_right₀ (f (s i)) hd, ← h, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_div_assoc]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R F₀ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {y₀ : C.toTwoChartCurve.A₀} {y₁ : C.toTwoChartCurve.A₁} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.Smooth k R] {T₀ : TwoChartTorsor H C.toTwoChartCurve R} [Field F₀] [Algebra k F₀]
  [Algebra C.toTwoChartCurve.A F₀] [IsScalarTower k C.toTwoChartCurve.A F₀]
  [IsFractionRing C.toTwoChartCurve.A F₀]

/-- A versal family has a member with a connection, if the equations have a basis. -/
theorem IsVersalFamily.exists_member_connection_of_basis (hG : IsReductive k H)
    (hg : 1 ≤ genus k F₀) (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily)
    {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)} {a p : ℕ}
    {φ : (Fin a → R) →ₗ[R] T₀.P.rows (adjointCoeff e)}
    (hφ : Function.Surjective ((T₀.scaledCech (adjointCoeff e) E.g).coprod φ))
    (A : AdjustedConnections E T₀ (FDComod.coact_basis (adjointComodule k H) e) φ)
    (w : Basis (Fin p) R (LinearMap.ker ((T₀.scaledCech (adjointCoeff e) E.g).coprod φ))) :
    ∃ (z : R →ₐ[k] k) (T : TwoChartTorsor H C.toTwoChartCurve k),
      Nonempty (Hom z T₀ T) ∧ Nonempty (FamilyConnection E T) := by
  let K := AlgebraicClosure (FractionRing R)
  have hf : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective _ _)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hf
  obtain ⟨T, ⟨h⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k R K)
  obtain ⟨c⟩ : Nonempty (FamilyConnection E T) := by
    rcases hg.eq_or_lt with hg | hg
    · exact hT₀.nonempty_familyConnection_of_genus_eq_one hG hg.symm hy₀ hy₁ hf h
    · exact hT₀.nonempty_familyConnection hG hg hy₀ hy₁ hf h
  obtain ⟨x, hx, -⟩ := A.exists_solution (w := w) hφ h c
  obtain ⟨r, hr, y, hy⟩ := Matrix.exists_sum_mul_eq_mul hf (M := fun i j => (w j).1.2 i) hx
  obtain ⟨z, hz⟩ := exists_algHom_ne_zero (k := k) (g := r) fun h => hr h.eq_zero
  obtain ⟨T', ⟨g⟩⟩ := T₀.exists_hom z
  obtain ⟨c', -⟩ := A.exists_isCombination (w := w) g (Matrix.sum_map_mul_div_eq hz hy)
  exact ⟨z, T', ⟨g⟩, ⟨c'⟩⟩

/-- **A versal family has a member with a connection** over the ground field. -/
theorem IsVersalFamily.exists_member_connection (hG : IsReductive k H) (hg : 1 ≤ genus k F₀)
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hT₀ : T₀.IsVersalFamily) :
    ∃ (z : R →ₐ[k] k) (T : TwoChartTorsor H C.toTwoChartCurve k),
      Nonempty (Hom z T₀ T) ∧ Nonempty (FamilyConnection E T) := by
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have := hG.1
  let e := finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨a, φ, hφ, _, _⟩ := T₀.exists_scaledCech_model E.g hc
  obtain ⟨A⟩ := nonempty_adjustedConnections (hb := FDComod.coact_basis (adjointComodule k H) e)
    E hμ hφ
  obtain ⟨z₀, -⟩ := exists_algHom_ne_zero (k := k) (R := R) not_isNilpotent_one
  obtain ⟨r, hr, -, _⟩ := Module.exists_free_localization_pair
    (LinearMap.ker ((T₀.scaledCech _ E.g).coprod φ)) z₀ z₀
  let R₁ := Localization.Away r
  obtain ⟨T₁, ⟨h₁⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k R R₁)
  obtain ⟨A₁, -⟩ := A.exists_baseChange h₁
  obtain ⟨eK, -⟩ := h₁.exists_scaledKerEquiv hc hφ
  have : Module.Free R₁ _ := .of_equiv ((LocalizedModule.equivTensorProduct (.powers r) _).trans eK)
  have : Module.Finite R₁ _ := .equiv eK
  have : IsDomain R₁ := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hr (by rw [h, map_zero]))
  have : Algebra.Smooth R R₁ := .of_isLocalization_Away r
  have : Algebra.Smooth k R₁ := .comp k R R₁
  obtain ⟨z, T, ⟨g⟩, hT⟩ := IsVersalFamily.exists_member_connection_of_basis (F₀ := F₀) hG hg
    hy₀ hy₁ (hT₀.of_formallySmooth h₁ (RingHom.formallySmooth_algebraMap.2 inferInstance))
    (h₁.surjective_scaledCech_coprod hc hφ) A₁ (finBasis R₁ _)
  exact ⟨_, T, ⟨g.comp h₁⟩, hT⟩

end ClassicalLanglands.BunG.TwoChartTorsor

end
