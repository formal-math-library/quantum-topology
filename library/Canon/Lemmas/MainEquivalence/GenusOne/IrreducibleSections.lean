import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SplitRows
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.GenusOne.ChartGenus
import Canon.Lemmas.MainEquivalence.GenusOne.CoordinateForm
import Canon.Lemmas.MainEquivalence.Separated.HorizontalLines
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Sections of the adjoint bundle of an irreducible local system in genus one

On a curve of genus one a connection of a bundle acts on its global sections, as the curve has a
form without zeros. So a bundle with connection and a section has a horizontal line of sections. An
irreducible local system has no such line in the sections of its adjoint bundle, so there are none.

## Main results

* `FamilyConnection.exists_line_of_genus_eq_one`: a horizontal line of sections.
* `MainEquivalence.eq_zero_of_curveGenus_eq_one`: irreducible local systems in genus one.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG SatakeTheory.MainEquivalence
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (rowsDerivative rowsDerivativeLinear)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [Field F] [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F} [IsAlgClosed k] [CharZero k]
  [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]
  {E : C.CoordinateFields} {T : TwoChartTorsor H C K} {n : ℕ} {c : Fin n → Fin n → H}

/-- **A flat bundle on a curve of genus one with a section has a horizontal line of sections.** -/
theorem FamilyConnection.exists_line_of_genus_eq_one (N : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hg : genus K F = 1) {y₀ : C.A₀} {y₁ : C.A₁}
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hc : FDComod.IsComatrix (k := k) c)
    {s : T.P₀.rows c × T.P₁.rows c} (hs : T.scaledCech c 1 s = 0) (hs0 : s ≠ 0) :
    ∃ t, t ≠ 0 ∧ T.scaledCech c 1 t = 0 ∧
      ∃ a : K ⊗[k] C.A₀, ∀ i, N.conn₀ (t.1.1 i) = a • t.1.1 i := by
  obtain ⟨u₀, u₁, hu⟩ := hψ.exists_units_of_genus_eq_one hg hy₀ hy₁
  obtain ⟨m, φ, -, hfin, -⟩ := T.exists_scaledCech_model 1 hc
  let Z := LinearMap.ker (T.scaledCech c 1)
  have : FiniteDimensional K Z := by
    let j : Z →ₗ[K] LinearMap.ker ((T.scaledCech c 1).coprod φ) :=
      (LinearMap.inl K _ _).restrict fun z hz ↦ by
        rw [LinearMap.mem_ker, LinearMap.coprod_apply]
        simpa using LinearMap.mem_ker.1 hz
    have := isNoetherian_of_isNoetherianRing_of_finite K
      (LinearMap.ker ((T.scaledCech c 1).coprod φ))
    exact Module.Finite.of_injective j fun z w h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
  have := T.P₀.isScalarTower_rows (c := c)
  have := T.P₁.isScalarTower_rows (c := c)
  let D : T.P₀.rows c × T.P₁.rows c →ₗ[K] T.P₀.rows c × T.P₁.rows c :=
    ((DistribSMul.toLinearMap K _ (u₀ : K ⊗[k] C.A₀)).comp
      (rowsDerivativeLinear N.isConnection₀)).prodMap
    ((DistribSMul.toLinearMap K _ (u₁ : K ⊗[k] C.A₁)).comp
      (rowsDerivativeLinear N.isConnection₁))
  have hZ (z) : z ∈ Z ↔ T.ι₀.mapRows z.1 = T.ι₁.mapRows z.2 := by
    rw [LinearMap.mem_ker, scaledCech_apply, overlapUnit, map_one, Units.val_one, one_smul,
      sub_eq_zero]
  have hD (z) (hz : z ∈ Z) : D z ∈ Z := by
    rw [hZ] at hz ⊢
    have h₀ := AffineTorsor.Hom.mapRows_rowsDerivative N.conn₀ N.isConnection₀.isEquivariant
      N.isConnection.isEquivariant N.isRestriction₀ z.1
    have h₁ := AffineTorsor.Hom.mapRows_rowsDerivative N.conn₁ N.isConnection₁.isEquivariant
      N.isConnection.isEquivariant N.isRestriction₁ z.2
    refine (T.ι₀.mapRows_smul _ _).trans (Eq.trans ?_ (T.ι₁.mapRows_smul _ _).symm)
    rw [one_smul] at h₁
    refine (congrArg (· • _) hu).trans (Eq.trans ?_ (congrArg (C.res₁ K u₁ • ·) h₁))
    rw [mul_comm, mul_smul, ← hz, h₀]
    rfl
  have : Nontrivial Z := ⟨⟨s, hs⟩, 0, fun h ↦ hs0 (congrArg Subtype.val h)⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (K := K) (V := Z) (D.restrict hD)
  obtain ⟨z, hz, hz0⟩ := hl.exists_hasEigenvector
  refine ⟨z, fun h ↦ hz0 (Subtype.ext h), z.2, (↑u₀⁻¹ : K ⊗[k] C.A₀) * l ⊗ₜ 1, fun i ↦ ?_⟩
  have h : (u₀ : K ⊗[k] C.A₀) • N.conn₀ (z.1.1.1 i) = (l ⊗ₜ 1 : K ⊗[k] C.A₀) • z.1.1.1 i :=
    congrArg (fun z : Z ↦ z.1.1.1 i) (Module.End.mem_eigenspace_iff.1 hz)
  rw [mul_smul, ← h, smul_smul, Units.inv_mul, one_smul]

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The adjoint bundle of an irreducible local system on a curve of genus one has no
sections.** -/
theorem eq_zero_of_curveGenus_eq_one [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hH : IsReductive k H) (hX : curveGenus X = 1)
    {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) (h : A.IsIrreducible)
    {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
    {y₀ : C.toTwoChartCurve.A₀} {y₁ : C.toTwoChartCurve.A₁} (hy₀ : E.D₀ y₀ = 1)
    (hy₁ : E.D₁ y₁ = 1) (W : Restriction C A.toBunPoint) {d : ℕ}
    {e : Module.Basis (Fin d) k (adjointComodule k H)}
    {s : W.family.P₀.rows (adjointCoeff e) × W.family.P₁.rows (adjointCoeff e)}
    (hs : W.family.scaledCech (adjointCoeff e) 1 s = 0) : s = 0 := by
  have hf : IsField A.toBunPoint.algebra :=
    (RingEquiv.ofBijective _ hA).symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed A.toBunPoint.algebra :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hA)
  have := C.isDedekindDomain₀ A.toBunPoint.algebra
  have := C.isDedekindDomain₁ A.toBunPoint.algebra
  have := C.toTwoChartCurve.isDomain (K := A.toBunPoint.algebra)
  let ψ := IsScalarTower.toAlgHom A.toBunPoint.algebra
    (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A)
    (FractionRing (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A))
  have hψ : TwoChartCurve.IsFunctionField ψ := ⟨IsFractionRing.injective _ _, fun z ↦ by
    obtain ⟨a, b, -, h⟩ :=
      IsFractionRing.div_surjective (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A) z
    exact ⟨a, b, h.symm⟩⟩
  have := C.toTwoChartCurve.isDomain (K := k)
  have : IsDomain C.toTwoChartCurve.A :=
    (Algebra.TensorProduct.lid k C.toTwoChartCurve.A).symm.toMulEquiv.isDomain
  have hg : genus A.toBunPoint.algebra
      (FractionRing (A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A)) = 1 :=
    (hψ.genus_eq (FractionRing C.toTwoChartCurve.A)).trans
      ((genus_eq_curveGenus C (FractionRing C.toTwoChartCurve.A)).trans hX)
  obtain ⟨N, hN⟩ := exists_isConnectionOf E W A.connection
  by_contra hs0
  obtain ⟨t, ht0, ht, a, ha⟩ := N.exists_line_of_genus_eq_one hψ hg hy₀ hy₁
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode hs hs0
  exact ht0 (eq_zero_of_horizontal_line hH hA h hy₀ hN ht ha)

end MainEquivalence
