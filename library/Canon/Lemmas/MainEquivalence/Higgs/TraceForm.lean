import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.MainEquivalence.CurveBundle.SelfDual
import Canon.Lemmas.MainEquivalence.Higgs.Derivations
import Canon.Lemmas.MainEquivalence.Higgs.Forms
import Canon.Lemmas.MainEquivalence.Higgs.Frames
import Canon.Lemmas.MainEquivalence.Higgs.Nilpotent
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree

/-!
# Higgs fields as sections of the adjoint bundle

For a reductive group the trace form of a faithful representation makes the adjoint bundle of a
torsor on a curve its own dual.  So a covector of the stack of bundles is given by a section of the
adjoint bundle over the generic point and a differential.  If the section is nilpotent, the covector
vanishes on the classes of the derivations of the constants.

## Main definitions and results

* `ClassicalLanglands.BunG.TwoChartTorsor.traceForm`
* `ClassicalLanglands.BunG.TwoChartTorsor.isSelfDual_traceForm`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_traceForm_eq`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsLiftDifference.finsum_traceForm_eq_zero`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- **The trace is integral** on endomorphisms that keep a lattice. -/
theorem CurveField.IsLatticeFamily.trace_mem_ring {k K V : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
    {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) {x : Place k K} {φ : End K V}
    (hφ : ∀ v ∈ L x, φ v ∈ L x) : LinearMap.trace K V φ ∈ x.ring := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [LinearMap.trace_eq_matrix_trace K b]
  refine sum_mem fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact mem_basisLattice.1 (hb ▸ hφ _ (hb ▸ self_mem_basisLattice b x i)) i

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d n : ℕ} (e : Basis (Fin d) k (adjointComodule k H))
  {c : Fin n → Fin n → H} (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F)

/-- The trace form of a representation on the generic fibre of the adjoint bundle. -/
def traceForm (hc : FDComod.IsComatrix (k := k) c) :
    LinearMap.BilinForm F (T.Fibre ψ (adjointCoeff e)) :=
  ((LinearMap.mul F (End F (T.Fibre ψ c))).compl₁₂ (adjointAction e T ψ hc)
    (adjointAction e T ψ hc)).compr₂ (LinearMap.trace F (T.Fibre ψ c))

/-- Its values. -/
theorem traceForm_apply (hc : FDComod.IsComatrix (k := k) c) (a b : T.Fibre ψ (adjointCoeff e)) :
    traceForm e T ψ hc a b =
      LinearMap.trace F _ (adjointAction e T ψ hc a * adjointAction e T ψ hc b) :=
  rfl

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {V : WeightRep D.torus n} [Finite ι]
  [Module.Finite ℤ X] {T ψ}

include D in
/-- The trace form of a faithful representation is nondegenerate. -/
theorem nondegenerate_traceForm (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) :
    (traceForm e T ψ V.isComatrix).Nondegenerate := by
  have h (a : T.Fibre ψ (adjointCoeff e)) (ha : ∀ b, traceForm e T ψ V.isComatrix a b = 0) :
      a = 0 := AffineTorsor.eq_zero_of_forall_trace (D := D) e hG hV ha
  exact ⟨h, fun a ha ↦ h a fun b ↦ (LinearMap.trace_mul_comm F _ _).trans (ha b)⟩

variable [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

include D in
/-- **The adjoint bundle is its own dual** for the trace form. -/
theorem isSelfDual_traceForm (hψ : TwoChartCurve.IsFunctionField ψ) (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) :
    IsSelfDual (T.lattice ψ (adjointCoeff e)) (traceForm e T ψ V.isComatrix) := by
  have := hψ.isCurveField
  have hc := FDComod.isComatrix_coeff (adjointComodule k H) e
  have hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1 :=
    hG.det_coeff_adjointComodule e
  have hL := T.isLatticeFamily_lattice hψ hc.transpose_antipode
  refine isSelfDual_of_chi_eq hL (nondegenerate_traceForm e hG hV) (fun x u hu v hv ↦ ?_) ?_
  · rw [traceForm_apply]
    refine (T.isLatticeFamily_lattice hψ V.isComatrix).trace_mem_ring fun w hw ↦ ?_
    rw [Module.End.mul_apply]
    exact adjointAction_mem_lattice e V.isComatrix hu
      (adjointAction_mem_lattice e V.isComatrix hv hw)
  · rw [T.chi_lattice hψ hc.transpose_antipode
      (hc.det_transpose_antipode hdet),
      T.finrank_fibre ψ hc.transpose_antipode]

variable [CharZero K] [IsCurveField K F]

include D in
/-- **Forms on the adjoint bundle with values in the differentials are sections of it**, up to the
choice of a differential. -/
theorem exists_traceForm_eq (hψ : TwoChartCurve.IsFunctionField ψ) (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {φ : T.Fibre ψ (adjointCoeff e) →ₗ[F] Ω[F⁄K]}
    (hφ : φ ∈ dualForms (T.lattice ψ (adjointCoeff e))) {η : Ω[F⁄K]} (hη : η ≠ 0) :
    ∃ s : T.Fibre ψ (adjointCoeff e),
      (∀ v, traceForm e T ψ V.isComatrix s v • η = φ v) ∧
      ∀ x : Place K F, ∃ u : F, u ≠ 0 ∧ u • s ∈ T.lattice ψ (adjointCoeff e) x ∧
        u⁻¹ • η ∈ regularForms x := by
  have hL := T.isLatticeFamily_lattice hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have : FiniteDimensional F (T.Fibre ψ (adjointCoeff e)) := .of_basis hL.exists_generic.choose
  let ε : F ≃ₗ[F] Ω[F⁄K] := .ofBijective (LinearMap.toSpanSingleton F _ η)
    ⟨smul_left_injective F hη, exists_smul_eq_of_ne_zero hη⟩
  let s := ((traceForm e T ψ V.isComatrix).toDual (nondegenerate_traceForm e hG hV)).symm
    (ε.symm.toLinearMap ∘ₗ φ)
  have hs (v : T.Fibre ψ (adjointCoeff e)) : traceForm e T ψ V.isComatrix s v • η = φ v := by
    rw [LinearMap.BilinForm.apply_toDual_symm_apply]
    exact ε.apply_symm_apply (φ v)
  refine ⟨s, hs, fun x ↦ ?_⟩
  obtain ⟨π, hπ₀, hπ⟩ := exists_ord_eq_one x
  have hu : ord x (π ^ formOrder x η) = formOrder x η := by rw [ord_zpow, hπ, mul_one]
  refine ⟨π ^ formOrder x η, zpow_ne_zero _ hπ₀, ?_, ?_⟩
  · refine (isSelfDual_traceForm e hψ hG hV x _).2 fun w hw ↦ ?_
    have h := hs w ▸ hφ x w hw
    rw [smul_mem_regularForms_iff x hη] at h
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mem_regular, ← ordGE_zero]
    rcases h with h | h
    · exact Or.inl (by rw [h, mul_zero])
    by_cases h₀ : traceForm e T ψ V.isComatrix s w = 0
    · exact Or.inl (by rw [h₀, mul_zero])
    · exact Or.inr (by rw [ord_mul x (zpow_ne_zero _ hπ₀) h₀, hu]; omega)
  · rw [smul_mem_regularForms_iff x hη]
    exact Or.inr (by rw [ord_inv, hu])

omit [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [Module.Finite ℤ X] in
/-- **Nilpotent Higgs fields kill the classes of derivations of the constants.** -/
theorem IsLiftDifference.finsum_traceForm_eq_zero (hψ : TwoChartCurve.IsFunctionField ψ)
    {s : T.Fibre ψ (adjointCoeff e)} {η : Ω[F⁄K]}
    (hs : ∀ x : Place K F, ∃ u : F, u ≠ 0 ∧ u • s ∈ T.lattice ψ (adjointCoeff e) x ∧
      u⁻¹ • η ∈ regularForms x) (hN : IsNilpotent (adjointAction e T ψ V.isComatrix s))
    {E : K →ₗ[k] K} {v : T.P.rows (adjointCoeff e)}
    (hv : IsLiftDifference (Hom.id T) E (AffineTorsor.rowsEquivVertical e T.P v)) :
    ∑ᶠ x, placeResidue x (traceForm e T ψ V.isComatrix s ((poleAdele
      (T.lattice ψ (adjointCoeff e)) (ψ (C.coord K)) (T.toFibre ψ _ v)).1 x) • η) = 0 := by
  obtain ⟨δ, E', hE, hE'⟩ := hv.exists_derivation_fibre hψ V.isComatrix
  have hL := T.isLatticeFamily_lattice hψ V.isComatrix
  have h := hL.finsum_placeResidue_trace_smul_eq_zero hE (A := fun x ↦
    adjointAction e T ψ V.isComatrix ((poleAdele (T.lattice ψ (adjointCoeff e)) (ψ (C.coord K))
      (T.toFibre ψ _ v)).1 x)) (fun x w hw ↦ ?_) hN (η := η) fun x ↦ ?_
  · refine (finsum_congr fun x ↦ ?_).trans h
    rw [traceForm_apply, LinearMap.trace_mul_comm]
  · by_cases hx : ψ (C.coord K) ∈ x.ring
    · rw [poleAdele_of_mem _ _ _ hx, map_zero, LinearMap.zero_apply, add_zero]
      exact (hE' x).1 hx w hw
    · rw [poleAdele_of_notMem _ _ _ hx]
      exact (hE' x).2 hx w hw
  · obtain ⟨u, hu, hus, hη⟩ := hs x
    refine ⟨u, hu, fun w hw ↦ ?_, hη⟩
    rw [← LinearMap.smul_apply, ← map_smul]
    exact adjointAction_mem_lattice e V.isComatrix hus hw

end ClassicalLanglands.BunG.TwoChartTorsor
