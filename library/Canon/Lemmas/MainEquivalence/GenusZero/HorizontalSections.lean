import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SplitRows
import Canon.Lemmas.MainEquivalence.CurveBundle.LieSections
import Canon.Lemmas.MainEquivalence.GenusOne.FlatBundle

/-!
# Horizontal sections in genus zero

On a curve of genus zero the adjoint bundle of a torsor under a semisimple group has more sections
than forms with values in it. So if the torsor has a connection, some section is horizontal.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_horizontal_of_genus_eq_zero`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (rowsDerivative rowsDerivativeLinear)

universe u

/-- **More sections than forms.** A linear map from the sections of a bundle to the forms with
values in it has a kernel if the bundle is its own dual and the Euler characteristic is positive. -/
theorem CurveField.IsLatticeFamily.exists_apply_eq_zero {k K V : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Field K] [Algebra k K] [IsCurveField k K] [AddCommGroup V] [Module k V]
    [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (hχ : 0 < chi L) {S : Type*} [AddCommGroup S] [Module k S] (e : S ≃ₗ[k] H0 L)
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {η : Ω[K⁄k]} (hη : η ≠ 0)
    (f : S →ₗ[k] V) (hf : ∀ v x, ∀ w ∈ L x, B (f v) w • η ∈ regularForms x) :
    ∃ v ≠ 0, f v = 0 := by
  let Φ : S →ₗ[k] dualForms L :=
    { toFun v := ⟨(B (f v)).smulRight η, fun x w hw => hf v x w hw⟩
      map_add' v w := Subtype.ext (LinearMap.ext fun u => by simp [add_smul])
      map_smul' r v := Subtype.ext (LinearMap.ext fun u => by
        change B (f (r • v)) u • η = r • B (f v) u • η
        rw [map_smul, ← algebraMap_smul K r (f v), map_smul, LinearMap.smul_apply, smul_assoc,
          algebraMap_smul]) }
  by_contra! hcon
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hv0
    exact hcon v hv0 (hB.1 _ fun w =>
      (smul_eq_zero.1 (LinearMap.congr_fun (congrArg Subtype.val hv) w)).resolve_right hη)
  have := finiteDimensional_dualForms hL
  have h1 := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [finrank_dualForms hL, e.finrank_eq] at h1
  rw [chi] at hχ
  omega

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} [Field K]
  [Algebra k K] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  {ψ : K ⊗[k] C.A →ₐ[K] F} {E : C.CoordinateFields} {n : ℕ} {c : Fin n → Fin n → H}
  (T : TwoChartTorsor H C K)

/-- Scalars of the ground field act at the generic point as on the second chart. -/
theorem toFibre₁_smul_base (r : K) (v : T.P₁.rows c) :
    T.toFibre₁ ψ c (r • v) = r • T.toFibre₁ ψ c v := by
  refine (T.toFibre₁_smul ψ (algebraMap K _ r) v).trans ?_
  rw [(C.res₁ K).commutes, ψ.commutes, algebraMap_smul]

/-- A global section has the same value at the generic point on both charts. -/
theorem toFibre₀_eq_toFibre₁ [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
    [IsDedekindDomain (K ⊗[k] C.A₁)] (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) {s : T.P₀.rows c × T.P₁.rows c}
    (hs : T.scaledCech c 1 s = 0) : T.toFibre₀ ψ c s.1 = T.toFibre₁ ψ c s.2 := by
  rw [← (T.toFibre_injective hψ hc).eq_iff, scaledCech_apply, val_overlapUnit,
    Units.val_one, ← Algebra.TensorProduct.one_def, one_smul, map_sub, map_zero, sub_eq_zero] at hs
  exact hs

/-- The derivatives of a section agree up to the ratio of the fields. -/
theorem FamilyConnection.toFibre_rowsDerivative {T : TwoChartTorsor H C K}
    (K₀ : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
    {v : T.P₀.rows c} {w : T.P₁.rows c} (h : T.toFibre₀ ψ c v = T.toFibre₁ ψ c w) :
    ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ c (rowsDerivative K₀.conn₀ K₀.isConnection₀.isEquivariant v) =
      T.toFibre₁ ψ c (rowsDerivative K₀.conn₁ K₀.isConnection₁.isEquivariant w) := by
  have h1 : T.ι₀.mapRows v = T.ι₁.mapRows w := T.toFibre_injective hψ hc h
  have h2 := AffineTorsor.Hom.mapRows_rowsDerivative K₀.conn₀ K₀.isConnection₀.isEquivariant
    K₀.isConnection.isEquivariant K₀.isRestriction₀ v
  have h3 := AffineTorsor.Hom.mapRows_rowsDerivative K₀.conn₁ K₀.isConnection₁.isEquivariant
    K₀.isConnection.isEquivariant K₀.isRestriction₁ w
  have h4 := congrArg (T.toFibre ψ c) (h2.symm.trans ((congrArg _ h1).trans h3))
  rwa [toFibre_smul, one_smul] at h4

variable {T} [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [Algebra.FiniteType k H] [CharZero k] {d : ℕ}
  {e : Basis (Fin d) k (adjointComodule k H)}

/-- **In genus zero there are horizontal sections** of the adjoint bundle of a torsor with a
connection under a semisimple group. -/
theorem FamilyConnection.exists_horizontal_of_genus_eq_zero
    [LieAlgebra.IsKilling k (PointDerivation k H)] (K₀ : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ)
    (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) e)).det = 1) {y₀ : C.A₀} {y₁ : C.A₁}
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hg : genus K F = 0) (hd : 0 < d) :
    ∃ s, s ≠ 0 ∧ T.scaledCech (adjointCoeff e) 1 s = 0 ∧
      rowsDerivative K₀.conn₀ K₀.isConnection₀.isEquivariant s.1 = 0 ∧
      rowsDerivative K₀.conn₁ K₀.isConnection₁.isEquivariant s.2 = 0 := by
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hc := FDComod.isComatrix_coeff (adjointComodule k H) e
  have hc' : FDComod.IsComatrix (k := k) (adjointCoeff e) := hc.transpose_antipode
  have hL := T.isLatticeFamily_lattice hψ hc'
  have := isKilling_fibre (T := T) (ψ := ψ) (e := e)
  have hχ : chi (T.lattice ψ (adjointCoeff e)) = d * (1 - genus K F : ℤ) :=
    T.chi_lattice hψ hc' (hc.det_transpose_antipode hdet)
  obtain ⟨η, hη, h⟩ := hψ.exists_form hy₀ hy₁
  have hg0 : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨ε⟩ := T.nonempty_ker_scaledCech_equiv_H0 hψ hc'
  let f : LinearMap.ker (T.scaledCech (adjointCoeff e) 1) →ₗ[K] T.Fibre ψ (adjointCoeff e) :=
    { toFun s := T.toFibre₁ ψ (adjointCoeff e) (rowsDerivativeLinear K₀.isConnection₁ s.1.2)
      map_add' s t := by simp
      map_smul' r s := (congrArg (T.toFibre₁ ψ (adjointCoeff e))
        (map_smul (rowsDerivativeLinear K₀.isConnection₁) r s.1.2)).trans
          (T.toFibre₁_smul_base r _) }
  have hf (s) : ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ (adjointCoeff e)
      (rowsDerivative K₀.conn₀ K₀.isConnection₀.isEquivariant s.1.1) = f s :=
    K₀.toFibre_rowsDerivative hψ hc' (T.toFibre₀_eq_toFibre₁ hψ hc' (LinearMap.mem_ker.1 s.2))
  obtain ⟨v, hv0, hv⟩ := hL.exists_apply_eq_zero
    (S := LinearMap.ker (T.scaledCech (adjointCoeff e) 1)) (by rw [hχ, hg]; simpa) ε
    (LieAlgebra.IsKilling.killingForm_nondegenerate F _) hη f fun v x w hw => by
      have hκ {u} (hu : u ∈ T.lattice ψ (adjointCoeff e) x) : killingForm F _ u w ∈ x.ring :=
        killingForm_mem_ring hL (fun _ hu _ hv => lie_mem_lattice hu hv) hu hw
      rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
      · have h1 := ((h x _).2 hx).2 (hκ ((T.mem_range_toFibre₀_iff hψ hc' _).1
          ⟨rowsDerivative K₀.conn₀ K₀.isConnection₀.isEquivariant v.1.1, rfl⟩ x hx))
        rw [mul_comm, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hf] at h1
        exact h1
      · exact ((h x _).1 hx).2 (hκ ((T.mem_range_toFibre₁_iff hψ hc' _).1 ⟨_, rfl⟩ x hx))
  refine ⟨v.1, fun h0 => hv0 (Subtype.ext h0), LinearMap.mem_ker.1 v.2, ?_, ?_⟩
  · refine T.toFibre₀_injective hψ hc' (((smul_eq_zero.1 ((hf _).trans hv)).resolve_left hg0).trans
      (map_zero _).symm)
  · exact T.toFibre₁_injective hψ hc' (hv.trans (map_zero _).symm)

end ClassicalLanglands.BunG.TwoChartTorsor
