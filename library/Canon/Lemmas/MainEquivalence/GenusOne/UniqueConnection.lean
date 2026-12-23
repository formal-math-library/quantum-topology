import Canon.Lemmas.MainEquivalence.Chart.Submersive
import Canon.Lemmas.MainEquivalence.GenusOne.FlatBundle

/-!
# Bundles without infinitesimal automorphisms on a curve of genus one

If the adjoint bundle of a torsor has no first cohomology, the torsor has no deformations, and if it
has no forms, the torsor has at most one connection.  On a curve of genus one forms are sections.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.isSubmersive_of_surjective`: deformations.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.conn_eq`: connections.
* `ClassicalLanglands.BunG.TwoChartTorsor.eq_zero_of_scaledCech_eq_zero`,
  `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.surjective_scaledCech`: genus one.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {E : C.CoordinateFields}

section Adjoint

variable {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} [Algebra.FiniteType k H]
  {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}

/-- A torsor whose adjoint bundle has no forms has at most one connection. -/
theorem FamilyConnection.conn_eq (A A' : FamilyConnection E T)
    (h : ∀ v, T.scaledCech (adjointCoeff e) E.g v = 0 → v = 0) :
    A.conn₀ = A'.conn₀ ∧ A.conn₁ = A'.conn₁ := by
  let B : AdjustedConnections E T (FDComod.coact_basis (adjointComodule k H) e)
      (0 : (Fin 0 → R) →ₗ[R] T.P.rows (adjointCoeff e)) :=
    ⟨A.conn₀, A.conn₁, A.conn, A.conn, 0, A.isConnection₀, A.isConnection₁, A.isConnection,
      A.isConnection, A.isRestriction₀, A.isRestriction₁, by simp⟩
  obtain ⟨v, ⟨⟨h₀, h₁⟩, hv⟩, -⟩ := B.existsUnique_eq_add A'.isConnection₀ A'.isConnection₁
    A'.isConnection A'.isRestriction₀ A'.isRestriction₁
  obtain rfl := h v (by simpa using hv)
  exact ⟨by simp [h₀, B], by simp [h₁, B]⟩

/-- A torsor whose adjoint bundle has no first cohomology has no deformations. -/
theorem isSubmersive_of_surjective (h : Function.Surjective (T.scaledCech (adjointCoeff e) 1)) :
    IsSubmersive T := by
  intro η hη
  let φ {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B) :=
    adjointDerivation P (FDComod.coact_basis (adjointComodule k H) e)
  obtain ⟨v, hv⟩ := h ((φ T.P).symm ⟨η, hη⟩)
  refine ⟨0, (φ T.P (T.ι₀.mapRows v.1)).1, (φ T.P (T.ι₁.mapRows v.2)).1,
    ⟨?_, ?_, ⟨(φ T.P₀ v.1).1, ?_, fun a ↦ (apply_adjointDerivation _ _ _ _).symm⟩,
      ⟨(φ T.P₁ v.2).1, ?_, fun a ↦ (apply_adjointDerivation _ _ _ _).symm⟩⟩, ?_⟩
  · have h := (φ T.P (T.ι₀.mapRows v.1)).2
    exact ⟨h.leibniz, h.isEquivariant, fun b ↦ by simpa using h.apply_algebraMap b⟩
  · have h := (φ T.P (T.ι₁.mapRows v.2)).2
    exact ⟨h.leibniz, h.isEquivariant, fun b ↦ by simpa using h.apply_algebraMap b⟩
  · have h := (φ T.P₀ v.1).2
    exact ⟨h.leibniz, h.isEquivariant, fun b ↦ by simpa using h.apply_algebraMap b⟩
  · have h := (φ T.P₁ v.2).2
    exact ⟨h.leibniz, h.isEquivariant, fun b ↦ by simpa using h.apply_algebraMap b⟩
  · have h' : T.ι₀.mapRows v.1 - T.ι₁.mapRows v.2 = (φ T.P).symm ⟨η, hη⟩ := by
      rw [← hv, scaledCech_apply, show overlapUnit C R 1 = 1 from map_one _, Units.val_one,
        one_smul]
    exact congrArg Subtype.val ((map_sub (φ T.P) _ _).symm.trans
      ((congrArg (φ T.P) h').trans ((φ T.P).apply_symm_apply _)))

end Adjoint

variable {K F : Type u} [Field K] [Algebra k K] [Field F] [Algebra K F] {ψ : K ⊗[k] C.A →ₐ[K] F}
  [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [Algebra k F] [IsScalarTower k K F] {T : TwoChartTorsor H C K}

/-- **Forms on a curve of genus one**: a bundle without sections has no forms. -/
theorem eq_zero_of_scaledCech_eq_zero [CharZero k] (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {y₀ : C.A₀} {y₁ : C.A₁}
    (hy₀ : E.D₀ y₀ = 1) (hy₁ : E.D₁ y₁ = 1) (hg : genus K F = 1)
    (h : ∀ v, T.scaledCech c 1 v = 0 → v = 0) {v : T.P₀.rows c × T.P₁.rows c}
    (hv : T.scaledCech c E.g v = 0) : v = 0 := by
  have := hψ.isCurveField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hL := T.isLatticeFamily_lattice hψ hc
  obtain ⟨η, hη0, hη⟩ := exists_form_of_genus_eq_one hg
  obtain ⟨ω, hω0, hω⟩ := hψ.exists_form hy₀ hy₁
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_ne_zero hη0 ω
  obtain ⟨f⟩ := T.nonempty_ker_scaledCech_equiv_H0 hψ hc
  have he : T.toFibre₁ ψ c v.2 = ψ (1 ⊗ₜ E.g) • T.toFibre₀ ψ c v.1 := by
    have h' := congrArg (T.toFibre ψ c) hv
    rw [scaledCech_apply, map_sub, toFibre_smul, map_zero, sub_eq_zero] at h'
    exact h'.symm
  have hr : r • T.toFibre₁ ψ c v.2 ∈ H0 (T.lattice ψ c) := mem_H0.2 fun x ↦ by
    by_cases hx : (ψ (C.coord K))⁻¹ ∈ x.ring
    · refine hL.smul_mem ((hη x r).1 ?_) ((T.mem_range_toFibre₁_iff hψ hc _).1 ⟨_, rfl⟩ x hx)
      simpa using (hω x 1).1 hx
    · have hx' := (x.ring.mem_or_inv_mem (ψ (C.coord K))).resolve_right hx
      rw [he, smul_smul]
      refine hL.smul_mem ((hη x _).1 ?_) ((T.mem_range_toFibre₀_iff hψ hc _).1 ⟨_, rfl⟩ x hx')
      simpa [smul_smul, mul_comm] using (hω x 1).2 hx'
  have h0 := congrArg Subtype.val ((f.apply_symm_apply ⟨_, hr⟩).symm.trans
    (congrArg f (show f.symm ⟨_, hr⟩ = 0 from Subtype.ext (h _ (f.symm ⟨_, hr⟩).2))))
  rw [map_zero] at h0
  have h₁ : T.toFibre₁ ψ c v.2 = 0 := (smul_eq_zero_iff_right (left_ne_zero_of_smul hω0)).1 h0
  have hg' : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] K ⊗[k] C.A)).map ψ).ne_zero
  exact Prod.ext (T.toFibre₀_injective hψ hc (((smul_eq_zero_iff_right hg').1
    (he.symm.trans h₁)).trans (map_zero _).symm)) (T.toFibre₁_injective hψ hc
      (h₁.trans (map_zero _).symm))

/-- A flat bundle without sections on a curve of genus one has no first cohomology. -/
theorem FamilyConnection.surjective_scaledCech [CharZero k] (A : FamilyConnection E T)
    (hψ : TwoChartCurve.IsFunctionField ψ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {y₀ : C.A₀} {y₁ : C.A₁} (hy₀ : E.D₀ y₀ = 1)
    (hy₁ : E.D₁ y₁ = 1) (hg : genus K F = 1) (h : ∀ v, T.scaledCech c 1 v = 0 → v = 0) :
    Function.Surjective (T.scaledCech c 1) := by
  have := hψ.isCurveField
  obtain ⟨P, -, -, ⟨f⟩⟩ := T.exists_coker_scaledCech_equiv_H1 hψ hc 1
  have : FiniteDimensional K (H1 (twist (T.lattice ψ c) ((1 : ℤ) • P))) :=
    ((T.isLatticeFamily_lattice hψ hc).twist _).isFiniteFamily.2
  have := f.symm.finiteDimensional
  have h' := A.finrank_ker_scaledCech hψ hc hy₀ hy₁ hg
  rw [(LinearMap.ker_eq_bot').2 h, finrank_bot] at h'
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    (finrank_zero_iff.1 h'.symm))

end ClassicalLanglands.BunG.TwoChartTorsor
