import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles
import Canon.Lemmas.MainEquivalence.OpenCell.Minors

/-!
# Translations on the edge of a Schubert variety

Let `N` be the unipotent part of the attractor of a dominant one-parameter group `l`.  If the class
of `n t^ν`, for a loop `n` in `N`, lies in the Schubert variety of `μ`, and `ν` agrees with `μ` on
the characters orthogonal to the coroots of the Levi subgroup of `l`, then `n` is an arc: the
highest parts of irreducible representations bound the poles of `n`.

## Main results

* `MainEquivalence.mem_range_of_mul_loopPoint_mem`: the unipotent factor is an arc.
-/

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The matrix coefficients of a translation. -/
theorem pointHom_loopPoint_coeffMap (l : X →+ ℤ) {V : FDComod k H} {χ : X} {v : V}
    (hv : v ∈ FDComod.weightSpace P.torus V χ) (η : V →ₗ[k] k) :
    pointHom (P.loopPoint l) (FDComod.coeffMap V η v) = HahnSeries.single (l χ) (η v) := by
  have h (t : V.carrier ⊗[k] H) : P.torus (TensorProduct.lid k H (η.rTensor H t)) =
      TensorProduct.lid k _ (η.rTensor _ (P.torus.toCoalgHom.toLinearMap.lTensor V t)) := by
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w a =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul, map_smul]
      rfl
  refine (P.loopPoint_apply l _).trans ?_
  have e : P.cocharacterHom l (FDComod.coeffMap V η v) =
    AddMonoidAlgebra.mapDomainBialgHom k l (P.torus (FDComod.coeffMap V η v)) := rfl
  rw [e, FDComod.coeffMap_apply, h, FDComod.mem_weightSpace.1 hv, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    BorelTorus.toLaurentSeries_mapDomain_single, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Unipotent factors of extremal translations are arcs.** -/
theorem mem_range_of_mul_loopPoint_mem (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N : ℕ}
    {l μ ν : X →+ ℤ} (hl : P.IsDominant l) (hμ : P.IsDominant μ)
    (hb : ρ.IsBounded N (P.loopPoint μ))
    (hν : ∀ χ : X, (∀ α ∈ P.positiveRoots, ∀ c, P.IsCoroot α c → l α = 0 → c χ = 0) → ν χ = μ χ)
    {n : LoopGroup k H k}
    (hn : ∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom n a = 0)
    (hg : ρ.IsBounded N (n * P.loopPoint ν))
    (h : ρ.loopClosedPoint N (n * P.loopPoint ν) ∈ ρ.schubertVariety P N μ) :
    n ∈ (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨χ, hχd, -, -, hχ⟩ := exists_isDominantWeight_of_isDominant hH P hl
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight D hχd
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH P hl hχ hVχ
  have hvχ : v ∈ FDComod.weightSpace P.torus V χ := hv ▸ Submodule.mem_span_singleton_self v
  have hfix : ∀ a ∈ fixedIdeal (innerAction P.torus) l, pointHom (P.loopPoint (-ν)) a = 0 :=
    fun a ha => (P.loopPoint_apply _ a).trans (by
      have e : P.cocharacterHom (-ν) a =
        AddMonoidAlgebra.mapDomainBialgHom k (-ν) (P.torus a) := rfl
      rw [e, apply_eq_zero_of_mem_fixedIdeal _ _ ha, map_zero, map_zero])
  have hr (w : V) : pointHom n⁻¹ (FDComod.coeffMap V ξ w) ∈
      (LaurentSeries.ofPowerSeriesAlgHom k k).range := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (SatakeTheory.OneLabel.pointHom_inv_mem_of_mem_schubertVariety hH hVχ hμ hb hg h ξ w)
    rw [mul_inv_rev, ← P.loopPoint_neg, pointHom_levi_mul_coeffMap hv hξv hξ hlt hfix,
      pointHom_loopPoint_coeffMap P _ hvχ, hξv, AddMonoidHom.neg_apply,
      hν χ fun α hα c hc h0 => (hχ α hα c hc).1 h0, Algebra.smul_def, mul_comm] at ha
    exact ⟨a, mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) ha⟩
  obtain ⟨m, -, hm⟩ := exists_pointsMap_eq_of_adjoin (adjoin_coeffMap_eq_top D l V hvχ
    (by rw [hξv]; exact one_ne_zero) hξ (fun i hi => by
      have h2 := lieAction_rootVec_mem D hvχ i
      by_contra h0
      have h3 := hlt (χ + R.root i) (by simpa using R.ne_zero i) fun h => h0 (by simpa [h] using h2)
      rw [map_add] at h3
      omega) fun i hi => coroot'_ne_zero_of_pos P hl hχ D hi)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)) (WeightRep.forall_pointHom_inv hn)
    (Set.forall_mem_range.2 hr)
  exact ⟨m⁻¹, by rw [map_inv]; exact inv_eq_iff_eq_inv.2 hm⟩

end MainEquivalence
