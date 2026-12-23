import Canon.Lemmas.StatementNotions.GenusOne.ChartCentraliser
import Canon.Lemmas.StatementNotions.GenusOne.GradedDepth

/-!
# Regular sequences on homomorphisms between lattices

Lemmas only: let `C` and `C'` be finitely generated projective lattices over a subring `O` of a
field. A sequence that is weakly regular on the localisation of `O` at a prime is weakly regular on
the localisation of the homomorphisms from `C` to `C'`, also if these are scaled by a constant.

## Main results

* `StatementNotions.GenusOne.isLocalizedModule_atPrime`: `atPrime` is the localisation at a prime.
* `StatementNotions.GenusOne.isWeaklyRegular_atPrime_hom`: regularity on the homomorphisms.
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R K V W : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- The localisation of a lattice at a prime. -/
theorem isLocalizedModule_atPrime [FaithfulSMul R K] (ξ : Ideal R) [ξ.IsPrime]
    (C : Submodule R W) :
    IsLocalizedModule ξ.primeCompl (Submodule.inclusion (le_atPrime ξ C)) := by
  have h0 (a : ξ.primeCompl) : algebraMap R K a ≠ 0 := fun h ↦ a.2 (by
    rw [(FaithfulSMul.algebraMap_injective R K) (h.trans (map_zero _).symm)]
    exact ξ.zero_mem)
  refine ⟨fun a ↦ (Module.End.isUnit_iff _).2 ⟨fun v w h ↦ ?_, fun ⟨w, b, hb, hw⟩ ↦ ?_⟩,
    fun ⟨w, a, ha, hw⟩ ↦ ⟨(⟨a • w, hw⟩, ⟨a, ha⟩), rfl⟩,
    fun h ↦ ⟨1, congrArg _ (Submodule.inclusion_injective _ h)⟩⟩
  · refine Subtype.ext (smul_right_injective W (h0 a) ?_)
    simpa using congrArg Subtype.val h
  · refine ⟨⟨(algebraMap R K a)⁻¹ • w, b * a, ξ.primeCompl.mul_mem hb a.2, ?_⟩, Subtype.ext ?_⟩
    · rwa [mul_smul, ← algebraMap_smul K (a : R), smul_inv_smul₀ (h0 a)]
    · change (a : R) • (algebraMap R K a)⁻¹ • w = w
      rw [← algebraMap_smul K (a : R), smul_inv_smul₀ (h0 a)]

/-- A sequence that is regular on the ring of a chart at a prime is regular there on the
homomorphisms between projective lattices. -/
theorem isWeaklyRegular_atPrime_hom [IsDomain R] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    {O : Subalgebra R K} (hO : integralClosure R K ≤ O) {C : Submodule O V} (hC : C.FG)
    [Module.Projective O C] (hCV : Submodule.span K (C : Set V) = ⊤) {C' : Submodule O W}
    (hC' : C'.FG) [Module.Projective O C'] (hCW : Submodule.span K (C' : Set W) = ⊤) {ξ : Ideal R}
    [ξ.IsPrime] {rs : List R} (h : IsWeaklyRegular (LocalizedModule ξ.primeCompl O) rs) {c : K}
    (hc : c ≠ 0) {D : Submodule R (V →ₗ[K] W)} (hD : ∀ φ, φ ∈ D ↔ ∀ v ∈ C, c • φ v ∈ C') :
    IsWeaklyRegular (atPrime ξ D) rs := by
  obtain ⟨n, l, e, hl, he, hle⟩ := exists_dualBasis_lattice hO hC hCV
  obtain ⟨n', m, f, hm, hf, hmf⟩ := exists_dualBasis_lattice hO hC' hCW
  have := isLocalizedModule_atPrime (K := K) ξ (Subalgebra.toSubmodule O)
  have h' : IsWeaklyRegular (atPrime ξ (Subalgebra.toSubmodule O)) rs :=
    ((IsLocalizedModule.iso ξ.primeCompl
      (Submodule.inclusion (le_atPrime ξ (Subalgebra.toSubmodule O)))).isWeaklyRegular_congr rs).1 h
  let s (j : Fin n × Fin n') : (V →ₗ[K] W) →ₗ[K] K := c • (m j.2 ∘ₗ LinearMap.applyₗ (e j.1))
  let p (j : Fin n × Fin n') : K →ₗ[K] V →ₗ[K] W :=
    c⁻¹ • LinearMap.toSpanSingleton K _ ((l j.1).smulRight (f j.2))
  have hs (j) : ∀ φ ∈ atPrime ξ D, s j φ ∈ atPrime ξ (Subalgebra.toSubmodule O) := fun φ ↦
    map_mem_atPrime (s j) fun φ hφ ↦ by
      have := hm j.2 _ ((hD φ).1 hφ _ (he j.1))
      rwa [map_smul] at this
  have hp (j) : ∀ y ∈ atPrime ξ (Subalgebra.toSubmodule O), p j y ∈ atPrime ξ D := fun y ↦
    map_mem_atPrime (p j) fun y hy ↦ (hD _).2 fun v hv ↦ by
      change c • c⁻¹ • y • l j.1 v • f j.2 ∈ C'
      rw [smul_inv_smul₀ hc]
      exact C'.smul_mem (⟨y, hy⟩ : O) (C'.smul_mem (⟨_, hl j.1 v hv⟩ : O) (hf j.2))
  refine isWeaklyRegular_of_sum_eq (fun j ↦ ((s j).restrictScalars R).restrict (hs j))
    (fun j ↦ ((p j).restrictScalars R).restrict (hp j)) (fun φ ↦ Subtype.ext ?_) h'
  rw [AddSubmonoidClass.coe_finsetSum]
  refine LinearMap.ext fun v ↦ ?_
  have h1 (j : Fin n × Fin n') :
      p j (s j φ) v = l j.1 v • m j.2 ((φ : V →ₗ[K] W) (e j.1)) • f j.2 := by
    change c⁻¹ • (c • m j.2 ((φ : V →ₗ[K] W) (e j.1))) • l j.1 v • f j.2 = _
    rw [smul_assoc, inv_smul_smul₀ hc, smul_comm]
  change (∑ j, p j (s j φ)) v = (φ : V →ₗ[K] W) v
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun j _ ↦ h1 j, Fintype.sum_prod_type]
  simp_rw [← Finset.smul_sum, hmf, ← map_smul, ← map_sum, hle]

end StatementNotions.GenusOne
