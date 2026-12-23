/-
Spectral flows of families with two interchanged quaternionic parts.
-/
import Canon.Lemmas.SpectralFlow.Quaternionic

/-!
# Pairs of quaternionic spaces

A space with a quaternionic structure, an involution that commutes with it and a complex structure
that anticommutes with the involution and commutes with the quaternionic one is two copies of a
quaternionic space, so its real dimension is a multiple of eight. If these four maps keep every
eigenspace of a family, eight divides the spectral flow.

## Main results

* `SpectralFlow.eight_dvd_finrank_of_anticomm`: the dimension.
* `SpectralFlow.IsSpectralFlow.eight_dvd_of_map_le`: the spectral flow.
-/

open Module

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A finite-dimensional space that is two interchanged copies of a quaternionic space has
dimension a multiple of eight. -/
theorem eight_dvd_finrank_of_anticomm {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (J K P τ : End ℝ W) (hJ : J * J = -1) (hK : K * K = -1)
    (hJK : K * J = -(J * K)) (hP : P * P = 1) (hτ : τ * τ = -1) (hPJ : P * J = J * P)
    (hPK : P * K = K * P) (hτP : τ * P = -(P * τ)) : 8 ∣ finrank ℝ W := by
  set U := LinearMap.ker (P - 1) with hU
  set U' := LinearMap.ker (P + 1) with hU'
  have hmem : ∀ v, v ∈ U ↔ P v = v := fun v => by simp [hU, sub_eq_zero]
  have hmem' : ∀ v, v ∈ U' ↔ P v = -v := fun v => by simp [hU', add_eq_zero_iff_eq_neg]
  have hPP : ∀ v, P (P v) = v := fun v => LinearMap.congr_fun hP v
  have hττ : ∀ v, τ (τ v) = -v := fun v => LinearMap.congr_fun hτ v
  have hτP' : ∀ v, τ (P v) = -P (τ v) := fun v => LinearMap.congr_fun hτP v
  have hcompl : IsCompl U U' := by
    refine ⟨Submodule.disjoint_def.mpr fun v hv hv' => ?_, codisjoint_iff.mpr ?_⟩
    · have h := ((hmem v).mp hv).symm.trans ((hmem' v).mp hv')
      have h2 : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · refine Submodule.eq_top_iff'.mpr fun v => Submodule.mem_sup.mpr
        ⟨(1 / 2 : ℝ) • (v + P v), ?_, (1 / 2 : ℝ) • (v - P v), ?_, by module⟩
      · rw [hmem, map_smul, map_add, hPP, add_comm]
      · rw [hmem', map_smul, map_sub, hPP, ← smul_neg, neg_sub]
  have hswap : finrank ℝ U = finrank ℝ U' := by
    let f : U →ₗ[ℝ] U' := τ.restrict fun v hv => (hmem' _).mpr <| by
      rw [← neg_eq_iff_eq_neg, ← hτP', (hmem v).mp hv]
    let f' : U' →ₗ[ℝ] U := τ.restrict fun v hv => (hmem _).mpr <| by
      have h := hτP' v
      rw [(hmem' v).mp hv, map_neg, neg_inj] at h
      exact h.symm
    have hf : Function.Injective f := fun v w h => Subtype.ext <| by
      have h' := congrArg τ (congrArg Subtype.val h)
      simpa [f, hττ] using h'
    have hf' : Function.Injective f' := fun v w h => Subtype.ext <| by
      have h' := congrArg τ (congrArg Subtype.val h)
      simpa [f', hττ] using h'
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
      (LinearMap.finrank_le_finrank_of_injective hf')
  have hinv : ∀ R : End ℝ W, P * R = R * P → ∀ v ∈ U, R v ∈ U := fun R hR v hv => by
    rw [hmem]
    exact (LinearMap.congr_fun hR v).trans (congrArg R ((hmem v).mp hv))
  have hfour : 4 ∣ finrank ℝ U := by
    refine four_dvd_finrank_of_anticomm (J.restrict (hinv J hPJ)) (K.restrict (hinv K hPK)) ?_ ?_ ?_
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJ v)
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hK v)
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJK v)
  obtain ⟨k, hk⟩ := hfour
  exact ⟨k, by rw [← Submodule.finrank_add_eq_of_isCompl hcompl, ← hswap, hk]; ring⟩

/-- **Two interchanged quaternionic parts.** If a quaternionic structure, a commuting involution
and a complex structure anticommuting with it keep every eigenspace of a family, eight divides
its spectral flow. -/
theorem IsSpectralFlow.eight_dvd_of_map_le {D : ℝ → (V →ₗ.[ℝ] V)} (J K P τ : End ℝ V)
    (hJ : J * J = -1) (hK : K * K = -1) (hJK : K * J = -(J * K)) (hP : P * P = 1)
    (hτ : τ * τ = -1) (hPJ : P * J = J * P) (hPK : P * K = K * P) (hτP : τ * P = -(P * τ))
    (hD : ∀ R ∈ [J, K, P, τ], ∀ t μ, (eigenspace (D t) μ).map R ≤ eigenspace (D t) μ)
    {α β : ℝ} {n : ℤ} (h : IsSpectralFlow D α β n) : (8 : ℤ) ∣ n := by
  obtain ⟨k, t, a, -, -, hstep, rfl⟩ := h.isPartitionCount
  have hS : ∀ R ∈ [J, K, P, τ], ∀ (u : ℝ) (s : Set ℝ), ∀ v ∈ spectralSubspace (D u) s,
      R v ∈ spectralSubspace (D u) s := fun R hR u s v hv => by
    have : (spectralSubspace (D u) s).map R ≤ spectralSubspace (D u) s := by
      unfold spectralSubspace
      simp only [Submodule.map_iSup]
      exact iSup₂_mono fun μ _ => hD R hR u μ
    exact this (Submodule.mem_map_of_mem hv)
  have key : ∀ (u : ℝ) (s : Set ℝ), FiniteDimensional ℝ (spectralSubspace (D u) s) →
      (8 : ℤ) ∣ (eigenCount (D u) s : ℤ) := fun u s _ => by
    refine Int.natCast_dvd_natCast.mpr (eight_dvd_finrank_of_anticomm
      (J.restrict (hS J (by simp) u s)) (K.restrict (hS K (by simp) u s))
      (P.restrict (hS P (by simp) u s)) (τ.restrict (hS τ (by simp) u s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    exacts [LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJ v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hK v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hJK v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hP v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hτ v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hPJ v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hPK v),
      LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hτP v)]
  refine Finset.dvd_sum fun i hi => ?_
  obtain ⟨hle, hgap⟩ := hstep i (Finset.mem_range.mp hi)
  have hfin : ∀ u ∈ Set.Icc (t i) (t (i + 1)),
      FiniteDimensional ℝ (spectralSubspace (D u) (Set.Icc 0 (a i))) := fun u hu =>
    have := (hgap.2 u hu).2.2.1
    Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (D u) (Set.Icc_subset_Icc (neg_nonpos.mpr hgap.1.le) le_rfl))
  exact dvd_sub (key _ _ (hfin _ (Set.right_mem_Icc.mpr hle)))
    (key _ _ (hfin _ (Set.left_mem_Icc.mpr hle)))

end SpectralFlow
