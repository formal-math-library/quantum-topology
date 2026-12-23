/-
Crossings of zero along an affine path of regular operators.
-/
import Canon.Lemmas.SpectralFlow.RegularFamily

/-!
# Crossings of zero of regular operators

Let `T + t • B` be regular operators with `B` bounded. If none of them has a kernel for `t` in an
interval, zero stays in a gap and there is no spectral flow. If `T` has a kernel `P ⊔ Q` on which
`B` is `k` on `P` and `-k` on `Q`, then the kernel is invariant, on its orthogonal complement the
operators near `T` stay bounded below, and `P` is what crosses upwards and `Q` downwards.

## Main results

* `SpectralFlow.exists_isGapLevel_of_injective`: a family without kernels has a gap level with
  nothing in it.
* `SpectralFlow.exists_isGapLevel_crossing`: the gap level and the counts at a crossing.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- An operator that moves every vector by at least `m` times its norm has no eigenvalue in the
open window of radius `m`. -/
theorem eigenspace_eq_bot_of_le_norm {T : End ℝ S} {m μ : ℝ} (h : ∀ v, m * ‖v‖ ≤ ‖T v‖)
    (hμ : |μ| < m) : eigenspace (T.toPMap ⊤) μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have h1 := h v
  rw [mem_eigenspace_toPMap_iff.mp hv, norm_smul, Real.norm_eq_abs] at h1
  by_contra hv0
  nlinarith [norm_pos_iff.mpr hv0]

/-- A continuous family of regular operators without kernels has a gap level over a compact
interval with no eigenvalue in its window. -/
theorem exists_isGapLevel_of_injective {T : ℝ → End ℝ S} {σ τ : ℝ}
    (hreg : ∀ t ∈ Set.Icc σ τ, RegularOperator (T t))
    (hcont : ∀ t ∈ Set.Icc σ τ, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc σ τ] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖))
    (hker : ∀ t ∈ Set.Icc σ τ, eigenspace ((T t).toPMap ⊤) 0 = ⊥) :
    ∃ a, IsGapLevel (fun t => (T t).toPMap ⊤) σ τ a ∧
      ∀ t ∈ Set.Icc σ τ, eigenCount ((T t).toPMap ⊤) (Set.Icc 0 a) = 0 := by
  have key : ∀ t ∈ Set.Icc σ τ, ∃ m, 0 < m ∧
      ∀ᶠ s in 𝓝[Set.Icc σ τ] t, ∀ v, m * ‖v‖ ≤ ‖T s v‖ := by
    intro t ht
    obtain ⟨m, hm, hb⟩ := (hreg t ht).exists_pos_le_norm_sub (hker t ht)
    simp only [zero_smul, sub_zero] at hb
    refine ⟨m / (m + 2), by positivity, ?_⟩
    filter_upwards [hcont t ht (m / (2 * m + 4)) (by positivity)] with s hs v
    have h1 := norm_le_norm_add_norm_sub' (T t v) (T s v)
    rw [norm_sub_rev] at h1
    have h2 := hs v
    have h3 := hb v
    rw [div_mul_eq_mul_div] at h2 ⊢
    rw [le_div_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v, norm_nonneg (T t v), norm_nonneg (T s v)]
  choose m hm hev using key
  obtain ⟨K, hKcov⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t ht => {s | ∀ v, m t ht * ‖v‖ ≤ ‖T s v‖}) hev
  obtain ⟨a, ha, hlt⟩ : ∃ a, 0 < a ∧ ∀ i ∈ K, a < m i.1 i.2 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i, hi, hmin⟩ := K.exists_min_image (fun i => m i.1 i.2) h
      exact ⟨m i.1 i.2 / 2, half_pos (hm _ _),
        fun j hj => by linarith [hmin j hj, hm i.1 i.2]⟩
  have hbot : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a, eigenspace ((T t).toPMap ⊤) μ = ⊥ := by
    intro t ht μ hμ
    obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hKcov ht)
    exact eigenspace_eq_bot_of_le_norm hti
      (lt_of_le_of_lt (abs_le.mpr ⟨hμ.1, hμ.2⟩) (hlt i hi))
  refine ⟨a, isGapLevel_of_regularOperator ha hreg hcont fun t ht =>
    ⟨hbot t ht a ⟨by linarith, le_rfl⟩, hbot t ht (-a) ⟨le_rfl, by linarith⟩⟩, fun t ht => ?_⟩
  have : spectralSubspace ((T t).toPMap ⊤) (Set.Icc 0 a) = ⊥ :=
    iSup₂_eq_bot.mpr fun μ hμ => hbot t ht μ ⟨by linarith [hμ.1], hμ.2⟩
  rw [eigenCount, this, finrank_bot]

/-- Eigenvectors in a window lie in an invariant subspace off whose orthogonal complement the
operator is bounded below by more than the radius of the window. -/
theorem eigenspace_le_of_orthogonal_bound {T : End ℝ S} (hT : T.IsSymmetric) {U : Submodule ℝ S}
    [U.HasOrthogonalProjection] (hU : ∀ u ∈ U, T u ∈ U) {m μ : ℝ}
    (h : ∀ v ∈ Uᗮ, m * ‖v‖ ≤ ‖T v‖) (hμ : |μ| < m) : eigenspace (T.toPMap ⊤) μ ≤ U := by
  intro w hw
  obtain ⟨p, hp, q, hq, rfl⟩ := U.exists_add_mem_mem_orthogonal w
  have hw' := mem_eigenspace_toPMap_iff.mp hw
  rw [map_add, smul_add] at hw'
  have hTq : T q ∈ Uᗮ := fun d hd => by
    rw [← hT]
    exact (Submodule.mem_orthogonal U q).mp hq _ (hU d hd)
  have hz : T q - μ • q = 0 := by
    have hmem : T q - μ • q ∈ U := by
      have : T q - μ • q = μ • p - T p := by rw [sub_eq_sub_iff_add_eq_add, ← hw']; abel
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ hp) (hU p hp)
    exact (Submodule.mem_bot ℝ).mp (U.inf_orthogonal_eq_bot ▸
      Submodule.mem_inf.mpr ⟨hmem, sub_mem hTq (Submodule.smul_mem _ _ hq)⟩)
  have h1 := h q hq
  rw [sub_eq_zero.mp hz, norm_smul, Real.norm_eq_abs] at h1
  have hq0 : q = 0 := by
    by_contra hq0
    nlinarith [norm_pos_iff.mpr hq0]
  rw [hq0, add_zero]
  exact hp

/-- **A crossing.** Let the kernel of the regular operator `T` be spanned by `P` and `Q`, and let
the symmetric bounded operator `B` be `k > 0` on `P` and `-k` on `Q`. Then for small `δ` some
level is a gap level of `T + t • B` over `[-δ, δ]`, and the eigenvalues between zero and it number
`dim Q` at `-δ` and `dim P` at `δ`. -/
theorem exists_isGapLevel_crossing {T B : End ℝ S} (hreg : ∀ t : ℝ, RegularOperator (T + t • B))
    {C : ℝ} (hC : ∀ v, ‖B v‖ ≤ C * ‖v‖) {P Q : Submodule ℝ S} [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Q] {k : ℝ} (hk : 0 < k) (hP : ∀ v ∈ P, T v = 0 ∧ B v = k • v)
    (hQ : ∀ v ∈ Q, T v = 0 ∧ B v = -k • v)
    (hker : ∀ v, T v = 0 → v ∈ P ⊔ Q) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioc 0 δ₀, ∃ a,
      IsGapLevel (fun t => (T + t • B).toPMap ⊤) (-δ) δ a ∧
      eigenCount ((T + (-δ) • B).toPMap ⊤) (Set.Icc 0 a) = finrank ℝ Q ∧
      eigenCount ((T + δ • B).toPMap ⊤) (Set.Icc 0 a) = finrank ℝ P := by
  have hT : RegularOperator T := by simpa using hreg 0
  set U := P ⊔ Q with hU
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 0
  have hW : spectralSubspace (T.toPMap ⊤) (Set.Icc ((0 : ℝ) - 0) (0 + 0)) = U := by
    simp only [sub_zero, add_zero, spectralSubspace_Icc_self]
    refine le_antisymm (fun v hv => hker v (by simpa using mem_eigenspace_toPMap_iff.mp hv))
      (sup_le ?_ ?_) <;> intro v hv <;> refine mem_eigenspace_toPMap_iff.mpr ?_
    · simp [(hP v hv).1]
    · simp [(hQ v hv).1]
  rw [hW] at hb
  simp only [zero_smul, sub_zero] at hb
  have hCnn : ∀ v, ‖B v‖ ≤ |C| * ‖v‖ := fun v =>
    (hC v).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v))
  refine ⟨m / (2 * (|C| + k + 1)), by positivity, fun δ hδ => ?_⟩
  have hbound : δ * (|C| + k + 1) ≤ m / 2 := by
    have := hδ.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set a := δ * k + δ / 2 with ha
  have ha0 : 0 < a := by nlinarith [hδ.1]
  have hsplit : ∀ u ∈ U, ∃ p ∈ P, ∃ q ∈ Q, p + q = u := fun u hu => Submodule.mem_sup.mp hu
  have hperp : ∀ t ∈ Set.Icc (-δ) δ, ∀ v ∈ Uᗮ, (m - δ * |C|) * ‖v‖ ≤ ‖(T + t • B) v‖ := by
    intro t ht v hv
    have h1 := hb v hv
    have h2 : ‖(t • B) v‖ ≤ δ * |C| * ‖v‖ := by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (abs_le.mpr ⟨ht.1, ht.2⟩) (hCnn v) (norm_nonneg _) hδ.1.le
    rw [LinearMap.add_apply]
    linarith [norm_sub_norm_le (T v) (-((t • B) v)), norm_neg ((t • B) v),
      congrArg norm (sub_neg_eq_add (T v) ((t • B) v))]
  have hinv : ∀ t : ℝ, ∀ u ∈ U, (T + t • B) u ∈ U := by
    intro t u hu
    obtain ⟨p, hp, q, hq, rfl⟩ := hsplit u hu
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, (hP p hp).1, (hQ q hq).1,
      (hP p hp).2, (hQ q hq).2, smul_smul, zero_add]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left hp))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hq))
  have hin : ∀ t ∈ Set.Icc (-δ) δ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace ((T + t • B).toPMap ⊤) μ ≤ U := fun t ht μ hμ =>
    eigenspace_le_of_orthogonal_bound (hreg t).isSymmetric (hinv t) (hperp t ht)
      (lt_of_le_of_lt (abs_le.mpr ⟨hμ.1, hμ.2⟩) (by nlinarith [hδ.1, abs_nonneg C]))
  have hval : ∀ t ∈ Set.Icc (-δ) δ, ∀ μ ∈ Set.Icc (-a) a, ∀ w ∈
      eigenspace ((T + t • B).toPMap ⊤) μ, ∃ p ∈ P, ∃ q ∈ Q, p + q = w ∧
        (t * k - μ) • p = 0 ∧ (-(t * k) - μ) • q = 0 := by
    intro t ht μ hμ w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := hsplit w (hin t ht μ hμ hw)
    refine ⟨p, hp, q, hq, rfl, ?_⟩
    have h := mem_eigenspace_toPMap_iff.mp hw
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, (hP p hp).1, (hQ q hq).1,
      (hP p hp).2, (hQ q hq).2, smul_smul, zero_add, smul_add] at h
    have hs : (t * k - μ) • p = -((-(t * k) - μ) • q) := by
      linear_combination (norm := module) h
    have hperp' : ⟪p, q⟫ = 0 := by
      have := (hreg 1).isSymmetric p q
      simp only [LinearMap.add_apply, one_smul, (hP p hp).1, (hQ q hq).1, (hP p hp).2,
        (hQ q hq).2, zero_add, inner_smul_right, real_inner_smul_left, neg_mul] at this
      nlinarith
    have h1 : (t * k - μ) • p = 0 := by
      refine inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
      nth_rw 2 [hs]
      simp [real_inner_smul_left, real_inner_smul_right, hperp']
    exact ⟨h1, by rw [h1] at hs; simpa [eq_comm] using hs⟩
  have hgap : ∀ t ∈ Set.Icc (-δ) δ, ∀ μ : ℝ, |μ| = a →
      eigenspace ((T + t • B).toPMap ⊤) μ = ⊥ := by
    intro t ht μ hμ
    refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
    obtain ⟨p, -, q, -, rfl, h1, h2⟩ := hval t ht μ ⟨(abs_le.mp hμ.le).1, (abs_le.mp hμ.le).2⟩ w hw
    have hlt : |t * k| < |μ| := by
      rw [hμ, abs_mul, abs_of_pos hk]
      nlinarith [abs_le.mpr ⟨ht.1, ht.2⟩, hδ.1]
    have n1 : t * k - μ ≠ 0 := fun e => by
      rw [sub_eq_zero.mp e] at hlt
      exact lt_irrefl _ hlt
    have n2 : -(t * k) - μ ≠ 0 := fun e => by
      rw [← sub_eq_zero.mp e, abs_neg] at hlt
      exact lt_irrefl _ hlt
    rw [(smul_eq_zero.mp h1).resolve_left n1, (smul_eq_zero.mp h2).resolve_left n2, add_zero]
  refine ⟨a, isGapLevel_of_regularOperator (T := fun t => T + t • B) ha0 (fun t _ => hreg t)
    (fun t _ ε hε => ?_) fun t ht => ⟨hgap t ht a (abs_of_pos ha0), hgap t ht (-a)
      (by rw [abs_neg, abs_of_pos ha0])⟩, ?_, ?_⟩
  · have hev : ∀ᶠ s in 𝓝 t, |s - t| * |C| < ε :=
      Tendsto.eventually_lt_const hε <| by
        simpa using (((continuous_sub_right t).abs).mul_const |C|).tendsto t
    filter_upwards [nhdsWithin_le_nhds hev] with s hs v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul, Real.norm_eq_abs]
    nlinarith [hCnn v, norm_nonneg v, norm_nonneg (T v + t • B v), abs_nonneg (s - t)]
  · have : spectralSubspace ((T + (-δ) • B).toPMap ⊤) (Set.Icc 0 a) = Q := by
      refine le_antisymm (iSup₂_le fun μ hμ w hw => ?_) fun q hq =>
        eigenspace_le_spectralSubspace _ (μ := δ * k)
          (show δ * k ∈ Set.Icc 0 a from ⟨by nlinarith [hδ.1], by linarith [hδ.1]⟩)
          (mem_eigenspace_toPMap_iff.mpr (by simp [(hQ q hq).1, (hQ q hq).2, smul_smul]))
      obtain ⟨p, -, q, hq, rfl, h1, -⟩ :=
        hval (-δ) ⟨le_rfl, by linarith [hδ.1]⟩ μ ⟨by linarith [hμ.1], hμ.2⟩ w hw
      rw [(smul_eq_zero.mp h1).resolve_left (by nlinarith [hμ.1, hδ.1]), zero_add]
      exact hq
    rw [eigenCount, this]
  · have : spectralSubspace ((T + δ • B).toPMap ⊤) (Set.Icc 0 a) = P := by
      refine le_antisymm (iSup₂_le fun μ hμ w hw => ?_) fun p hp =>
        eigenspace_le_spectralSubspace _ (μ := δ * k)
          (show δ * k ∈ Set.Icc 0 a from ⟨by nlinarith [hδ.1], by linarith [hδ.1]⟩)
          (mem_eigenspace_toPMap_iff.mpr (by simp [(hP p hp).1, (hP p hp).2, smul_smul]))
      obtain ⟨p, hp, q, -, rfl, -, h2⟩ :=
        hval δ ⟨by linarith [hδ.1], le_rfl⟩ μ ⟨by linarith [hμ.1], hμ.2⟩ w hw
      rw [(smul_eq_zero.mp h2).resolve_left (by nlinarith [hμ.1, hδ.1]), add_zero]
      exact hp
    rw [eigenCount, this]

end SpectralFlow
