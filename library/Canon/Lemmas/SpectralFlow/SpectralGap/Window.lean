/-
Windows of operators with a gap in the essential spectrum.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Basic

/-!
# Windows and their stability

For a self-adjoint operator with discrete spectrum in a gap and a window `[c - r, c + r]` inside
it, the operator less the midpoint is at most `r` on the spectral subspace and at least `r` on its
orthogonal complement.  A window of an operator, in general, is a finite-dimensional space of the
domain with these two bounds and a margin; it has as many dimensions as the window has
eigenvalues, every window without eigenvalues at the ends has one, and it serves all nearby
operators, which is the stability of the count.

## Main definitions and results

* `SpectralFlow.HasWindow`: a window with a margin.
* `SpectralFlow.GapResolvent.finrank_le_eigenCount`,
  `SpectralFlow.GapResolvent.eigenCount_le_finrank`: test spaces and detecting maps.
* `SpectralFlow.HasWindow.eigenCount_eq`: the count.
* `SpectralFlow.GapResolvent.exists_hasWindow`: existence.
* `SpectralFlow.HasWindow.of_near`, `SpectralFlow.HasWindow.of_norm_sub_le`: a window serves
  nearby operators.
* `SpectralFlow.GapResolvent.eventually_eigenCount_eq`: stability.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

/-- The operator `t`, on a domain included by `k`, has the window `[c - r, c + r]` with margin
`η`, filled by the vectors of `W`. -/
structure HasWindow {Z M : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] (k t : Z →ₗ[ℝ] M) (c r η : ℝ) (W : Submodule ℝ Z) : Prop where
  /-- The space is finite-dimensional. -/
  finite : FiniteDimensional ℝ W
  /-- The inclusion is injective on the space. -/
  injOn : ∀ z ∈ W, k z = 0 → z = 0
  /-- On the space the operator less the midpoint is below the radius. -/
  inner_le : ∀ z ∈ W, ‖t z - c • k z‖ ≤ (r - η) * ‖k z‖
  /-- Outside it is above the radius. -/
  le_outer : ∀ z, k z ∈ (W.map k)ᗮ → (r + η) * ‖k z‖ ≤ ‖t z - c • k z‖

section Near

variable {Z M : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  {k t t' : Z →ₗ[ℝ] M} {c r η η' κ : ℝ} {W : Submodule ℝ Z}

/-- The bound of a change relative to the operator, seen from the midpoint. -/
private theorem norm_sub_le_of_relative (hκ : 0 ≤ κ) {z : Z}
    (h : ‖t' z - t z‖ ≤ κ * (‖t z‖ + ‖k z‖)) :
    ‖t' z - t z‖ ≤ κ * ‖t z - c • k z‖ + κ * (|c| + 1) * ‖k z‖ := by
  have h1 : ‖t z‖ ≤ ‖t z - c • k z‖ + |c| * ‖k z‖ := by
    have h2 := norm_le_norm_sub_add (t z) (c • k z)
    rwa [norm_smul, Real.norm_eq_abs] at h2
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h1 _) hκ).trans (le_of_eq ?_))
  ring

/-- **A window persists** for a relatively small change, with the same space and a smaller
margin. -/
theorem HasWindow.of_near (h : HasWindow k t c r η W) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hκ : κ * (|r| + |η| + |c| + 1) ≤ η - η')
    (hnear : ∀ z, ‖t' z - t z‖ ≤ κ * (‖t z‖ + ‖k z‖)) :
    HasWindow k t' c r η' W where
  finite := h.finite
  injOn := h.injOn
  inner_le z hz := by
    have hk := norm_nonneg (k z)
    have h1 : ‖t' z - c • k z‖ ≤ ‖t z - c • k z‖ + ‖t' z - t z‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1
      abel
    have h2 := norm_sub_le_of_relative (c := c) hκ0 (hnear z)
    have h3 := h.inner_le z hz
    have h4 := mul_le_mul_of_nonneg_left h3 hκ0
    nlinarith [le_abs_self r, neg_abs_le η, mul_le_mul_of_nonneg_right hκ hk,
      mul_nonneg (mul_nonneg hκ0 (sub_nonneg.2 (le_abs_self r))) hk,
      mul_nonneg (mul_nonneg hκ0 (show 0 ≤ |η| + η by linarith [neg_abs_le η])) hk]
  le_outer z hz := by
    have hk := norm_nonneg (k z)
    have h1 : ‖t z - c • k z‖ ≤ ‖t' z - c • k z‖ + ‖t' z - t z‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      congr 1
      abel
    have h2 := norm_sub_le_of_relative (c := c) hκ0 (hnear z)
    have h3 := h.le_outer z hz
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hκ1)
    nlinarith [le_abs_self r, le_abs_self η, mul_le_mul_of_nonneg_right hκ hk,
      mul_nonneg (mul_nonneg hκ0 (sub_nonneg.2 (le_abs_self r))) hk,
      mul_nonneg (mul_nonneg hκ0 (sub_nonneg.2 (le_abs_self η))) hk]

end Near

open CompactResolvent (toPMap resolventMap equivOfBijective equivOfBijective_apply)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}

namespace GapResolvent

/-- Every vector of a spectral subspace is the image of a sum of eigenvectors in the domain. -/
theorem exists_sum_eigenvector (h : GapResolvent j T g) {s : Set ℝ} {v : 𝓗}
    (hv : v ∈ spectralSubspace (toPMap j T) s) :
    ∃ (F : Finset ℝ) (a : ℝ → X), (∀ μ ∈ F, μ ∈ s ∧ T (a μ) = μ • j (a μ)) ∧
      v = j (∑ μ ∈ F, a μ) := by
  classical
  rw [spectralSubspace, Submodule.mem_iSup_iff_exists_finsupp] at hv
  obtain ⟨f, hf, rfl⟩ := hv
  have key : ∀ μ ∈ f.support, μ ∈ s ∧ ∃ a, T a = μ • j a ∧ j a = f μ := by
    intro μ hμ
    have h0 : f μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    have hs : μ ∈ s := by
      by_contra hn
      exact h0 (by simpa [hn] using hf μ)
    have he : f μ ∈ eigenspace (toPMap j T) μ := by simpa [hs] using hf μ
    rw [CompactResolvent.eigenspace_toPMap h.injective] at he
    obtain ⟨a, ha, hja⟩ := he
    exact ⟨hs, a, by simpa [sub_eq_zero] using ha, hja⟩
  choose! hs a ha hja using key
  refine ⟨f.support, a, fun μ hμ => ⟨hs μ hμ, ha μ hμ⟩, ?_⟩
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun μ hμ => (hja μ hμ).symm

/-- **On the spectral subspace of a window** the operator less the midpoint is at most the
radius. -/
theorem norm_sub_smul_le_of_mem_window (h : GapResolvent j T g) {c r : ℝ} {a : X}
    (ha : j a ∈ spectralSubspace (toPMap j T) (Icc (c - r) (c + r))) :
    ‖T a - c • j a‖ ≤ |r| * ‖j a‖ := by
  classical
  obtain ⟨F, b, hb, hab⟩ := h.exists_sum_eigenvector ha
  obtain rfl := h.injective hab
  have e1 : T (∑ μ ∈ F, b μ) - c • j (∑ μ ∈ F, b μ) = ∑ μ ∈ F, (μ - c) • j (b μ) := by
    rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ hμ => by rw [(hb μ hμ).2, sub_smul]
  have horth : ∀ g : ℝ → ℝ, ⟪∑ μ ∈ F, g μ • j (b μ), ∑ μ ∈ F, g μ • j (b μ)⟫ =
      ∑ μ ∈ F, g μ ^ 2 * ‖j (b μ)‖ ^ 2 := fun g => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [inner_sum, Finset.sum_eq_single μ (fun ν hν hne => ?_) fun hn => absurd hμ hn,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc, sq
          (g μ)]
    rw [real_inner_smul_left, real_inner_smul_right,
      CompactResolvent.inner_eq_zero_of_apply_eq_smul h.symm (hb μ hμ).2 (hb ν hν).2 hne.symm,
          mul_zero, mul_zero]
  have e2 : j (∑ μ ∈ F, b μ) = ∑ μ ∈ F, (1 : ℝ) • j (b μ) := by simp
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e1, e2, horth, horth,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [one_pow, one_mul, sq_abs]
  refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (sq_nonneg _)
  obtain ⟨h1, h2⟩ := (hb μ hμ).1
  exact abs_le.2 ⟨by linarith [le_abs_self r], by linarith [le_abs_self r]⟩

/-- **Detecting maps**: a map into a finite-dimensional space on whose kernel the operator less
the midpoint exceeds the radius bounds the number of eigenvalues in the window. -/
theorem eigenCount_le_finrank (h : GapResolvent j T g) {N : Type*} [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ N] (P : X →ₗ[ℝ] N) {c r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ a, P a = 0 → a ≠ 0 → r * ‖j a‖ < ‖T a - c • j a‖) :
    eigenCount (toPMap j T) (Icc (c - r) (c + r)) ≤ finrank ℝ N := by
  set L := spectralSubspace (toPMap j T) (Icc (c - r) (c + r))
  set U : Submodule ℝ X := L.comap (j : X →ₗ[ℝ] 𝓗)
  have hmap : U.map (j : X →ₗ[ℝ] 𝓗) = L := by
    refine Submodule.map_comap_eq_self fun v hv => ?_
    obtain ⟨F, b, -, rfl⟩ := h.exists_sum_eigenvector hv
    exact LinearMap.mem_range_self _ _
  have e : eigenCount (toPMap j T) (Icc (c - r) (c + r)) = finrank ℝ U := by
    rw [(Submodule.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) h.injective U).finrank_eq, hmap]
    rfl
  rw [e]
  refine LinearMap.finrank_le_finrank_of_injective (f := P ∘ₗ U.subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra hne
  have h1 := h.norm_sub_smul_le_of_mem_window (a := (a : X)) a.2
  rw [abs_of_nonneg hr] at h1
  exact absurd (hP a ha fun h0 => hne (Subtype.ext h0)) (not_lt.2 h1)

variable [CompleteSpace X] [CompleteSpace 𝓗]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Between two radii there is one whose two levels are no eigenvalues. -/
theorem exists_radius_injective (h : GapResolvent j T g) (c : ℝ) {ρ r : ℝ} (hρ : 0 ≤ ρ)
    (hρr : ρ < r) (hgr : |c| + r ≤ g) :
    ∃ s, ρ < s ∧ s < r ∧ Function.Injective (T - (c - s) • j) ∧
      Function.Injective (T - (c + s) • j) := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 (le_refl |c|)
  set m := (ρ + r) / 2 with hm
  obtain ⟨s, hs, hsn⟩ := (Ioo_infinite (show ρ < m by linarith)).exists_notMem_finite
    (((h.finite_eigenvalues_Icc (x := c - m) (y := c - ρ) (by linarith) (by linarith)).image
        fun μ => c - μ).union
      ((h.finite_eigenvalues_Icc (x := c + ρ) (y := c + m) (by linarith) (by linarith)).image
        fun μ => μ - c))
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hsn
  exact ⟨s, hs.1, by linarith [hs.2],
    not_not.mp fun hn => hsn.1 (c - s) ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hn⟩ (by ring),
    not_not.mp fun hn => hsn.2 (c + s) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hn⟩ (by ring)⟩

/-- The bound on the complement of a window whose ends are no eigenvalues. -/
private theorem le_norm_sub_smul_aux (h : GapResolvent j T g) {c r : ℝ} (hr : 0 < r)
    (hgr : |c| + r < g)
    (hx : Function.Injective (T - (c - r) • j)) (hy : Function.Injective (T - (c + r) • j))
    {a : X} (ha : j a ∈ (spectralSubspace (toPMap j T) (Icc (c - r) (c + r)))ᗮ) :
    r * ‖j a‖ ≤ ‖T a - c • j a‖ := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 (le_refl |c|)
  obtain ⟨c₀, ⟨hgc, hc₀⟩, hinj⟩ := h.exists_injective_Ioo (x := -g) (y := c - r) le_rfl
    (by linarith) (by linarith)
  have hb := h.bijective_of_injective c₀ (abs_lt.2 ⟨hgc, by linarith⟩) hinj
  have hcy : c₀ < c + r := by linarith
  obtain ⟨ρ, hρ, hout⟩ := ContinuousLinearMap.exists_lt_forall_le_norm_apply_sub_smul
    (h.isSelfAdjoint_resolventMap hb)
    (inv_strictAnti₀ (sub_pos.mpr hc₀) (by linarith) : (c + r - c₀)⁻¹ < (c - r - c₀)⁻¹)
    (notMem_spectrum_resolventMap hb (ne_of_gt hcy)
      (h.bijective_of_injective _ (abs_lt.2 ⟨by linarith, by linarith⟩) hy))
    (notMem_spectrum_resolventMap hb (ne_of_gt hc₀)
      (h.bijective_of_injective _ (abs_lt.2 ⟨by linarith, by linarith⟩) hx))
    (h.finite_spectrum_window hb hgc.le hc₀ hcy (by linarith))
    fun ν hν => h.finiteDimensional_eigenspace_window hb hgc.le hc₀ hcy (by linarith) hν
  set f : 𝓗 := T a - c₀ • j a with hf
  have hKf : resolventMap j T c₀ f = j a := CompactResolvent.resolventMap_apply_sub hb a
  have hfo : f ∈ (spectralSubspace (toPMap j T) (Icc (c - r) (c + r)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨F, b, hF, rfl⟩ := h.exists_sum_eigenvector hw
    rw [map_sum, sum_inner]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have h0 : ⟪j (b μ), j a⟫ = 0 := (Submodule.mem_orthogonal _ _).1 ha _
      (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem (hF μ hμ).1 (by
        rw [CompactResolvent.eigenspace_toPMap h.injective]
        exact ⟨b μ, by simp [(hF μ hμ).2], rfl⟩)))
    rw [hf, inner_sub_right, ← h.symm, (hF μ hμ).2, real_inner_smul_left, real_inner_smul_right,
      h0, mul_zero, mul_zero, sub_zero]
  rw [h.spectralSubspace_eq_iSup hb hc₀ hcy] at hfo
  have hm := hout f hfo
  rw [hKf] at hm
  set α := c - r - c₀ with hα
  set β := c + r - c₀ with hβ
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hR : 0 ≤ (α⁻¹ - β⁻¹) / 2 := by
    linarith [inv_anti₀ hα0 (by linarith : α ≤ β)]
  have h1 : ((α⁻¹ - β⁻¹) / 2 * ‖f‖) ^ 2 ≤ ‖j a - ((β⁻¹ + α⁻¹) / 2) • f‖ ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg hR (norm_nonneg _)) ?_ 2
    simpa using (mul_le_mul_of_nonneg_right hρ.le (norm_nonneg f)).trans hm
  have e : T a - c • j a = f - (c - c₀) • j a := by
    rw [hf, sub_smul]
    abel
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [e, norm_sub_sq_real, mul_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]
  rw [norm_sub_sq_real, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm f (j a)] at h1
  have h2 : 0 ≤ ‖j a‖ ^ 2 - (α⁻¹ + β⁻¹) * ⟪f, j a⟫ + α⁻¹ * β⁻¹ * ‖f‖ ^ 2 := by nlinarith
  have h3 := mul_nonneg (mul_pos hα0 hβ0).le h2
  have e2 : α * β * (‖j a‖ ^ 2 - (α⁻¹ + β⁻¹) * ⟪f, j a⟫ + α⁻¹ * β⁻¹ * ‖f‖ ^ 2) =
      α * β * ‖j a‖ ^ 2 - (α + β) * ⟪f, j a⟫ + ‖f‖ ^ 2 := by
    field_simp
    ring
  rw [e2] at h3
  nlinarith

/-- **On the orthogonal complement of a window** the operator less the midpoint is at least the
radius. -/
theorem le_norm_sub_smul_of_orthogonal (h : GapResolvent j T g) {c r : ℝ} (hgr : |c| + r ≤ g)
    {a : X} (ha : j a ∈ (spectralSubspace (toPMap j T) (Icc (c - r) (c + r)))ᗮ) :
    r * ‖j a‖ ≤ ‖T a - c • j a‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hr : 0 < r := by
    by_contra h0
    nlinarith [norm_nonneg (T a - c • j a), norm_nonneg (j a)]
  have hja : 0 < ‖j a‖ := by
    by_contra h0
    nlinarith [norm_nonneg (T a - c • j a), norm_nonneg (j a)]
  obtain ⟨s, hs, hsr, hx, hy⟩ := h.exists_radius_injective c (le_max_right _ _)
    (max_lt ((div_lt_iff₀ hja).2 hlt) hr : max (‖T a - c • j a‖ / ‖j a‖) 0 < r) hgr
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
  have hlt' : ‖T a - c • j a‖ < s * ‖j a‖ :=
    (div_lt_iff₀ hja).1 ((le_max_left _ _).trans_lt hs)
  refine absurd (h.le_norm_sub_smul_aux hs0 (by linarith) hx hy (Submodule.orthogonal_le
    (spectralSubspace_mono _ (Icc_subset_Icc (by linarith) (by linarith))) ha)) (not_le.2 hlt')

/-- **Test spaces**: a space on which the operator less the midpoint is less than the radius has
no more dimensions than the window has eigenvalues. -/
theorem finrank_le_eigenCount (h : GapResolvent j T g) {U : Submodule ℝ X} {c ρ r : ℝ}
    (hρr : ρ < r) (hgr : |c| + r < g) (hU : ∀ a ∈ U, ‖T a - c • j a‖ ≤ ρ * ‖j a‖) :
    finrank ℝ U ≤ eigenCount (toPMap j T) (Icc (c - r) (c + r)) := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 (le_refl |c|)
  set L := spectralSubspace (toPMap j T) (Icc (c - r) (c + r))
  have : FiniteDimensional ℝ L :=
    h.finiteDimensional_spectralSubspace (by linarith) (by linarith)
  set f : U →ₗ[ℝ] L := (L.orthogonalProjectionOnto : 𝓗 →ₗ[ℝ] L) ∘ₗ (j : X →ₗ[ℝ] 𝓗) ∘ₗ U.subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
  have hle := h.le_norm_sub_smul_of_orthogonal hgr.le
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ha : j (a : X) ∈ Lᗮ)
  have h0 : ‖j (a : X)‖ ≤ 0 := by nlinarith [hU _ a.2, norm_nonneg (j (a : X))]
  exact Subtype.ext (h.injective ((norm_le_zero_iff.1 h0).trans (map_zero j).symm))

/-- **Every window without eigenvalues at its ends has a margin.** -/
theorem exists_hasWindow (h : GapResolvent j T g) {c r : ℝ} (hr : 0 < r) (hgr : |c| + r < g)
    (hx : Function.Injective (T - (c - r) • j)) (hy : Function.Injective (T - (c + r) • j)) :
    ∃ η > 0, ∃ W : Submodule ℝ X,
      HasWindow (j : X →ₗ[ℝ] 𝓗) (T : X →ₗ[ℝ] 𝓗) c r η W := by
  obtain ⟨hc1, hc2⟩ := abs_le.1 (le_refl |c|)
  set R := (g - |c| + r) / 2 with hR
  set S := {μ : ℝ | μ ∈ Icc (c - R) (c + R) ∧ ¬ Function.Injective (T - μ • j)}
  have hS : S.Finite := h.finite_eigenvalues_Icc (by linarith) (by linarith)
  have hev : ∀ μ ∈ S, ∀ᶠ η in 𝓝[>] (0 : ℝ), η < |(|μ - c| - r)| := fun μ hμ => by
    refine nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 fun he => hμ.2 ?_)))
    rcases (abs_eq hr.le).1 he with e | e
    · rwa [show μ = c + r by linarith]
    · rwa [show μ = c - r by linarith]
  have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < R - r :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨η, ⟨hη, hηr, hηR⟩, hη0⟩ :=
    (((hS.eventually_all.2 hev).and (hev₁.and hev₂)).and self_mem_nhdsWithin).exists
  replace hη0 : (0 : ℝ) < η := hη0
  replace hηr : η < r := hηr
  replace hηR : η < R - r := hηR
  set L := spectralSubspace (toPMap j T) (Icc (c - (r - η)) (c + (r - η))) with hL
  have hwide : spectralSubspace (toPMap j T) (Icc (c - (r + η)) (c + (r + η))) = L := by
    refine spectralSubspace_eq_of_subset _ (Icc_subset_Icc (by linarith) (by linarith))
      fun μ hμ hne => (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).2
        (not_not.1 fun hn => ?_)
    have h1 := hη μ ⟨⟨by linarith [hμ.1], by linarith [hμ.2]⟩, hn⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hne
    have h2 : |μ - c| ≤ r + η := abs_le.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    have h3 : r - η ≤ |μ - c| := by
      rcases hne with hne | hne
      · linarith [neg_le_abs (μ - c)]
      · linarith [le_abs_self (μ - c)]
    exact absurd h1 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
  set W : Submodule ℝ X := L.comap (j : X →ₗ[ℝ] 𝓗)
  have hmap : W.map (j : X →ₗ[ℝ] 𝓗) = L := by
    refine Submodule.map_comap_eq_self fun v hv => ?_
    obtain ⟨F, b, -, rfl⟩ := h.exists_sum_eigenvector hv
    exact LinearMap.mem_range_self _ _
  have := h.finiteDimensional_spectralSubspace (x := c - (r - η)) (y := c + (r - η))
    (by linarith) (by linarith)
  refine ⟨η, hη0, W, ?_, fun z _ hz => h.injective (hz.trans (map_zero j).symm), fun z hz => ?_,
    fun z hz => ?_⟩
  · have : FiniteDimensional ℝ (W.map (j : X →ₗ[ℝ] 𝓗)) := hmap ▸ this
    exact Module.Finite.equiv (Submodule.equivMapOfInjective _ h.injective W).symm
  · have h1 := h.norm_sub_smul_le_of_mem_window (c := c) (r := r - η) hz
    rwa [abs_of_nonneg (by linarith)] at h1
  · rw [hmap, ← hwide] at hz
    exact h.le_norm_sub_smul_of_orthogonal (by linarith) hz

/-- A window has no eigenvalues of nearby operators at an end which is none. -/
theorem eventually_injective (h : GapResolvent j T g) {ι : Type*} {l : Filter ι}
    {F : ι → X →L[ℝ] 𝓗} (hF : Tendsto F l (𝓝 T)) {c : ℝ} (hcg : |c| < g)
    (hc : Function.Injective (T - c • j)) : ∀ᶠ i in l, Function.Injective (F i - c • j) :=
  (CompactResolvent.eventually_bijective_and_tendsto hF (h.bijective_of_injective c hcg hc)).1.mono
    fun _ hi => hi.1

/-- The a priori inequality from one point of the gap. -/
theorem exists_norm_le (h : GapResolvent j T g) (hg : 0 < g) :
    ∃ C, 0 ≤ C ∧ ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖) := by
  obtain ⟨c, ⟨hc1, hc2⟩, hinj⟩ :=
    h.exists_injective_Ioo (x := -g) (y := g) le_rfl le_rfl (by linarith)
  set e := equivOfBijective (h.bijective_of_injective c (abs_lt.2 ⟨hc1, hc2⟩) hinj)
  refine ⟨‖(e.symm : 𝓗 →L[ℝ] X)‖ * (1 + |c|), by positivity, fun a => ?_⟩
  have h1 : ‖e a‖ ≤ (1 + |c|) * (‖T a‖ + ‖j a‖) := by
    simp only [e, equivOfBijective_apply, _root_.sub_apply, _root_.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (T a), norm_nonneg (j a), abs_nonneg c]
  have h2 := (e.symm : 𝓗 →L[ℝ] X).le_opNorm (e a)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h2
  rw [mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

end GapResolvent

namespace HasWindow

variable [CompleteSpace X] [CompleteSpace 𝓗] {c r η : ℝ} {W : Submodule ℝ X}
  (hW : HasWindow (j : X →ₗ[ℝ] 𝓗) (T : X →ₗ[ℝ] 𝓗) c r η W)

include hW

/-- **The dimension of a window** is the number of its eigenvalues. -/
theorem eigenCount_eq (h : GapResolvent j T g) (hη : 0 < η) (hr : 0 ≤ r) (hgr : |c| + r < g) :
    eigenCount (toPMap j T) (Icc (c - r) (c + r)) = finrank ℝ W := by
  have := hW.finite
  refine le_antisymm ?_ (h.finrank_le_eigenCount (by linarith) hgr fun a ha => hW.inner_le a ha)
  set P : X →ₗ[ℝ] W.map (j : X →ₗ[ℝ] 𝓗) :=
    ((W.map (j : X →ₗ[ℝ] 𝓗)).orthogonalProjectionOnto : 𝓗 →ₗ[ℝ] _) ∘ₗ (j : X →ₗ[ℝ] 𝓗)
  refine (h.eigenCount_le_finrank P hr fun a ha ha0 => ?_).trans (Submodule.finrank_map_le _ _)
  have h1 := hW.le_outer a (Submodule.orthogonalProjectionOnto_eq_zero_iff.1 ha)
  have h2 : 0 < ‖j a‖ :=
    norm_pos_iff.2 fun h0 => ha0 (h.injective (h0.trans (map_zero j).symm))
  simp only [ContinuousLinearMap.coe_coe] at h1
  nlinarith

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- **A window serves nearby operators**: the domain norm is bounded by the operator. -/
theorem of_norm_sub_le {T' : X →L[ℝ] 𝓗} {C d : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖)) (hd : 0 ≤ d) (hT' : ‖T' - T‖ ≤ d) (hη : 0 ≤ η)
    (hηr : η ≤ r) (hsmall : d * C * (r + η + |c| + 1) ≤ η / 2) :
    HasWindow (j : X →ₗ[ℝ] 𝓗) (T' : X →ₗ[ℝ] 𝓗) c r (η / 2) W := by
  refine hW.of_near (mul_nonneg hd hC) (by nlinarith [abs_nonneg c, mul_nonneg hd hC]) ?_
    fun z => ?_
  · rw [abs_of_nonneg (hη.trans hηr), abs_of_nonneg hη]
    linarith
  · show ‖T' z - T z‖ ≤ d * C * (‖T z‖ + ‖j z‖)
    rw [← _root_.sub_apply, mul_assoc]
    exact ((T' - T).le_opNorm z).trans (mul_le_mul hT' (hb z) (norm_nonneg _) hd)

end HasWindow

/-- **Stability of windows**: the number of eigenvalues in `[x, y]` is locally constant when
`x` and `y` are no eigenvalues. -/
theorem GapResolvent.eventually_eigenCount_eq [CompleteSpace X] [CompleteSpace 𝓗]
    (h : GapResolvent j T g) {ι : Type*} {l : Filter ι} {F : ι → X →L[ℝ] 𝓗}
    (hF : Tendsto F l (𝓝 T)) (hFc : ∀ᶠ i in l, GapResolvent j (F i) g) {x y : ℝ}
    (hxg : -g < x) (hyg : y < g) (hx : Function.Injective (T - x • j))
    (hy : Function.Injective (T - y • j)) :
    ∀ᶠ i in l, eigenCount (toPMap j (F i)) (Icc x y) = eigenCount (toPMap j T) (Icc x y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact .of_forall fun i => by
      have he : ∀ S : 𝓗 →ₗ.[ℝ] 𝓗, spectralSubspace S (Icc x y) = ⊥ := fun S =>
        eq_bot_iff.mpr (iSup₂_le fun μ hμ => absurd (hμ.1.trans hμ.2) (not_le.mpr hyx))
      rw [eigenCount, eigenCount, he, he]
  · filter_upwards [h.eventually_injective hF (abs_lt.2 ⟨hxg, hyg⟩) hx, hFc] with i hi hic
    unfold eigenCount
    rw [spectralSubspace_Icc_self, spectralSubspace_Icc_self,
      (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).mpr hx,
      (CompactResolvent.eigenspace_toPMap_eq_bot_iff h.injective).mpr hi]
  set c := (x + y) / 2 with hc
  set r := (y - x) / 2 with hrd
  have e1 : c - r = x := by rw [hc, hrd]; ring
  have e2 : c + r = y := by rw [hc, hrd]; ring
  have hr : 0 < r := by rw [hrd]; linarith
  have hgr : |c| + r < g := by
    have : |c| < g - r := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  rw [← e1] at hx
  rw [← e2] at hy
  obtain ⟨η₀, hη₀, W, hW⟩ := h.exists_hasWindow hr hgr hx hy
  set η := min η₀ r
  have hη : 0 < η := lt_min hη₀ hr
  have hW' : HasWindow (j : X →ₗ[ℝ] 𝓗) (T : X →ₗ[ℝ] 𝓗) c r η W :=
    ⟨hW.finite, hW.injOn, fun z hz => (hW.inner_le z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left η₀ r]) (norm_nonneg _)),
    fun z hz => le_trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left η₀ r])
        (norm_nonneg _))
      (hW.le_outer z hz)⟩
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le (by linarith [abs_nonneg c])
  have hd : Tendsto (fun i => ‖F i - T‖ * C * (r + η + |c| + 1)) l (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hF).mul_const C).mul_const (r + η + |c| + 1)
  filter_upwards [hd.eventually (ge_mem_nhds (half_pos hη)), hFc] with i hi hic
  rw [← e1, ← e2, hW'.eigenCount_eq h hη hr.le hgr,
    (hW'.of_norm_sub_le hC0 hC (norm_nonneg _) le_rfl hη.le (min_le_right _ _) hi).eigenCount_eq
      hic (half_pos hη) hr.le hgr]

end SpectralFlow

end
