/-
Symmetric operators with discrete spectrum in a gap about zero.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Flow

/-!
# Operators with a gap in the essential spectrum

An unbounded self-adjoint operator, given like the operators with compact resolvent by its domain
`X`, the inclusion `j` and the map `T`, has discrete spectrum in `(-g, g)`: for `|c| < g` the
shift `T - c j` is bijective unless `c` is an eigenvalue, the eigenvalues of a closed subwindow
are finitely many, and their multiplicities are finite.  On a manifold with cylindrical ends the
bound `g` comes from the model of the ends; on a closed manifold every bound will do.  Through
the resolvent map at a point of the gap the windows inside it behave as for a compact resolvent.

## Main definitions and results

* `SpectralFlow.GapResolvent`: the hypotheses.
* `SpectralFlow.CompactResolvent.gapResolvent`: operators with compact resolvent.
* `SpectralFlow.GapResolvent.spectralSubspace_eq_iSup`: windows through the resolvent map.
* `SpectralFlow.GapResolvent.finiteDimensional_spectralSubspace`: windows are finite.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

open CompactResolvent (toPMap resolventMap)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The operator `T` on the domain `X`, included by `j`, is self-adjoint with discrete spectrum
in `(-g, g)`. -/
structure GapResolvent (j T : X →L[ℝ] 𝓗) (g : ℝ) : Prop where
  /-- The inclusion of the domain is injective. -/
  injective : Function.Injective j
  /-- The operator is symmetric. -/
  symm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫
  /-- In the gap a shift without kernel is bijective. -/
  bijective_of_injective : ∀ c, |c| < g → Function.Injective (T - c • j) →
    Function.Bijective (T - c • j)
  /-- In the gap the multiplicities are finite. -/
  finite_kernel : ∀ c, |c| < g →
    FiniteDimensional ℝ (LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - c • (j : X →ₗ[ℝ] 𝓗)))
  /-- A closed subwindow of the gap has finitely many eigenvalues. -/
  finite_eigenvalues : ∀ b < g,
    {μ : ℝ | μ ∈ Icc (-b) b ∧ ¬ Function.Injective (T - μ • j)}.Finite

namespace GapResolvent

variable {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- Symmetry of the shifted operators. -/
theorem symm_sub_smul (h : GapResolvent j T g) (c : ℝ) (a b : X) :
    ⟪(T - c • j) a, j b⟫ = ⟪j a, (T - c • j) b⟫ := by
  simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h.symm a b]

/-- A smaller gap. -/
theorem mono (h : GapResolvent j T g) {g' : ℝ} (hg : g' ≤ g) : GapResolvent j T g' :=
  ⟨h.injective, h.symm, fun c hc => h.bijective_of_injective c (hc.trans_le hg),
    fun c hc => h.finite_kernel c (hc.trans_le hg), fun b hb => h.finite_eigenvalues b
        (hb.trans_le hg)⟩

/-- A window inside the gap has finitely many eigenvalues. -/
theorem finite_eigenvalues_Icc (h : GapResolvent j T g) {x y : ℝ} (hx : -g < x) (hy : y < g) :
    {μ : ℝ | μ ∈ Icc x y ∧ ¬ Function.Injective (T - μ • j)}.Finite :=
  (h.finite_eigenvalues (max (-x) y) (max_lt (by linarith) hy)).subset fun μ hμ =>
    ⟨⟨by linarith [hμ.1.1, le_max_left (-x) y], hμ.1.2.trans (le_max_right _ _)⟩, hμ.2⟩

/-- Every interval meeting the gap has a point which is no eigenvalue. -/
theorem exists_injective_Ioo (h : GapResolvent j T g) {x y : ℝ} (hx : -g ≤ x) (hy : y ≤ g)
    (hxy : x < y) : ∃ c ∈ Ioo x y, Function.Injective (T - c • j) := by
  obtain ⟨c, hc, hcn⟩ :=
      (Icc_infinite (by linarith : (2 * x + y) / 3 < (x + 2 * y) / 3)).exists_notMem_finite
    (h.finite_eigenvalues_Icc (x := (2 * x + y) / 3) (y := (x + 2 * y) / 3) (by linarith)
      (by linarith))
  exact ⟨c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, not_not.mp fun hn => hcn ⟨hc, hn⟩⟩

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- The resolvent map is self-adjoint. -/
theorem isSelfAdjoint_resolventMap (h : GapResolvent j T g) {c : ℝ}
    (hc : Function.Bijective (T - c • j)) : IsSelfAdjoint (resolventMap j T c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  obtain ⟨a, rfl⟩ := hc.2 v
  obtain ⟨b, rfl⟩ := hc.2 w
  simp only [ContinuousLinearMap.coe_coe, CompactResolvent.resolventMap_apply_sub hc]
  exact (h.symm_sub_smul c a b).symm

/-- The eigenvectors of the resolvent map for `(μ - c)⁻¹` are those of the operator for `μ`. -/
theorem eigenspace_resolventMap (h : GapResolvent j T g) {c μ : ℝ}
    (hc : Function.Bijective (T - c • j)) (hμ : μ ≠ c) :
    End.eigenspace (resolventMap j T c : End ℝ 𝓗) (μ - c)⁻¹ = eigenspace (toPMap j T) μ := by
  have hne : μ - c ≠ 0 := sub_ne_zero.mpr hμ
  have hR : ∀ a, resolventMap j T c (T a - c • j a) = j a := fun a =>
    CompactResolvent.resolventMap_apply_sub hc a
  rw [CompactResolvent.eigenspace_toPMap h.injective]
  ext v
  simp only [End.mem_eigenspace_iff, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, sub_eq_zero]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hc.2 v
    rw [_root_.sub_apply, _root_.smul_apply] at ha
    rw [← ha, hR, ha] at hv
    have hv' : v = (μ - c) • j a := by rw [hv, smul_inv_smul₀ hne]
    refine ⟨(μ - c) • a, ?_, by rw [map_smul, ← hv']⟩
    have hTa : T a = μ • j a := by
      rw [sub_eq_iff_eq_add.1 ha, hv', ← add_smul]
      ring_nf
    rw [map_smul, map_smul, hTa, smul_comm]
  · rintro ⟨a, ha, rfl⟩
    have h1 : T a - c • j a = (μ - c) • j a := by rw [ha, sub_smul]
    have h2 := hR a
    rw [h1, map_smul] at h2
    exact (inv_smul_smul₀ hne _).symm.trans (congrArg ((μ - c)⁻¹ • ·) h2)

/-- A bijective shift gives a number outside the spectrum of the resolvent map. -/
theorem notMem_spectrum_resolventMap {c μ : ℝ} (hc : Function.Bijective (T - c • j)) (hμ : μ ≠ c)
    (hb : Function.Bijective (T - μ • j)) : (μ - c)⁻¹ ∉ spectrum ℝ (resolventMap j T c) := by
  have hne : (μ - c)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hμ)
  rw [spectrum.notMem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  have heq : ∀ a, (algebraMap ℝ (𝓗 →L[ℝ] 𝓗) (μ - c)⁻¹ - resolventMap j T c) ((T - c • j) a) =
      (μ - c)⁻¹ • (T - μ • j) a := fun a => by
    rw [_root_.sub_apply, CompactResolvent.resolventMap_apply_sub hc,
      Algebra.algebraMap_eq_smul_one]
    simp only [_root_.smul_apply, one_apply_eq_self, _root_.sub_apply, smul_sub,
      smul_smul]
    rw [show (μ - c)⁻¹ * μ = (μ - c)⁻¹ * c + 1 by
      field_simp [sub_ne_zero.mpr hμ]
      ring, add_smul, one_smul]
    abel
  refine ⟨fun v w hvw => ?_, fun w => ?_⟩
  · obtain ⟨a, rfl⟩ := hc.2 v
    obtain ⟨b, rfl⟩ := hc.2 w
    rw [heq, heq] at hvw
    rw [hb.1 (smul_right_injective 𝓗 hne hvw)]
  · obtain ⟨a, ha⟩ := hb.2 ((μ - c) • w)
    exact ⟨(T - c • j) a, by rw [heq, ha, inv_smul_smul₀ (sub_ne_zero.mpr hμ)]⟩

variable {c x y : ℝ}

/-- The spectral subspace of a window above `c`, read from the resolvent map. -/
theorem spectralSubspace_eq_iSup (h : GapResolvent j T g) (hc : Function.Bijective (T - c • j))
    (hcx : c < x) (hcy : c < y) : spectralSubspace (toPMap j T) (Icc x y) =
      ⨆ ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹, End.eigenspace (resolventMap j T c : End ℝ 𝓗) ν := by
  rw [← CompactResolvent.image_inv_sub_Icc hcx hcy, iSup_image]
  refine iSup_congr fun μ => iSup_congr fun hμ => ?_
  exact (h.eigenspace_resolventMap hc (ne_of_gt (hcx.trans_le hμ.1))).symm

/-- Only finitely many spectral values of the resolvent map lie in the window of `[x, y]`. -/
theorem finite_spectrum_window (h : GapResolvent j T g) (hc : Function.Bijective (T - c • j))
    (hgc : -g ≤ c) (hcx : c < x) (hcy : c < y) (hyg : y < g) :
    {ν : ℝ | ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹ ∧ ν ∈ spectrum ℝ (resolventMap j T c)}.Finite := by
  refine ((h.finite_eigenvalues_Icc (x := x) (by linarith) hyg).image fun μ => (μ - c)⁻¹).subset ?_
  rintro ν ⟨hν, hσ⟩
  rw [← CompactResolvent.image_inv_sub_Icc hcx hcy] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  refine ⟨μ, ⟨hμ, fun hi => notMem_spectrum_resolventMap hc (ne_of_gt (hcx.trans_le hμ.1))
    (h.bijective_of_injective μ ?_ hi) hσ⟩, rfl⟩
  exact abs_lt.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩

/-- The eigenspaces of the resolvent map in the window of `[x, y]` are finite-dimensional. -/
theorem finiteDimensional_eigenspace_window (h : GapResolvent j T g)
    (hc : Function.Bijective (T - c • j)) (hgc : -g ≤ c) (hcx : c < x) (hcy : c < y) (hyg : y < g)
    {ν : ℝ} (hν : ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹) :
    FiniteDimensional ℝ (End.eigenspace (resolventMap j T c : End ℝ 𝓗) ν) := by
  rw [← CompactResolvent.image_inv_sub_Icc hcx hcy] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  rw [h.eigenspace_resolventMap hc (ne_of_gt (hcx.trans_le hμ.1)),
    CompactResolvent.eigenspace_toPMap h.injective]
  have := h.finite_kernel μ (abs_lt.2 ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)
  infer_instance

/-- A window inside the gap has a finite-dimensional spectral subspace. -/
theorem finiteDimensional_spectralSubspace (h : GapResolvent j T g) (hx : -g < x) (hy : y < g) :
    FiniteDimensional ℝ (spectralSubspace (toPMap j T) (Icc x y)) := by
  rcases lt_or_ge y x with hyx | hxy
  · have h0 : spectralSubspace (toPMap j T) (Icc x y) = ⊥ :=
      eq_bot_iff.mpr (iSup₂_le fun μ hμ => absurd (hμ.1.trans hμ.2) (not_le.mpr hyx))
    rw [h0]
    infer_instance
  obtain ⟨c, ⟨hgc, hcx⟩, hinj⟩ := h.exists_injective_Ioo le_rfl (hxy.trans hy.le) hx
  have hb := h.bijective_of_injective c (abs_lt.2 ⟨hgc, by linarith⟩) hinj
  rw [h.spectralSubspace_eq_iSup hb hcx (hcx.trans_le hxy)]
  exact ContinuousLinearMap.finiteDimensional_iSup_eigenspace
    (h.finite_spectrum_window hb hgc.le hcx (hcx.trans_le hxy) hy)
    fun ν hν => h.finiteDimensional_eigenspace_window hb hgc.le hcx (hcx.trans_le hxy) hy hν

end GapResolvent

variable [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- An operator with compact resolvent has discrete spectrum in every gap. -/
theorem CompactResolvent.gapResolvent (h : CompactResolvent j T) (g : ℝ) :
    GapResolvent j T g := by
  refine ⟨h.injective, h.symm, fun c _ => h.bijective_of_injective, fun c _ => ?_,
    fun b _ => h.finite_eigenvalues _ _⟩
  obtain ⟨c₀, hc₀, hinj⟩ := h.exists_lt_injective c
  have := ContinuousLinearMap.finite_dimensional_eigenspace
    (CompactResolvent.isCompactOperator_resolventMap h c₀) (c - c₀)⁻¹
    (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hc₀)))
  rw [CompactResolvent.eigenspace_resolventMap h (h.bijective_of_injective hinj) (ne_of_gt hc₀),
    CompactResolvent.eigenspace_toPMap h.injective] at this
  exact Module.Finite.equiv (Submodule.equivMapOfInjective _ h.injective _).symm

end SpectralFlow

end
