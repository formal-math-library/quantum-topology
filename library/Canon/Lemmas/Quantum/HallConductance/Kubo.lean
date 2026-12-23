/-
The Kubo formula at a gapped non-degenerate ground state of a smooth family of Hamiltonians.
-/
import Canon.Quantum.HallConductance
import Canon.Lemmas.LatticeDynamics.GappedVector
import Canon.Lemmas.LatticeDynamics.GapProjectionEigen
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Kubo formula at a gapped ground state

Near a parameter at which a self-adjoint family has a non-degenerate lowest eigenvalue with a gap
above it, the eigenvector extends smoothly and spans the ground space.  The derivatives of the
projection onto it are commutators with averaged derivatives of the family, so that the Kubo
formula is the expectation of the commutator of these averages.

* `LatticeDynamics.IsGappedVector.mem_span_of_eigen`: the only low eigenvector of a nearby operator.
* `LatticeDynamics.IsGappedVector.exists_contDiffAt_eigenvector`: the smooth eigenvector.
* `Quantum.HasGappedUniqueGround.exists_isGappedVector`: the ground vector.
* `Quantum.hallConductance_eq_expectation`: rank one, smoothness and the Kubo formula.
-/

open Filter Set Module
open scoped InnerProductSpace Topology ContDiff

namespace LatticeDynamics

namespace IsGappedVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {H : E →L[ℂ] E} {ψ : E} {e Δ : ℝ}

omit [FiniteDimensional ℂ E] in
/-- A vector orthogonal to the ground vector has high energy for a nearby operator. -/
theorem le_excess_of_near (h : IsGappedVector H ψ e Δ) {A : E →L[ℂ] E} (hA : ‖A - H‖ ≤ Δ / 8)
    {φ : E} (hφ : ⟪ψ, φ⟫_ℂ = 0) :
    7 * Δ / 8 * ‖φ‖ ^ 2 ≤ (⟪φ, A φ - (e : ℂ) • φ⟫_ℂ).re := by
  have hsplit : A φ - (e : ℂ) • φ = (A - H) φ + (H φ - (e : ℂ) • φ) := by
    simp only [sub_apply]
    abel
  have h2 : ‖⟪φ, (A - H) φ⟫_ℂ‖ ≤ Δ / 8 * ‖φ‖ ^ 2 :=
    (norm_inner_le_norm _ _).trans (by
      nlinarith [(A - H).le_opNorm φ, norm_nonneg φ, norm_nonneg ((A - H) φ)])
  rw [hsplit, inner_add_right, Complex.add_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm ⟪φ, (A - H) φ⟫_ℂ)).1, h.gap φ hφ]

omit [FiniteDimensional ℂ E] in
/-- The eigenvectors of a nearby self-adjoint operator for eigenvalues below the gap are multiples
of any one of them. -/
theorem mem_span_of_eigen (h : IsGappedVector H ψ e Δ) (hΔ : 0 < Δ) {A : E →L[ℂ] E}
    (hAsa : IsSelfAdjoint A) (hA : ‖A - H‖ ≤ Δ / 8) {v u : E} {a x : ℝ} (hv0 : v ≠ 0)
    (hv : A v = (a : ℂ) • v) (ha : a ≤ e + 3 * Δ / 4) (hu : A u = (x : ℂ) • u)
    (hx : x ≤ e + 3 * Δ / 4) : u ∈ Submodule.span ℂ {v} := by
  have hlow : ∀ {w : E} {y : ℝ}, A w = (y : ℂ) • w → y ≤ e + 3 * Δ / 4 → ⟪ψ, w⟫_ℂ = 0 → w = 0 := by
    intro w y hw hy hperp
    have h1 := h.le_excess_of_near hA hperp
    rw [hw, ← sub_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.coe_algebraMap,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h1
    have h2 : (y - e) * ‖w‖ ^ 2 ≤ 3 * Δ / 4 * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h3 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    simpa using h3
  have hc : ⟪ψ, v⟫_ℂ ≠ 0 := fun hc => hv0 (hlow hv ha hc)
  set d : ℂ := ⟪ψ, u⟫_ℂ / ⟪ψ, v⟫_ℂ
  refine Submodule.mem_span_singleton.2 ⟨d, ?_⟩
  have hperp : ⟪ψ, u - d • v⟫_ℂ = 0 := by
    simp [inner_sub_right, inner_smul_right, d, hc]
  suffices u - d • v = 0 from (sub_eq_zero.1 this).symm
  rcases eq_or_ne x a with rfl | hne
  · exact hlow (y := x) (by rw [map_sub, map_smul, hu, hv, smul_sub, smul_comm]) hx hperp
  · have hvu : ⟪v, u⟫_ℂ = 0 := by
      have hsym : ⟪A v, u⟫_ℂ = ⟪v, A u⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAsa v u
      rw [hv, hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
      by_contra hn
      exact hne (Complex.ofReal_injective (mul_right_cancel₀ hn hsym)).symm
    set w := d • v with hw
    have hwu : ⟪w, u⟫_ℂ = 0 := by simp [hw, inner_smul_left, hvu]
    have huw : ⟪u, w⟫_ℂ = 0 := inner_eq_zero_symm.1 hwu
    have hAw : A w = (a : ℂ) • w := by rw [hw, map_smul, hv, smul_comm]
    have h1 := h.le_excess_of_near hA hperp
    have hn : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
      simp [norm_sub_sq (𝕜 := ℂ), huw]
    have he : ⟪u - w, A (u - w) - (e : ℂ) • (u - w)⟫_ℂ =
        (((x - e) * ‖u‖ ^ 2 + (a - e) * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      simp only [map_sub, hu, hAw, inner_sub_right, inner_sub_left, inner_smul_right, huw, hwu,
        inner_self_eq_norm_sq_to_K, smul_sub, Complex.coe_algebraMap]
      push_cast
      ring
    rw [he, Complex.ofReal_re, hn] at h1
    have : ‖u - w‖ ^ 2 = 0 := by
      rw [hn]
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]
    simpa using this

/-- The gapped eigenvector of a member of a smooth family extends smoothly to eigenvectors of the
nearby members. -/
theorem exists_contDiffAt_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : X → E →L[ℂ] E} (hK : ContDiff ℝ ∞ K) {x₀ : X}
    (h : IsGappedVector (K x₀) ψ e Δ) (hΔ : 0 < Δ) :
    ∃ (v : X → E) (a : X → ℂ), ContDiffAt ℝ ∞ v x₀ ∧ v x₀ = ψ ∧ Tendsto a (𝓝 x₀) (𝓝 e) ∧
      ∀ᶠ x in 𝓝 x₀, v x ≠ 0 ∧ K x (v x) = a x • v x := by
  have := FiniteDimensional.trans ℝ ℂ E
  set R : (E →L[ℂ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  set G : X × E × ℂ → X × E × ℂ :=
    fun p => (p.1, R (K p.1) p.2.1 - p.2.2 • p.2.1, ⟪ψ, p.2.1⟫_ℂ - 1) with hG
  have hd1 : ContDiff ℝ ∞ fun p : X × E × ℂ => R (K p.1) p.2.1 :=
    (R.contDiff.comp (hK.comp contDiff_fst)).clm_apply (contDiff_fst.comp contDiff_snd)
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk ((hd1.sub ((contDiff_snd.comp contDiff_snd).smul
      (contDiff_fst.comp contDiff_snd))).prodMk
      ((contDiff_const.inner ℂ (contDiff_fst.comp contDiff_snd)).sub contDiff_const))
  set p₀ : X × E × ℂ := (x₀, ψ, (e : ℂ))
  have hf := (hGs.differentiable (by simp) p₀).hasFDerivAt
  -- the derivative, computed along lines
  have hval : ∀ q : X × E × ℂ, fderiv ℝ G p₀ q =
      (q.1, R (fderiv ℝ K x₀ q.1) ψ + R (K x₀) q.2.1 - ((e : ℂ) • q.2.1 + q.2.2 • ψ),
        ⟪ψ, q.2.1⟫_ℂ) := by
    intro q
    have hp := hasFDerivAt_id (𝕜 := ℝ) p₀
    have hv := hp.snd.fst
    have ha := hp.snd.snd
    have hKd := R.hasFDerivAt.comp p₀
      (((hK.differentiable (by simp)) x₀).hasFDerivAt.comp p₀ hp.fst)
    have hin := ((innerSL ℂ ψ).restrictScalars ℝ).hasFDerivAt.comp p₀ hv
    have hfd : HasFDerivAt G _ p₀ :=
      hp.fst.prodMk (((hKd.clm_apply hv).sub (ha.smul hv)).prodMk (hin.sub_const (1 : ℂ)))
    rw [hf.unique hfd]
    simp [p₀]
    abel
  have hinj : Function.Injective (fderiv ℝ G p₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q, w, c⟩ hq
    rw [hval] at hq
    simp only [Prod.mk_eq_zero] at hq
    obtain ⟨rfl, h1, h2⟩ := hq
    have hRz : R (K x₀) w = K x₀ w := rfl
    simp only [map_zero, zero_apply, zero_add, hRz] at h1
    have hsym : ⟪ψ, K x₀ w⟫_ℂ = ⟪K x₀ ψ, w⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.isSelfAdjoint ψ w).symm
    have hc : c = 0 := by
      have h3 := congrArg (fun z => ⟪ψ, z⟫_ℂ) h1
      simpa [inner_sub_right, inner_add_right, inner_smul_right, hsym, h.eigen, inner_smul_left,
        inner_self_eq_norm_sq_to_K, h.norm_eq_one, h2, -Complex.coe_smul] using h3
    rw [hc, zero_smul, add_zero] at h1
    have h3 := h.gap w h2
    rw [h1, inner_zero_right, Complex.zero_re] at h3
    have hw : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
    simpa [hc] using hw
  set T : (X × E × ℂ) ≃L[ℝ] X × E × ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ G p₀).toLinearMap hinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt G (T : (X × E × ℂ) →L[ℝ] X × E × ℂ) p₀ :=
    hf.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := (hGs.contDiffAt).localInverse hf' hn
  have hg : ContDiffAt ℝ ∞ g (G p₀) := (hGs.contDiffAt).to_localInverse hf' hn
  have hg0 : g (G p₀) = p₀ := (hGs.contDiffAt).localInverse_apply_image hf' hn
  have hright : ∀ᶠ y in 𝓝 (G p₀), G (g y) = y :=
    (hGs.contDiffAt.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hG0 : G p₀ = (x₀, 0, 0) := by
    simp [hG, p₀, R, h.eigen, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
  rw [hG0] at hg hright hg0
  have hι : ContDiff ℝ ∞ fun x : X => (x, (0 : E), (0 : ℂ)) :=
    contDiff_id.prodMk contDiff_const
  have hgx : ContDiffAt ℝ ∞ (fun x : X => g (x, 0, 0)) x₀ :=
    ContDiffAt.comp x₀ (g := g) hg hι.contDiffAt
  refine ⟨fun x => (g (x, 0, 0)).2.1, fun x => (g (x, 0, 0)).2.2, ?_, by simp [hg0, p₀], ?_, ?_⟩
  · exact hgx.snd.fst
  · have ht := hgx.snd.snd.continuousAt.tendsto
    simpa [hg0, p₀] using ht
  · filter_upwards [(hι.continuous.tendsto x₀).eventually hright] with x hx
    simp only [hG, Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [h1] at h2
    refine ⟨fun hz => ?_, sub_eq_zero.1 h2⟩
    rw [hz, inner_zero_right, zero_sub, neg_eq_zero] at h3
    exact one_ne_zero h3

end IsGappedVector

/-- A spectral point of an operator in finite dimension has an eigenvector. -/
theorem exists_eigenvector_of_mem_spectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {x : ℝ}
    (hx : x ∈ spectrum ℝ A) : ∃ u : E, u ≠ 0 ∧ A u = (x : ℂ) • u := by
  rw [← spectrum.preimage_algebraMap (R := ℝ) ℂ, mem_preimage, ContinuousLinearMap.spectrum_eq,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨u, hu⟩ := hx.exists_hasEigenvector
  exact ⟨u, hu.2, hu.apply_eq_smul⟩

end LatticeDynamics

namespace Quantum

open LatticeDynamics

variable {ι : Type*} [Fintype ι]

/-- A gapped unique ground state gives a gapped vector. -/
theorem HasGappedUniqueGround.exists_isGappedVector
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {Δ : ℝ}
    (hgap : HasGappedUniqueGround H Δ) :
    ∃ ψ : EuclideanSpace ℂ ι, IsGappedVector H ψ (groundEnergy H) Δ := by
  obtain ⟨-, h1, h2⟩ := hgap
  have hsa : IsSelfAdjoint H := by
    by_contra hn
    rw [groundSpace, if_neg hn, finrank_bot] at h1
    exact zero_ne_one h1
  rw [groundSpace, if_pos hsa] at h1
  obtain ⟨ψ, hψmem, hψ1⟩ :
      ∃ ψ ∈ Module.End.eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
        (groundEnergy H : ℂ),
      ‖ψ‖ = 1 := by
    obtain ⟨⟨w, hw⟩, hw0, -⟩ := finrank_eq_one_iff'.1 h1
    have hne : w ≠ 0 := fun hh => hw0 (Subtype.ext hh)
    exact ⟨(‖w‖ : ℂ)⁻¹ • w, Submodule.smul_mem _ _ hw,
      by simp [norm_smul, norm_ne_zero_iff.2 hne]⟩
  refine ⟨ψ, hsa, hψ1, Module.End.mem_eigenspace_iff.1 hψmem, fun φ hφ => ?_⟩
  have hψ0 : ψ ≠ 0 := fun h => by simp [h] at hψ1
  have hspan := (finrank_eq_one_iff_of_nonzero' (⟨ψ, hψmem⟩ :
    Module.End.eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (groundEnergy H : ℂ))
    (fun h => hψ0 (congrArg Subtype.val h))).1 h1
  have hsym : (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa
  set b := hsym.eigenvectorBasis rfl
  set r := fun i => ‖⟪b i, φ⟫_ℂ‖ ^ 2
  set a := hsym.eigenvalues rfl
  have hb : ∀ i, H (b i) = (a i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis rfl i
  have hterm : ∀ i, Δ * r i ≤ (a i - groundEnergy H) * r i := by
    intro i
    by_cases hi : a i = groundEnergy H
    · obtain ⟨c, hc⟩ := hspan ⟨b i, Module.End.mem_eigenspace_iff.2 (by
        rw [← hi]; exact hb i)⟩
      have hc' : c • ψ = b i := congrArg Subtype.val hc
      simp [r, ← hc', inner_smul_left, hφ]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := h2 (a i) (hsym.hasEigenvalue_eigenvalues rfl i) hi
      linarith
  have hnorm : ‖φ‖ ^ 2 = ∑ i, r i := (b.sum_sq_norm_inner_right φ).symm
  have hen : (⟪φ, H φ - (groundEnergy H : ℂ) • φ⟫_ℂ).re = ∑ i, (a i - groundEnergy H) * r i := by
    rw [← b.sum_inner_mul_inner φ, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ⟪b i, H φ - (groundEnergy H : ℂ) • φ⟫_ℂ =
        ((a i - groundEnergy H : ℝ) : ℂ) * ⟪b i, φ⟫_ℂ := by
      have hs : ⟪b i, H φ⟫_ℂ = ⟪H (b i), φ⟫_ℂ := (hsym (b i) φ).symm
      rw [inner_sub_right, inner_smul_right, hs, hb, inner_smul_left, Complex.conj_ofReal]
      push_cast
      ring
    rw [hi, ← inner_conj_symm φ (b i), mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, hen, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hterm i

/-- Near a gapped ground vector an eigenvector with eigenvalue below the gap spans the ground
space, the projection onto it is the spectral projection below the gap, and half the gap is
left. -/
theorem groundSpace_of_near {H A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {ψ v : EuclideanSpace ℂ ι} {e Δ : ℝ} {a : ℂ}
    (h : IsGappedVector H ψ e Δ) (hΔ : 0 < Δ) (hAsa : IsSelfAdjoint A) (hA : ‖A - H‖ ≤ Δ / 8)
    (hv0 : v ≠ 0) (hv : A v = a • v) (ha : ‖a - e‖ ≤ Δ / 8) :
    groundSpace A = ℂ ∙ v ∧ gapProjection A (e + Δ / 4) = (groundSpace A).starProjection ∧
      spectrum ℝ A ∩ Ioo (e + Δ / 4) (e + Δ / 4 + Δ / 2) = ∅ ∧
      HasGappedUniqueGround A (Δ / 2) := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hAsa
  have hreal : (a.re : ℂ) = a := by
    have h1 : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hsym v v
    rw [hv, inner_smul_left, inner_smul_right] at h1
    exact Complex.conj_eq_iff_re.1 (mul_right_cancel₀ (inner_self_ne_zero.2 hv0) h1)
  set r := a.re
  rw [← hreal] at hv
  have hr : |r - e| ≤ Δ / 8 := by
    rw [← hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ha
    exact ha
  rw [abs_le] at hr
  have honly : ∀ (x : ℝ) (u : EuclideanSpace ℂ ι), u ≠ 0 → A u = (x : ℂ) • u →
      x ≤ e + 3 * Δ / 4 → x = r := by
    intro x u hu0 hu hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (h.mem_span_of_eigen hΔ hAsa hA hv0 hv (by linarith) hu hx)
    rw [map_smul, hv, smul_comm] at hu
    exact (Complex.ofReal_injective (smul_left_injective ℂ hu0 hu)).symm
  have heig : Module.End.HasEigenvalue (A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (r : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩
  have hge : groundEnergy A = r := by
    refine IsLeast.csInf_eq ⟨heig, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hx
    by_contra hlt
    exact absurd (honly x u hu.2 hu.apply_eq_smul (by linarith [not_le.1 hlt]))
      (ne_of_lt (not_le.1 hlt))
  have hgs : groundSpace A = ℂ ∙ v := by
    rw [groundSpace, if_pos hAsa, hge]
    refine le_antisymm (fun u hu => ?_) ?_
    · exact h.mem_span_of_eigen hΔ hAsa hA hv0 hv (by linarith)
        (Module.End.mem_eigenspace_iff.1 hu) (by linarith)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Module.End.mem_eigenspace_iff.2 hv
  refine ⟨hgs, ?_, ?_, half_pos hΔ, by rw [hgs]; exact finrank_span_singleton hv0,
    fun μ hμ hne => ?_⟩
  · have hran := range_gapProjection hAsa (e + Δ / 4)
    set P := gapProjection A (e + Δ / 4)
    have hP : IsStarProjection P :=
      isStarProjection_gapProjection A (finite_spectrum_real A) _
    have hPv : P v = v := by
      rw [show P = cfc ((Iic (e + Δ / 4)).indicator (1 : ℝ → ℝ)) A from rfl,
        cfc_apply_eigenvector hAsa _ hv, indicator_of_mem (mem_Iic.2 (by linarith)),
        Pi.one_apply, Complex.ofReal_one, one_smul]
    refine ContinuousLinearMap.ext fun w =>
      (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
    · have hw : P w ∈ LinearMap.range P.toLinearMap := ⟨w, rfl⟩
      rw [hran] at hw
      refine (iSup₂_le fun x hx u hu => ?_ : _ ≤ groundSpace A) hw
      rw [hgs]
      exact h.mem_span_of_eigen hΔ hAsa hA hv0 hv (by linarith)
        (Module.End.mem_eigenspace_iff.1 hu) (by linarith [mem_Iic.1 hx])
    · rw [hgs]
      intro z hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hs : ⟪w - P w, v⟫_ℂ = ⟪P (w - P w), v⟫_ℂ := by
        conv_lhs => rw [← hPv]
        exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint) _ _).symm
      have hPP : P (P w) = P w := DFunLike.congr_fun hP.isIdempotentElem.eq w
      rw [inner_smul_right, hs, map_sub, hPP, sub_self, inner_zero_left, mul_zero]
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hx1, hx2⟩
    obtain ⟨u, hu0, hu⟩ := exists_eigenvector_of_mem_spectrum hx
    have := honly x u hu0 hu (by linarith)
    linarith
  · rw [hge] at hne ⊢
    obtain ⟨u, hu⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    by_contra hlt
    exact hne (honly μ u hu.2 hu.apply_eq_smul (by linarith [not_le.1 hlt]))

/-- Near a point of a smooth self-adjoint family with a gapped unique ground state the ground
space is a line cut out by the spectral projection below the gap, half the gap is left, and the
projection is smooth at the point. -/
theorem HasGappedUniqueGround.eventually_of_contDiff
    {H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : ContDiff ℝ ∞ H)
    (hsa : ∀ θ, IsSelfAdjoint (H θ)) {x₀ : Fin 2 → ℝ} {Δ : ℝ}
    (hgap : HasGappedUniqueGround (H x₀) Δ) :
    ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) x₀ ∧
      ∀ᶠ θ in 𝓝 x₀, finrank ℂ (groundSpace (H θ)) = 1 ∧
        gapProjection (H θ) (groundEnergy (H x₀) + Δ / 4) = (groundSpace (H θ)).starProjection ∧
        spectrum ℝ (H θ) ∩ Ioo (groundEnergy (H x₀) + Δ / 4)
          (groundEnergy (H x₀) + Δ / 4 + Δ / 2) = ∅ ∧
        HasGappedUniqueGround (H θ) (Δ / 2) := by
  have hΔ := hgap.1
  obtain ⟨ψ, hψ⟩ := hgap.exists_isGappedVector
  set e := groundEnergy (H x₀)
  obtain ⟨v, a, hvs, hv0, ha, hev⟩ := hψ.exists_contDiffAt_eigenvector hH hΔ
  have hnear : ∀ᶠ θ in 𝓝 x₀, v θ ≠ 0 ∧ groundSpace (H θ) = ℂ ∙ v θ ∧
      gapProjection (H θ) (e + Δ / 4) = (groundSpace (H θ)).starProjection ∧
      spectrum ℝ (H θ) ∩ Ioo (e + Δ / 4) (e + Δ / 4 + Δ / 2) = ∅ ∧
      HasGappedUniqueGround (H θ) (Δ / 2) := by
    filter_upwards [hev,
      ha.eventually (Metric.closedBall_mem_nhds (e : ℂ) (by linarith : 0 < Δ / 8)),
      (hH.continuous.tendsto x₀).eventually
        (Metric.closedBall_mem_nhds (H x₀) (by linarith : 0 < Δ / 8))] with θ hθ haθ hHθ
    rw [dist_eq_norm] at haθ hHθ
    exact ⟨hθ.1, groundSpace_of_near hψ hΔ (hsa θ) hHθ hθ.1 hθ.2 haθ⟩
  refine ⟨?_, hnear.mono fun θ hθ => ⟨hθ.2.2.2.2.2.1, hθ.2.2⟩⟩
  have hn : ‖v x₀‖ ^ 2 ≠ 0 := by simp [hv0, hψ.norm_eq_one]
  have hinn : ContDiffAt ℝ ∞ (fun θ => innerSL ℂ (v θ)) x₀ :=
    ((innerSL ℂ (E := EuclideanSpace ℂ ι)).toLinearMap.toAddMonoidHom.toRealLinearMap
      (innerSL ℂ (E := EuclideanSpace ℂ ι)).continuous).contDiff.comp_contDiffAt x₀ hvs
  have hr1 : ContDiffAt ℝ ∞ (fun θ => InnerProductSpace.rankOne ℂ (v θ) (v θ)) x₀ :=
    ((ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ ι)
      (EuclideanSpace ℂ ι)).isBoundedBilinearMap.contDiff.restrict_scalars
      ℝ).comp_contDiffAt (f := fun θ => (innerSL ℂ (v θ), v θ)) x₀ (hinn.prodMk hvs)
  have hs : ContDiffAt ℝ ∞
      (fun θ => (‖v θ‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℂ (v θ) (v θ)) x₀ :=
    ((hvs.norm_sq ℂ).inv hn).smul hr1
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with θ hθ
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [hθ.2.1, Submodule.starProjection_singleton, smul_apply,
    InnerProductSpace.rankOne_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.coe_algebraMap]
  ring_nf

/-- **The Kubo formula.** At zero flux of a smooth self-adjoint family with a gapped unique
ground state the ground projection is smooth of rank one nearby, and the Hall conductance is `i`
times the expectation of the commutator of the averaged derivatives of the family, a real
number. -/
theorem hallConductance_eq_expectation
    {H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : ContDiff ℝ ∞ H)
    (hsa : ∀ θ, IsSelfAdjoint (H θ)) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : HasGappedUniqueGround (H 0) Δ) {W : ℝ → ℝ} (hW : MeasureTheory.Integrable W)
    (hF : ∀ c : ℝ, Δ / 2 ≤ |c| →
      ∫ t, (W t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = -Complex.I / c) :
    (∀ᶠ θ in 𝓝 0, finrank ℂ (groundSpace (H θ)) = 1 ∧
        ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
      (hallConductance H).im = 0 ∧
      ∃ ψ : EuclideanSpace ℂ ι, IsGappedVector (H 0) ψ (groundEnergy (H 0)) Δ ∧
        let D := fun k : Fin 2 => smearedEvolution W (H 0) (lineDeriv ℝ H 0 (Pi.single k 1))
        hallConductance H = Complex.I * expectation ψ (D 0 * D 1 - D 1 * D 0) := by
  obtain ⟨ψ, hψ⟩ := hgap.exists_isGappedVector
  set e := groundEnergy (H 0)
  obtain ⟨-, hnear⟩ := hgap.eventually_of_contDiff hH hsa
  set P := fun θ => (groundSpace (H θ)).starProjection with hP
  -- derivatives of the projection along the two axes
  set D := fun k : Fin 2 => smearedEvolution W (H 0) (lineDeriv ℝ H 0 (Pi.single k 1)) with hD
  have hDsa : ∀ k, IsSelfAdjoint (D k) := by
    intro k
    refine isSelfAdjoint_smearedEvolution W (hsa 0) ?_
    have hl : HasDerivAt (fun t : ℝ => H (0 + t • Pi.single k (1 : ℝ)))
        (lineDeriv ℝ H 0 (Pi.single k 1)) 0 :=
      ((hH.differentiable (by simp)) 0).lineDifferentiableAt.hasLineDerivAt
    exact hl.star.unique (by simpa only [(hsa _).star_eq] using hl)
  have hderiv : ∀ k : Fin 2, lineDeriv ℝ P 0 (Pi.single k 1) =
      Complex.I • (P 0 * D k - D k * P 0) := by
    intro k
    set w : Fin 2 → ℝ := Pi.single k 1
    set f : ℝ → Fin 2 → ℝ := fun t => 0 + t • w with hf
    have hfc : Tendsto f (𝓝 0) (𝓝 0) := by
      have : Continuous f := by fun_prop
      simpa [hf] using this.tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfc.eventually hnear)
    have hl : HasDerivAt (fun t => H (f t)) (lineDeriv ℝ H 0 w) 0 :=
      ((hH.differentiable (by simp)) 0).lineDifferentiableAt.hasLineDerivAt
    have hd := hasDerivWithinAt_gapProjection (S := Metric.ball (0 : ℝ) ε)
      (H := fun t => H (f t)) (H' := fun _ => lineDeriv ℝ H 0 w) (μ := fun _ => e + Δ / 4) hW
      (half_pos hΔ) hF (Metric.mem_ball_self hε) (fun t _ => hsa _)
      (hl.star.unique (by simpa only [(hsa _).star_eq] using hl))
      (fun t _ => finite_spectrum_real _) (fun t ht => (hball t ht).2.2.1)
      continuousWithinAt_const hl.hasDerivWithinAt
    have hd' : HasDerivAt (fun t => gapProjection (H (f t)) (e + Δ / 4))
        (Complex.I • (P 0 * D k - D k * P 0)) 0 := by
      have h0 := (hball 0 (Metric.mem_ball_self hε)).2.1
      have hd'' := hd.hasDerivAt (Metric.ball_mem_nhds 0 hε)
      have hf0 : f 0 = 0 := by simp [hf]
      simp only [hf0] at hd'' h0
      rw [h0] at hd''
      exact hd''
    exact HasLineDerivAt.lineDeriv (𝕜 := ℝ) (hd'.congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun t ht => (hball t ht).2.1.symm))
  have hψ0 : ψ ≠ 0 := fun h => by simpa [h] using hψ.norm_eq_one
  obtain ⟨hgs0, -⟩ := groundSpace_of_near hψ hΔ (hsa 0) (by simp; linarith) hψ0 hψ.eigen
    (by simp [e]; linarith)
  have hP0 : P 0 = InnerProductSpace.rankOne ℂ ψ ψ := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp [hP, hgs0, Submodule.starProjection_singleton, hψ.norm_eq_one]
  have key : hallConductance H = Complex.I * expectation ψ (D 0 * D 1 - D 1 * D 0) := by
    have hs : ∀ k, ∀ x y, ⟪D k x, y⟫_ℂ = ⟪x, D k y⟫_ℂ := fun k =>
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hDsa k)
    show Complex.I * LinearMap.trace ℂ (EuclideanSpace ℂ ι) ((P 0 *
      (lineDeriv ℝ P 0 (Pi.single 0 1) * lineDeriv ℝ P 0 (Pi.single 1 1) -
        lineDeriv ℝ P 0 (Pi.single 1 1) * lineDeriv ℝ P 0 (Pi.single 0 1)) :
          EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) = _
    congr 1
    have htr : ∀ X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
        LinearMap.trace ℂ (EuclideanSpace ℂ ι)
          ((P 0 * X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) = ⟪ψ, X ψ⟫_ℂ := fun X => by
      rw [hP0, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp,
        InnerProductSpace.trace_rankOne, ContinuousLinearMap.adjoint_inner_left]
    have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hψ.norm_eq_one]
    rw [htr]
    simp only [hderiv, hP0, expectation, sub_apply, smul_apply, mul_apply_eq_comp,
      InnerProductSpace.rankOne_apply, inner_sub_right, inner_smul_right, map_sub, map_smul,
      ← hs _ ψ, hψψ, mul_one]
    linear_combination (⟪D 1 ψ, D 0 ψ⟫_ℂ - ⟪D 0 ψ, D 1 ψ⟫_ℂ) * Complex.I_sq
  refine ⟨hnear.mono fun θ hθ => ⟨hθ.1, (hθ.2.2.2.eventually_of_contDiff hH hsa).1⟩, ?_, ψ, hψ,
    key⟩
  · rw [key]
    have hconj : starRingEnd ℂ (expectation ψ (D 0 * D 1 - D 1 * D 0)) =
        -expectation ψ (D 0 * D 1 - D 1 * D 0) := by
      have hs : ∀ k, ∀ x y, ⟪D k x, y⟫_ℂ = ⟪x, D k y⟫_ℂ := fun k =>
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hDsa k)
      simp only [expectation, sub_apply, mul_apply_eq_comp, inner_sub_right, map_sub,
        inner_conj_symm, hs, neg_sub]
    have hre := congrArg Complex.re hconj
    rw [Complex.conj_re, Complex.neg_re] at hre
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im]
    linarith

end Quantum
