/-
A maximal symmetric operator with compact inclusion has compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Compact resolvent from elliptic regularity

Let `j : X → 𝓗` be a compact injective inclusion of a Banach space and `T : X → 𝓗` symmetric.
If every weak solution `(h, k)`, that is `⟪h, T b⟫ = ⟪k, j b⟫` for all `b`, comes from an element
of `X` (elliptic regularity), then the graph is closed, so the open mapping theorem gives the a
priori inequality, every shift has closed range, and a shift which is not an eigenvalue is
bijective.

## Main results

* `SpectralFlow.CompactResolvent.exists_norm_le_of_maximal`: the a priori inequality.
* `SpectralFlow.CompactResolvent.of_maximal`: the operator has compact resolvent.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

namespace CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- If the graph of a symmetric operator holds all weak solutions, the operator satisfies the a
priori inequality. -/
theorem exists_norm_le_of_maximal (hinj : Function.Injective j)
    (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫)
    (hmax : ∀ h k : 𝓗, (∀ b, ⟪h, T b⟫ = ⟪k, j b⟫) → ∃ a, j a = h ∧ T a = k) :
    ∃ C, 0 ≤ C ∧ ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖) := by
  have hrange : range (j.prod T) = ⋂ b, {p : 𝓗 × 𝓗 | ⟪p.1, T b⟫ = ⟪p.2, j b⟫} := by
    ext p
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨a, rfl⟩ b
      exact (hsymm a b).symm
    · obtain ⟨a, ha1, ha2⟩ := hmax p.1 p.2 hp
      exact ⟨a, Prod.ext ha1 ha2⟩
  have hclosed : IsClosed (range (j.prod T)) := by
    rw [hrange]
    exact isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨K, hK⟩ := (j.prod T).antilipschitz_of_injective_of_isClosed_range
    (fun a b h => hinj (congrArg Prod.fst h)) hclosed
  refine ⟨K, K.2, fun a => ?_⟩
  have h1 := hK.le_mul_dist a 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  rw [ContinuousLinearMap.prod_apply, Prod.norm_mk]
  exact max_le (by linarith [norm_nonneg (T a)]) (by linarith [norm_nonneg (j a)])

/-- **Elliptic regularity gives compact resolvent**: a symmetric operator with compactly
included domain whose graph holds all weak solutions has a bijective shift. -/
theorem of_maximal (hj : IsCompactOperator j) (hinj : Function.Injective j)
    (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫)
    (hmax : ∀ h k : 𝓗, (∀ b, ⟪h, T b⟫ = ⟪k, j b⟫) → ∃ a, j a = h ∧ T a = k) :
    CompactResolvent j T := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_maximal hinj hsymm hmax
  obtain ⟨c, hc01, hcn⟩ := (Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (finite_setOf_eigenvalue hj hinj hsymm hC0 hC 0 1)
  have hker : ∀ a, T a = c • j a → a = 0 := fun a ha =>
    by_contra fun ha0 => hcn ⟨hc01, a, ha0, ha⟩
  set A : X →L[ℝ] 𝓗 := T - c • j with hA
  have hAinj : Function.Injective A := injective_sub_smul_iff.mpr fun ⟨a, ha0, ha⟩ => ha0 (hker a ha)
  have hsA : ∀ a b, ⟪A a, j b⟫ = ⟪j a, A b⟫ := fun a b => by
    simp only [hA, _root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hsymm a b]
  obtain ⟨K, hK⟩ : ∃ K : NNReal, AntilipschitzWith K A := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ a : X, ‖a‖ = 1 ∧ ‖A a‖ < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨a, ha⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha
      refine ⟨‖a‖⁻¹ • a, norm_smul_inv_norm ha0, ?_⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ (norm_pos_iff.mpr ha0)]
      linarith [ha]
    choose u hu hlt using hseq
    obtain ⟨S, hS, hS'⟩ := hj.image_closedBall_subset_compact 1
    obtain ⟨h, -, φ, hφ, hh⟩ := hS.tendsto_subseq (x := fun n => j (u n))
      fun n => hS' ⟨u n, by simp [hu n], rfl⟩
    have hA0 : Tendsto (fun n => A (u n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hw : ∀ b, ⟪h, T b⟫ = ⟪c • h, j b⟫ := fun b => by
      have h1 : ⟪h, A b⟫ = 0 := by
        refine tendsto_nhds_unique (hh.inner (𝕜 := ℝ) (tendsto_const_nhds (x := A b))) ?_
        have h0 := (hA0.comp hφ.tendsto_atTop).inner (𝕜 := ℝ) (tendsto_const_nhds (x := j b))
        simpa [Function.comp_def, hsA] using h0
      rw [hA, _root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right,
        sub_eq_zero] at h1
      rw [h1, real_inner_smul_left]
    obtain ⟨a, ha1, ha2⟩ := hmax h (c • h) hw
    have h0 : h = 0 := by rw [← ha1, hker a (by rw [ha2, ha1]), map_zero]
    have hj0 : Tendsto (fun n => ‖j (u (φ n))‖) atTop (𝓝 0) := by
      have := hh.norm
      rw [h0, norm_zero] at this
      exact this
    have hAn : Tendsto (fun n => ‖A (u (φ n))‖) atTop (𝓝 0) := by
      simpa using (hA0.comp hφ.tendsto_atTop).norm
    have hlim := ((hAn.add (hj0.const_mul (|c| + 1))).const_mul C)
    rw [mul_zero, add_zero, mul_zero] at hlim
    have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => by
      refine (hu (φ n)).ge.trans ?_
      refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have h1 : T (u (φ n)) = A (u (φ n)) + c • j (u (φ n)) := by simp [hA]
      rw [h1]
      have h2 := norm_add_le (A (u (φ n))) (c • j (u (φ n)))
      rw [norm_smul, Real.norm_eq_abs] at h2
      linarith)
    linarith
  refine ⟨hj, hinj, hsymm, c, hAinj, ?_⟩
  have hcl : IsClosed (LinearMap.range (A : X →ₗ[ℝ] 𝓗) : Set 𝓗) := by
    rw [LinearMap.coe_range]
    exact (hK.isClosedEmbedding A.uniformContinuous).isClosed_range
  have : CompleteSpace (LinearMap.range (A : X →ₗ[ℝ] 𝓗)) := hcl.completeSpace_coe
  refine LinearMap.range_eq_top.mp (?_ : LinearMap.range (A : X →ₗ[ℝ] 𝓗) = ⊤)
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine (Submodule.eq_bot_iff _).mpr fun h hh => ?_
  have h1 : ∀ b, ⟪h, A b⟫ = 0 := fun b =>
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ b) hh
  obtain ⟨a, ha1, ha2⟩ := hmax h (c • h) fun b => by
    have h2 := h1 b
    rw [hA, _root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right,
      sub_eq_zero] at h2
    rw [h2, real_inner_smul_left]
  rw [← ha1, hker a (by rw [ha2, ha1]), map_zero]

end CompactResolvent

end SpectralFlow
