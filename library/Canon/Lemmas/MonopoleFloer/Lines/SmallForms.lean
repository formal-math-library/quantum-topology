/-
Small one-forms which depend on the time.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Blends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineSize

/-!
# Small one-forms

A path of one-forms on a closed three-manifold, which is zero outside finitely many intervals of
length one, is small after multiplication by a small number.  Smaller and smaller paths tend to
zero.

## Main results

* `FurtherProofs.MonopoleKnot.eventually_isSmallForm_smul`: small multiples.
* `FurtherProofs.MonopoleKnot.tendsToPath_of_isSmallForm`: smaller and smaller one-forms.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff ENNReal Topology

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {N : ℕ} {c : Fin N → ℝ}

omit [CompactSpace Y] in
theorem isSmallForm_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : IsSmallForm e ρ c 0 where
  contMDiff := contMDiff_const
  fieldNorm_timeDeriv_le j k t _ := by
    exact (congrArg _ (timeDeriv_eq_zero (z := 0) (.of_forall fun _ => rfl) j)).trans_le
      ((fieldNorm_zero_right k).trans_le hρ)
  eq_zero _ := rfl

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **Small multiples** of one-forms are small. -/
theorem eventually_isSmallForm_smul {w : ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (h0 : ∀ t, (∀ j, t ∉ Icc (c j) (c j + 1)) → w t = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), IsSmallForm e ρ c (r • w) := by
  let z (s : ℝ) : MonopoleFloer.Field Y := (w s, 0)
  have hz : IsSmoothFamily z := ⟨hw, contMDiff_const⟩
  have h1 (j k : ℕ) : ∃ C, ∀ t, fieldNorm e k (timeDeriv j z t) ≤ C := by
    have hK : IsCompact (⋃ j, Icc (c j) (c j + 1)) := isCompact_iUnion fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := (continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz j)
      k).bounded_above_of_compact_support (.intro hK fun t ht => by
        have h1 : ∀ᶠ s in 𝓝 t, z s = 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds ht] with s hs
          exact Prod.ext (h0 s fun j hj => hs (mem_iUnion.2 ⟨j, hj⟩)) rfl
        rw [timeDeriv_eq_zero h1, fieldNorm_zero_right])
    exact ⟨C, fun t => (le_abs_self _).trans (hC t)⟩
  choose C hC using h1
  have h2 (j k : ℕ) : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * C j k ≤ ρ :=
    ((show Continuous fun r : ℝ => |r| * C j k by fun_prop).tendsto 0).eventually_le_const
      (by simpa using hρ)
  filter_upwards [(Finset.range (⌊ρ⁻¹⌋₊ + 1)).eventually_all.2 fun j _ =>
    (Finset.range (⌊ρ⁻¹⌋₊ + 1)).eventually_all.2 fun k _ => h2 j k] with r hr
  refine ⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hw, fun j k t hjk => ?_,
    fun {t} ht => by rw [Pi.smul_apply, h0 t ht, smul_zero]⟩
  have h3 : timeDeriv j (fun s => (((r • w) s, 0) : MonopoleFloer.Field Y)) t =
      r • timeDeriv j z t := by
    rw [show (fun s => (((r • w) s, 0) : MonopoleFloer.Field Y)) = r • z from
      funext fun s => Prod.ext rfl (smul_zero r).symm]
    exact Prod.ext (funext fun _ => iteratedDeriv_fun_const_smul_field r _)
      (funext fun _ => iteratedDeriv_fun_const_smul_field r _)
  have h4 {i : ℕ} (hi : (i : ℝ) ≤ ρ⁻¹) : i ∈ Finset.range (⌊ρ⁻¹⌋₊ + 1) :=
    Finset.mem_range_succ_iff.2 (Nat.le_floor hi)
  rw [h3, fieldNorm_smul he k (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz j) t)]
  exact (mul_le_mul_of_nonneg_left (hC j k t) (abs_nonneg r)).trans (hr j
    (h4 (by linarith [k.cast_nonneg (α := ℝ)])) k (h4 (by linarith [j.cast_nonneg (α := ℝ)])))

/-- The derivatives of a small one-form are bounded. -/
private theorem IsSmallForm.fieldNorm_le {ρ : ℝ} {b : ℝ → Y → Fin 3 → ℝ}
    (h : IsSmallForm e ρ c b) (hρ : 0 ≤ ρ) {j k : ℕ} (hk : ρ * (j + k) ≤ 1) (t : ℝ) :
    fieldNorm e k (timeDeriv j (fun s => (b s, 0)) t) ≤ ρ := by
  rcases hρ.eq_or_lt with rfl | hρ
  · have h1 : (fun s => (b s, 0)) = (0 : ℝ → MonopoleFloer.Field Y) := funext fun s =>
      eq_of_fieldNorm_sub_le_zero he (k := 0) ⟨h.contMDiff.comp (contMDiff_const.prodMk
        contMDiff_id), contMDiff_const⟩ ⟨contMDiff_const, contMDiff_const⟩
          ((congrArg (fieldNorm e 0) (sub_zero _)).trans_le
            (h.fieldNorm_timeDeriv_le 0 0 s (by simp)))
    rw [h1, timeDeriv_eq_zero (z := 0) (.of_forall fun _ => rfl), fieldNorm_zero_right]
  · exact h.fieldNorm_timeDeriv_le j k t ((le_inv_mul_iff₀ hρ).2 hk |>.trans_eq (mul_one _))

variable [T2Space Y]

/-- Paths tend to zero if their norms over the intervals of length one do. -/
private theorem tendsToPath_of_pathNormNat {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n))
    (h : ∀ k s, Tendsto (fun n => pathNormNat e k fun t => z n (t + s)) atTop (𝓝 0)) :
    TendsToPath e univ z 0 := by
  refine (tendsToPath_iff he hz ⟨contMDiff_const, contMDiff_const⟩).2 fun a _ b _ k => ?_
  have h0 (n : ℕ) : cylinderField (z n) - cylinderField 0 = cylinderField (z n) := sub_zero _
  simp only [h0]
  have h1 (s : ℝ) : Tendsto (fun n => sobolevSize (InstantonFloer.cylinderFrame e)
      (Icc s (s + 1) ×ˢ univ) k (cylinderField (z n))) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_pathNormNat_le_eLpNorm he k
    refine tendsto_zero_of_le_mul (C := (Fintype.card (Fin 4) + 1 : ℕ) ^ k * C) (by finiteness)
      (by simpa using ENNReal.tendsto_ofReal (h k s)) (.of_forall fun n => ?_)
    exact (sobolevSize_le_eLpNorm _ _ _).trans
      ((mul_le_mul' le_rfl (hC _ (hz n) s).2).trans_eq (mul_assoc _ _ _).symm)
  have h2 (m : ℕ) : Tendsto (fun n => sobolevSize (InstantonFloer.cylinderFrame e)
      (Icc a (a + m) ×ˢ univ) k (cylinderField (z n))) atTop (𝓝 0) := by
    induction m with
    | zero =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 a)
        (fun _ => zero_le) fun n => sobolevSize_mono (prod_mono_left (Icc_subset_Icc_right ?_))
      simp
    | succ m ih =>
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (add_zero (0 : ℝ≥0∞) ▸ ih.add (h1 (a + m))) (fun _ => zero_le)
        fun n => (sobolevSize_mono ?_).trans (sobolevSize_union_le _ _ _ _)
      rw [← union_prod, Nat.cast_succ, ← add_assoc]
      exact prod_mono_left Icc_subset_Icc_union_Icc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 ⌈b - a⌉₊)
    (fun _ => zero_le) fun n => sobolevSize_mono (prod_mono_left (Icc_subset_Icc_right ?_))
  linarith [Nat.le_ceil (b - a)]

/-- **Smaller and smaller one-forms** tend to zero. -/
theorem tendsToPath_of_isSmallForm {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    {b : ℕ → ℝ → Y → Fin 3 → ℝ} (h : ∀ n, IsSmallForm e (ε n) c (b n)) :
    TendsToPath e univ (fun n t => (b n t, 0)) 0 := by
  refine tendsToPath_of_pathNormNat he (fun n => ⟨(h n).contMDiff, contMDiff_const⟩) fun k s => ?_
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  rw [← Finset.sum_const_zero (s := Finset.range (k + 1))]
  refine tendsto_finsetSum _ fun j hj => squeeze_zero_norm' (a := fun n => ε n ^ 2) ?_
    (by simpa using hε.pow 2)
  filter_upwards [(by simpa using hε.mul_const (k : ℝ) : Tendsto (fun n => ε n * k) atTop
    (𝓝 0)).eventually_le_const zero_lt_one] with n hn
  refine (norm_setIntegral_le_of_norm_le_const (C := ε n ^ 2) measure_Icc_lt_top
    fun t _ => ?_).trans (by simp)
  rw [norm_pow, fieldNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (((h n).shift s).fieldNorm_le he (hε0 n) ?_ t) 2
  rwa [← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

end FurtherProofs.MonopoleKnot
