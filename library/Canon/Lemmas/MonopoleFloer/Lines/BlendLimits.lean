/-
Limits of blends of perturbations of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilyLimits
import Canon.Lemmas.MonopoleFloer.Lines.Blends
import Canon.Lemmas.MonopoleFloer.Push.CovariantBound
import Canon.Lemmas.Riemannian.Geometrisation.SmoothArzelaAscoli

/-!
# Limits of blends

Let perturbations converge.  Blends of them, with small one-forms which tend to zero, have a
subsequence which converges to a blend of the limits.

## Main results

* `FurtherProofs.MonopoleKnot.IsWeightFamily.exists_subseq`: limits of weights.
* `FurtherProofs.MonopoleKnot.isTameFamily_of_isSmallForm`: small one-forms are tame families.
* `FurtherProofs.MonopoleKnot.IsBlend.exists_subseq`: limits of blends.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {κ : Type*} [Fintype κ] {B : ℕ → ℝ} {N : ℕ}

/-- The derivatives of the components. -/
private theorem iteratedDeriv_apply {f : ℝ → κ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (i : κ) (t : ℝ) :
    iteratedDeriv k (fun s => f s i) t = iteratedFDeriv ℝ k f t (fun _ => 1) i := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).iteratedFDeriv_comp_left
    (hf.contDiffAt (x := t)) (i := k) (by exact_mod_cast le_top)
  exact congrArg (fun A => A fun _ => (1 : ℝ)) h1

/-- Intervals which converge or leave all bounded sets. -/
private theorem eventually_notMem_Icc {a : ℕ → ℝ} {L : EReal}
    (h : Tendsto (fun n => (a n : EReal)) atTop (𝓝 L)) {t : ℝ}
    (ht : t ∉ Icc L.toReal (L.toReal + 1)) : ∀ᶠ n in atTop, t ∉ Icc (a n) (a n + 1) := by
  induction L with
  | bot =>
    filter_upwards [EReal.tendsto_nhds_bot_iff_real.1 h (t - 1)] with n hn ht'
    linarith [EReal.coe_lt_coe_iff.1 hn, ht'.2]
  | top =>
    filter_upwards [EReal.tendsto_nhds_top_iff_real.1 h t] with n hn ht'
    exact (EReal.coe_lt_coe_iff.1 hn).not_ge ht'.1
  | coe r =>
    rw [EReal.tendsto_coe] at h
    rw [EReal.toReal_coe, mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact (h.eventually_const_lt ht).mono fun n hn ht' => hn.not_ge ht'.1
    · exact ((h.add_const 1).eventually_lt_const ht).mono fun n hn ht' => hn.not_ge ht'.2

/-- **Limits of weights.** -/
theorem IsWeightFamily.exists_subseq {c : ℕ → Fin N → ℝ} {w : ℕ → κ → ℝ → ℝ}
    (hw : ∀ n, IsWeightFamily B (c n) (w n)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (c' : Fin N → ℝ) (w' : κ → ℝ → ℝ), IsWeightFamily B c' w' ∧
        ∀ i k, TendstoLocallyUniformly (fun n => iteratedDeriv k (w (φ n) i))
          (iteratedDeriv k (w' i)) atTop := by
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq fun n j => ((c n j : ℝ) : EReal)
  let f (n : ℕ) (t : ℝ) (i : κ) : ℝ := w (φ n) i t
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := contDiff_pi.2 fun i => (hw (φ n)).contDiff i
  obtain ⟨ψ, g, hψ, -, hg, hlim⟩ := SmoothLimit.exists_subseq_tendsto isOpen_univ
    (.of_forall fun n => (hf n).contDiffOn) fun k _ _ _ => ⟨|B k|, .of_forall fun n t _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iteratedFDeriv]
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
      rw [← iteratedDeriv_apply (hf n)]
      exact ((hw (φ n)).abs_iteratedDeriv_le i k t).trans (le_abs_self _)⟩
  rw [contDiffOn_univ] at hg
  have h1 (i : κ) (k : ℕ) : TendstoLocallyUniformly (fun n => iteratedDeriv k (w (φ (ψ n)) i))
      (iteratedDeriv k fun t => g t i) atTop := by
    let A : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) (κ → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) (κ → ℝ) fun _ => 1)
    have h1 {h : ℝ → κ → ℝ} (hh : ContDiff ℝ ∞ h) :
        A ∘ iteratedFDeriv ℝ k h = iteratedDeriv k fun t => h t i :=
      funext fun t => (iteratedDeriv_apply hh k i t).symm
    have h2 := A.uniformContinuous.comp_tendstoLocallyUniformly
      (tendstoLocallyUniformlyOn_univ.1 (hlim k))
    rw [h1 hg] at h2
    simp only [h1 (hf _)] at h2
    exact h2
  have h2 (i : κ) (k : ℕ) (t : ℝ) : Tendsto (fun n => iteratedDeriv k (w (φ (ψ n)) i) t) atTop
      (𝓝 (iteratedDeriv k (fun t => g t i) t)) :=
    (tendstoLocallyUniformlyOn_univ.2 (h1 i k)).tendsto_at (mem_univ t)
  have h3 (i : κ) (t : ℝ) : Tendsto (fun n => w (φ (ψ n)) i t) atTop (𝓝 (g t i)) := by
    simpa only [iteratedDeriv_zero] using h2 i 0 t
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun j => (L j).toReal, fun i t => g t i, ⟨fun i => ?_, fun i t => ?_,
    fun t => ?_, fun i k t => ?_, fun i t ht => ?_⟩, h1⟩
  · exact contDiff_pi.1 hg i
  · exact ge_of_tendsto' (h3 i t) fun n => (hw _).nonneg i t
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => h3 i t)
      (tendsto_const_nhds.congr fun n => ((hw _).sum_eq_one t).symm)
  · exact le_of_tendsto' (h2 i k t).abs fun n => (hw _).abs_iteratedDeriv_le i k t
  · have h4 := h2 i 1 t
    rw [iteratedDeriv_one] at h4
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    have h5 : ∀ᶠ n in atTop, ∀ j, t ∉ Icc (c (φ n) j) (c (φ n) j + 1) := by
      exact eventually_all.2 fun j =>
        eventually_notMem_Icc (((continuous_apply j).tendsto L).comp hL) (ht j)
    filter_upwards [hψ.tendsto_atTop.eventually h5] with n hn
    rw [iteratedDeriv_one]
    exact ((hw _).deriv_eq_zero i hn).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

private theorem IsSmallForm.fieldNorm_le {ρ : ℝ} {c : Fin N → ℝ} {b : ℝ → Y → Fin 3 → ℝ}
    (h : IsSmallForm e ρ c b) (hρ : 0 < ρ) (t : ℝ) : fieldNorm e 0 (b t, 0) ≤ ρ := by
  have h1 := h.fieldNorm_timeDeriv_le 0 0 t (by simpa using hρ.le)
  have h2 : timeDeriv 0 (fun s => ((b s, 0) : MonopoleFloer.Field Y)) t = (b t, 0) := by
    simp only [timeDeriv, iteratedDeriv_zero]
  rwa [h2] at h1

/-- Over an interval of length one the norm of a small one-form is small. -/
private theorem IsSmallForm.pathNormNat_le {ρ : ℝ} {c : Fin N → ℝ} {b : ℝ → Y → Fin 3 → ℝ}
    (h : IsSmallForm e ρ c b) (hρ : 0 < ρ) {k : ℕ} (hk : k ≤ ρ⁻¹) (s : ℝ) :
    pathNormNat e k (fun t => (b (t + s), 0)) ≤ √(k + 1) * ρ := by
  rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (by positivity), pathNormNat]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ (ρ ^ 2) fun j hj => ?_).trans_eq ?_)
  · have h1 (t : ℝ) : fieldNorm e (k - j) (timeDeriv j (fun t => (b (t + s), 0)) t) ≤ ρ := by
      refine (h.shift s).fieldNorm_timeDeriv_le j (k - j) t ?_
      rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      exact hk
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := ρ ^ 2)
      (f := fun t => fieldNorm e (k - j) (timeDeriv j (fun t => (b (t + s), 0)) t) ^ 2)
      measure_Icc_lt_top fun t _ => by
        rw [norm_pow, fieldNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1 t) 2
    refine (le_abs_self _).trans (h2.trans_eq ?_)
    simp
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

variable [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Small one-forms** which tend to zero are tame families of perturbations. -/
theorem isTameFamily_of_isSmallForm {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n ≤ 1)
    (hρ : Tendsto ρ atTop (𝓝 0)) {c : ℕ → Fin N → ℝ} {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, IsSmallForm e (ρ n) (c n) (b n)) :
    IsTameFamily he u ⊤ fun n t _ => (b n t, 0) where
  smooth n _ _ := ⟨(hb n).contMDiff, contMDiff_const⟩
  apply_gaugeField n t g _ x _ :=
    Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul])
  linear_bound := by
    refine ⟨1, fun n t x _ => ?_⟩
    rw [one_mul]
    exact (((hb n).fieldNorm_le (hρ0 n) t).trans (hρ1 n)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  covariant_bound R := by
    obtain ⟨C, hC⟩ := MonopoleFloer.exists_covariantNormSq_le he hu hu0 (c₀ := 0)
      contMDiff_const √2
    refine ⟨C, fun n s c z _ _ _ => ?_⟩
    have h1 := (hb n).pathNormNat_le (hρ0 n) (k := 1)
      (by simpa using (one_le_inv₀ (hρ0 n)).2 (hρ1 n)) s
    have h2 : √((1 : ℕ) + 1) * ρ n ≤ √2 := by
      rw [Nat.cast_one, one_add_one_eq_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hρ1 n)
    have h3 : IsSmoothFamily fun t => ((b n (t + s), 0) : MonopoleFloer.Field Y) :=
      ⟨((hb n).shift s).contMDiff, contMDiff_const⟩
    have h4 (i : Fin 3) (y : Y) : frameDeriv e i (0 : Y → ℝ) y = 0 := frameDeriv_fun_const e i 0 y
    refine le_of_eq_of_le ?_ (hC 0 _ _ contMDiff_const h3 h3 (by simp [functionNormSq, h4])
      (h1.trans h2) (h1.trans h2))
    simp [covariantNormSq, SeibergWitten.spinorDeriv, SeibergWitten.spinorSMul]
  cauchy j s l z _ _ hl _ _ := by
    have h1 : Tendsto (fun n => √(j + 1) * ρ (l n)) atTop (𝓝 0) := by
      simpa using (hρ.comp hl).const_mul √(j + 1)
    have h2 : ∀ᶠ n in atTop, pathNormNat e j (fun t => (b (l n) (t + s), 0)) ≤
        √(j + 1) * ρ (l n) := by
      filter_upwards [(tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨hρ.comp hl, .of_forall fun n => hρ0 _⟩)).eventually_ge_atTop (j : ℝ)] with n hn
      exact (hb _).pathNormNat_le (hρ0 _) hn s
    rw [← prod_atTop_atTop_eq]
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_
      (add_zero (0 : ℝ) ▸ (h1.comp tendsto_fst).add (h1.comp tendsto_snd))
    filter_upwards [h2.prod_mk h2] with i hi
    have h3 (n : ℕ) : IsSmoothFamily fun t => ((b n (t + s), 0) : MonopoleFloer.Field Y) :=
      ⟨((hb n).shift s).contMDiff, contMDiff_const⟩
    exact (pathNormNat_sub_le he j (h3 _) (h3 _)).trans (add_le_add hi.1 hi.2)

variable {q : ℕ → κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q₀ : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : ∀ i, IsTameFamily he u ⊤ fun n _ => q n i) (hq₀ : ∀ i, IsTame he u (q₀ i))
  (hlim : ∀ i x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (q n i x - q₀ i x)) atTop (𝓝 0))
include hq hq₀ hlim

/-- **Limits of blends.** -/
theorem IsBlend.exists_subseq {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ n, IsBlend e (q n) B N (ρ n) (p n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p', IsBlend e q₀ B N 0 p' ∧
      IsTameFamily he u ⊤ (fun n => p (φ n)) ∧
      (∀ z, IsSmoothFamily z → IsSmoothFamily fun t => p' t (z t)) ∧
      ∀ t x, IsSmoothField x →
        Tendsto (fun n => fieldNorm e 0 (p (φ n) t x - p' t x)) atTop (𝓝 0) := by
  classical
  choose c w b hw hb hp using hp
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hρ.eventually_le_const zero_lt_one)
  obtain ⟨φ, hφ, c', w', hw', hlim'⟩ := IsWeightFamily.exists_subseq fun n => hw (m + n)
  have hψ : StrictMono fun n => m + φ n := fun a b h => Nat.add_lt_add_left (hφ h) m
  have hb' := isTameFamily_of_isSmallForm (he := he) hu hu0 (fun n => hρ0 (m + φ n))
    (fun n => hm _ (Nat.le_add_right _ _)) (hρ.comp hψ.tendsto_atTop) fun n => hb (m + φ n)
  refine ⟨fun n => m + φ n, hψ, fun t x => ∑ i, w' i t • q₀ i x, ⟨c', w', 0, hw', ?_, ?_⟩, ?_, ?_,
    ?_⟩
  · refine ⟨contMDiff_const, fun j k t _ => le_of_eq ?_, fun _ => rfl⟩
    have h1 : timeDeriv j (fun s => (((0 : ℝ → Y → Fin 3 → ℝ) s, 0) : MonopoleFloer.Field Y)) t =
        (0 : ℝ) • 0 := by
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
        simp [timeDeriv]
    rw [h1, fieldNorm_smul he k ⟨contMDiff_const, contMDiff_const⟩, abs_zero, zero_mul]
  · intro t x
    exact (add_zero _).symm
  · have h1 (s : Finset κ) : IsTameFamily he u ⊤ fun n t x =>
        ∑ i ∈ s, w (m + φ n) i t • q (m + φ n) i x + (b (m + φ n) t, 0) := by
      induction s using Finset.induction_on with
      | empty => simpa using hb'
      | insert i s hi h =>
        have h2 := (((hq i).comp hψ.tendsto_atTop).smul hu hu0 (fun n => (hw _).contDiff i)
          (fun k => ⟨B k, fun n => (hw _).abs_iteratedDeriv_le i k⟩) (hlim' i)).add hu hu0 h
        simpa only [Finset.sum_insert hi, add_assoc] using h2
    have h2 : (fun n => p (m + φ n)) = fun n t x =>
        ∑ i, w (m + φ n) i t • q (m + φ n) i x + (b (m + φ n) t, 0) := by
      funext n t x
      exact hp _ t x
    rw [h2]
    exact h1 Finset.univ
  · intro z hz
    have h1 := (smoothPaths Y).sum_mem (t := Finset.univ) (f := fun i t => w' i t • q₀ i (z t))
      fun i _ => isSmoothFamily_smul ((isTameFamily_const he hu hu0 (m := 0) (hq₀ i)).smooth 0 z hz)
        (hw'.contDiff i)
    rwa [Finset.sum_fn] at h1
  · intro t x hx
    have hs (i : κ) (n : ℕ) : IsSmoothField (q n i x) := (hq i).isSmoothField n t hx
    have hs0 (i : κ) : IsSmoothField (q₀ i x) :=
      (isTameFamily_const he hu hu0 (m := 0) (hq₀ i)).isSmoothField 0 t hx
    have hw0 (i : κ) : Tendsto (fun n => w (m + φ n) i t) atTop (𝓝 (w' i t)) := by
      simpa only [iteratedDeriv_zero] using
        (tendstoLocallyUniformlyOn_univ.2 (hlim' i 0)).tendsto_at (mem_univ t)
    have h1 (s : Finset κ) : (∀ n, IsSmoothField (∑ i ∈ s, (w (m + φ n) i t • q (m + φ n) i x -
        w' i t • q₀ i x) + (b (m + φ n) t, 0))) ∧ Tendsto (fun n => fieldNorm e 0 (∑ i ∈ s,
          (w (m + φ n) i t • q (m + φ n) i x - w' i t • q₀ i x) + (b (m + φ n) t, 0))) atTop
            (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_add]
        exact ⟨fun n => hb'.isSmoothField n t hx, squeeze_zero (fun _ => Real.sqrt_nonneg _)
          (fun n => (hb _).fieldNorm_le (hρ0 _) t) (hρ.comp hψ.tendsto_atTop)⟩
      | insert i s hi h =>
        have h2 (n : ℕ) : w (m + φ n) i t • q (m + φ n) i x - w' i t • q₀ i x =
            w (m + φ n) i t • (q (m + φ n) i x - q₀ i x) + (w (m + φ n) i t - w' i t) • q₀ i x := by
          module
        have h3 (n : ℕ) := isSmoothField_smul (isSmoothField_sub (hs i (m + φ n)) (hs0 i))
          (w (m + φ n) i t)
        have h4 (n : ℕ) := isSmoothField_smul (hs0 i) (w (m + φ n) i t - w' i t)
        have h5 := (((hw0 i).abs.mul ((hlim i x hx).comp hψ.tendsto_atTop)).add
          (((hw0 i).sub_const (w' i t)).abs.mul_const (fieldNorm e 0 (q₀ i x)))).add h.2
        simp only [Finset.sum_insert hi, h2, add_assoc]
        have h6 (n : ℕ) : IsSmoothField ((w (m + φ n) i t - w' i t) • q₀ i x + (∑ i ∈ s,
            (w (m + φ n) i t • q (m + φ n) i x - w' i t • q₀ i x) + (b (m + φ n) t, 0))) :=
          ⟨(h4 n).1.add (h.1 n).1, (h4 n).2.add (h.1 n).2⟩
        refine ⟨fun n => ⟨(h3 n).1.add (h6 n).1, (h3 n).2.add (h6 n).2⟩,
          squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
            (by simpa only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] using h5)⟩
        refine (fieldNorm_add_le he 0 (h3 n) (h6 n)).trans ?_
        have h7 := fieldNorm_add_le he 0 (h4 n) (h.1 n)
        rw [fieldNorm_smul he 0 (isSmoothField_sub (hs i _) (hs0 i))]
        rw [fieldNorm_smul he 0 (hs0 i)] at h7
        exact (add_le_add_right h7 _).trans_eq (add_assoc _ _ _).symm
    refine (h1 Finset.univ).2.congr fun n => congrArg _ ?_
    rw [hp, Finset.sum_sub_distrib]
    abel

end FurtherProofs.MonopoleKnot
