/-
Far out a standard solution consists of necks.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.SliceDerivatives
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Stretch

/-!
# Necks at infinity

At time `t` the map `z ↦ r • stretch √(1 - t) z` is, for large `r`, a neck of scale `1 / (1 - t)`
with the sphere of radius `r` in the middle, uniformly in the standard solution once the curvature
is bounded.

* `Riemannian.Coord.pullForm`: the pullback of bilinear forms by a linear map.
* `Riemannian.StandardCap.exists_bound_stretch`: the stretches are bounded with all derivatives.
* `Riemannian.StandardCap.pullback_sub_cylinder`: the error of a neck map in terms of the error of
  the dilation.
* `Riemannian.IsStandardSolution.exists_isNeck_of_dilate_close`: necks from closeness to the
  shrinking cylinder.
* `Riemannian.IsStandardSolution.exists_forall_isNeck`: the necks.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The pullback of a bilinear form by a linear map, linear in the form. -/
noncomputable def pullForm (A : Space n →L[ℝ] Space n) : Form n →L[ℝ] Form n :=
  (((ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ).flip A).postcomp (Space n)).comp
    (((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n →L[ℝ] ℝ)).flip) A)

/-- The value of the pullback. -/
theorem pullForm_apply (A : Space n →L[ℝ] Space n) (B : Form n) (u v : Space n) :
    pullForm A B u v = B (A u) (A v) := by
  simp [pullForm]

/-- The pullback depends smoothly on the linear map. -/
theorem contDiff_pullForm : ContDiff ℝ ∞ (pullForm (n := n)) :=
  ((ContinuousLinearMap.compL ℝ (Space n) (Space n →L[ℝ] ℝ) (Space n →L[ℝ] ℝ)).contDiff.comp
    ((ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ).flip).contDiff).clm_comp
      ((ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n →L[ℝ] ℝ)).flip).contDiff

end Coord

namespace StandardCap

open Coord

/-- On compact sets away from the origin the stretches by factors in `[a₀, 1]` and the pullbacks by
their differentials are bounded with their derivatives. -/
theorem exists_bound_stretch {a₀ : ℝ} (ha₀ : a₀ < 1) {Z : Set (Space 3)} (hZ : IsCompact Z)
    (hZ0 : Z ⊆ {0}ᶜ) (N : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ a ∈ Icc a₀ 1, ∀ z ∈ Z, ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i (stretch a) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ i (fun w => pullForm (fderiv ℝ (stretch a) w)) z‖ ≤ C := by
  have hI : UniqueDiffOn ℝ (Icc a₀ 1) := uniqueDiffOn_Icc ha₀
  have hU : IsOpen ({0}ᶜ : Set (Space 3)) := isOpen_compl_singleton
  have hs : ContDiffOn ℝ ∞ (Function.uncurry (stretch (n := 3))) (Icc a₀ 1 ×ˢ {0}ᶜ) :=
    contDiffOn_stretch.mono (prod_mono (subset_univ _) subset_rfl)
  have hp : ContDiffOn ℝ ∞ (Function.uncurry fun a w => pullForm (fderiv ℝ (stretch (n := 3) a) w))
      (Icc a₀ 1 ×ˢ {0}ᶜ) := by
    have h1 := (continuousMultilinearCurryFin1 ℝ (Space 3) (Space 3)).contDiff.comp_contDiffOn
      (SmoothLimit.contDiffOn_iteratedFDeriv_slice hI hU hs 1)
    refine contDiff_pullForm.comp_contDiffOn (h1.congr fun p _ => ?_)
    ext v
    simp
  have hb : ∀ i, ∃ C, ∀ a ∈ Icc a₀ 1, ∀ z ∈ Z, ‖iteratedFDeriv ℝ i (stretch a) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun w => pullForm (fderiv ℝ (stretch a) w)) z‖ ≤ C := fun i => by
    obtain ⟨C₁, h₁⟩ := (isCompact_Icc.prod hZ).exists_bound_of_continuousOn
      ((SmoothLimit.contDiffOn_iteratedFDeriv_slice hI hU hs i).continuousOn.mono
        (prod_mono subset_rfl hZ0))
    obtain ⟨C₂, h₂⟩ := (isCompact_Icc.prod hZ).exists_bound_of_continuousOn
      ((SmoothLimit.contDiffOn_iteratedFDeriv_slice hI hU hp i).continuousOn.mono
        (prod_mono subset_rfl hZ0))
    exact ⟨max C₁ C₂, fun a ha z hz => ⟨(h₁ (a, z) ⟨ha, hz⟩).trans (le_max_left _ _),
      (h₂ (a, z) ⟨ha, hz⟩).trans (le_max_right _ _)⟩⟩
  choose C hC using hb
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), |C i|, le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun a ha z hz i hi => ?_⟩
  have hle : C i ≤ 1 + ∑ i ∈ Finset.range (N + 1), |C i| :=
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range_succ_iff.2 hi))).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨((hC i a ha z hz).1).trans hle, ((hC i a ha z hz).2).trans hle⟩

/-- The shrinking cylinders are smooth away from the origin. -/
theorem contDiffOn_shrinking (t : ℝ) : ContDiffOn ℝ ∞ (shrinking t) ({0}ᶜ : Set (Space 3)) :=
  Neck.isMetricOn_cylinder.contDiffOn.add (contDiffOn_shrinking_rate.const_smul t)

/-- The derivatives of the pullback of a form by a stretch are bounded by those of the form. -/
theorem norm_iteratedFDeriv_pullForm_stretch_le {H : Space 3 → Form 3}
    (hH : ContDiffOn ℝ ∞ H {0}ᶜ) {a : ℝ} {z : Space 3} (hz : z ≠ 0) {N : ℕ} {C η : ℝ}
    (hC1 : 1 ≤ C) (hC : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (stretch a) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ i (fun w => pullForm (fderiv ℝ (stretch a) w)) z‖ ≤ C)
    (hη : ∀ i ≤ N, ‖iteratedFDeriv ℝ i H (stretch a z)‖ ≤ η) {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun w => pullForm (fderiv ℝ (stretch a) w) (H (stretch a w))) z‖ ≤
      ‖ContinuousLinearMap.id ℝ (Form 3 →L[ℝ] Form 3)‖ * 2 ^ j *
        (C * (N.factorial * η * C ^ N)) := by
  have hU : IsOpen ({0}ᶜ : Set (Space 3)) := isOpen_compl_singleton
  have hst := contDiffOn_stretch_slice (n := 3) a
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 N.zero_le)
  have hcomp : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (H ∘ stretch a) z‖ ≤ N.factorial * η * C ^ N :=
    fun i hi => by
    have h1 := norm_iteratedFDerivWithin_comp_le (n := i) hH hst (WithTop.coe_le_coe.2 le_top)
      hU.uniqueDiffOn hU.uniqueDiffOn (fun w hw => stretch_ne_zero a hw) hz (C := η) (D := C)
      (fun k hk => by
        rw [iteratedFDerivWithin_of_isOpen k hU (stretch_ne_zero a hz)]
        exact hη k (hk.trans (hi.trans hj)))
      (fun k hk1 hk => by
        rw [iteratedFDerivWithin_of_isOpen k hU hz]
        exact ((hC k (hk.trans (hi.trans hj))).1).trans (le_self_pow₀ hC1 (by omega)))
    rw [iteratedFDerivWithin_of_isOpen i hU hz] at h1
    refine h1.trans ?_
    have := hi.trans hj
    gcongr
  exact SmoothLimit.norm_iteratedFDeriv_bilin_le hU
    (ContinuousLinearMap.id ℝ (Form 3 →L[ℝ] Form 3))
    (contDiff_pullForm.comp_contDiffOn (hst.fderiv_of_isOpen hU (by simp)))
    (g := H ∘ stretch a) (hH.comp hst fun w hw => stretch_ne_zero a hw) hz
    (fun i hi => (hC i (hi.trans hj)).2) hcomp

/-- The error of a neck map is the pullback by the stretch of the error of the dilation. -/
theorem pullback_sub_cylinder {G : ℝ → Space 3 → Form 3} {r t : ℝ} (ht : t < 1)
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Space 3 => TangentSpace (𝓡 3) x)}
    (hg : ∀ y, g.inner y = G t y) {z : Space 3} (hz : z ≠ 0) :
    (1 / (1 - t)) • Surgery.pullback g (fun w => r • stretch √(1 - t) w) z - Surgery.cylinder z =
      (1 / (1 - t)) • pullForm (fderiv ℝ (stretch √(1 - t)) z)
        ((dilate r (G t) - shrinking t) (stretch √(1 - t) z)) := by
  ext u v
  set φ : Space 3 → Space 3 := fun w => r • stretch √(1 - t) w with hφ
  have hd : ∀ v, fderiv ℝ φ z v = r • fderiv ℝ (stretch √(1 - t)) z v := fun v => by
    rw [hφ, fderiv_fun_const_smul (((contDiffOn_stretch_slice _).contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp))]
    rfl
  have e : Surgery.pullback g φ z u v = G t (φ z) (fderiv ℝ φ z u) (fderiv ℝ φ z v) := by
    simp [Surgery.pullback, hg, mfderiv_eq_fderiv]
  have hne : (1 : ℝ) - t ≠ 0 := by linarith
  simp only [sub_apply, smul_apply, smul_eq_mul, pullForm_apply, Pi.sub_apply, e, hd,
    shrinking_stretch ht.le hz]
  simp only [Coord.dilate, map_smul, smul_apply, smul_eq_mul, hφ]
  field_simp

end StandardCap

namespace IsStandardSolution

open Coord StandardCap

/-- `|∇Rm|²` tends to zero at infinity uniformly among the standard solutions with `|Rm|² ≤ K`
up to a time at most `τ`. -/
theorem exists_derivSq_one_le (K τ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ D, ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
      ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ', ∀ y : Space 3, D ≤ ‖y‖ → derivSq (G t) 1 y ≤ η := by
  obtain ⟨A, -, hA⟩ := exists_derivSq_one_le_exp K τ
  obtain ⟨D, -, hD⟩ := exists_mul_exp_neg_radius_le (n := 3) A one_pos hη
  exact ⟨D, fun G T h τ' hτ' hT hK t ht y hy =>
    (hA G T h τ' hτ' hT hK t ht y).trans (by simpa using hD y hy)⟩

/-- **Necks from closeness to the shrinking cylinder.** For `τ < 1` and `ε > 0`, where the
dilation by `r` of a metric is close to the shrinking cylinder at a time `t ≤ τ` on a compact shell,
with finitely many derivatives, the sphere of radius `r` is the middle sphere of an `ε`-neck of
scale `1 / (1 - t)`. -/
theorem exists_isNeck_of_dilate_close {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : Set (Space 3)) (N : ℕ) (η : ℝ), IsCompact Z ∧ Z ⊆ {0}ᶜ ∧ 0 < η ∧
      ∀ m : Space 3 → Form 3, IsMetricOn m univ → ∀ t ∈ Icc 0 τ,
      ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = m y) →
      ∀ r, 0 < r → (∀ i ≤ N, ∀ z ∈ Z,
        ‖iteratedFDeriv ℝ i (dilate r m) z - iteratedFDeriv ℝ i (shrinking t) z‖ ≤ η) →
      Surgery.IsNeck g ε (1 / (1 - t)) fun z => r • stretch √(1 - t) z := by
  set L : ℝ := ε⁻¹ with hL
  have hL0 : 0 < L := inv_pos.2 hε
  set N : ℕ := ⌈L⌉₊ with hN
  set a₀ : ℝ := √(1 - τ) with ha₀def
  have ha₀ : 0 < a₀ := Real.sqrt_pos.2 (by linarith)
  have ha₀1 : a₀ < 1 := by rw [ha₀def, Real.sqrt_lt' one_pos]; linarith
  set Z : Set (Space 3) := {z | Real.exp (-L) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp L} with hZdef
  have hZ : IsCompact Z := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : Space 3)) (r := Real.exp L)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.2)
  have hZ0 : Z ⊆ {0}ᶜ := fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1)
  obtain ⟨C, hC1, hC⟩ := exists_bound_stretch ha₀1 hZ hZ0 N
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧
      ‖ContinuousLinearMap.id ℝ (Form 3 →L[ℝ] Form 3)‖ ≤ B :=
    ⟨‖ContinuousLinearMap.id ℝ (Form 3 →L[ℝ] Form 3)‖ + 1, by positivity, by linarith⟩
  set M : ℝ := 1 / (1 - τ) * (Real.exp L) ^ (2 + N) * (B * 2 ^ N * C * (N.factorial * C ^ N)) + 1
    with hMdef
  have hM : 0 < M := by
    have : 0 < 1 - τ := by linarith
    positivity
  set η := ε / M with hη
  refine ⟨Z, N, η, hZ, hZ0, div_pos hε hM, fun m hm t ht g hg r hr0 hclose => ?_⟩
  set a := √(1 - t) with hadef
  have ha : a ∈ Icc a₀ 1 :=
    ⟨Real.sqrt_le_sqrt (by linarith [ht.2]), Real.sqrt_le_one.2 (by linarith [ht.1])⟩
  have ha0 : 0 < a := ha₀.trans_le ha.1
  have hQ : 0 < 1 / (1 - t) := one_div_pos.2 (by linarith [ht.2])
  have hshell : Surgery.shell 3 L ⊆ Z := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hmap : ∀ z ∈ Z, stretch a z ∈ Z := fun z hz => by
    have hz0 : z ≠ 0 := hZ0 hz
    have hlog : ∀ w : Space 3, w ≠ 0 → (w ∈ Z ↔ |Real.log (‖w‖ ^ 2)| ≤ 2 * L) := fun w hw => by
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
      rw [Real.log_pow, abs_le]
      simp only [hZdef, mem_ofPred_eq, ← Real.le_log_iff_exp_le hwn, ← Real.log_le_iff_le_exp hwn]
      push_cast
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hlog _ (stretch_ne_zero a hz0), log_norm_sq_stretch a hz0, abs_mul, abs_of_pos ha0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans ((hlog z hz0).1 hz)
  set φ : Space 3 → Space 3 := fun z => r • stretch a z with hφ
  have hdil : ContDiffOn ℝ ∞ (dilate r m) ({0}ᶜ : Set (Space 3)) :=
    (isMetricOn_dilate hm hr0.ne').contDiffOn.mono (subset_univ _)
  have hH : ContDiffOn ℝ ∞ (dilate r m - shrinking t) ({0}ᶜ : Set (Space 3)) :=
    hdil.sub (contDiffOn_shrinking t)
  refine ⟨hε, hQ, ?_, ?_, fun j hj z hz => ?_⟩
  · exact (((contDiffOn_stretch_slice a).const_smul r).mono fun z hz =>
      Surgery.ne_zero_of_mem_shell hz).contMDiffOn
  · exact fun p hp q hq h => injOn_stretch ha0.ne' (Surgery.ne_zero_of_mem_shell hp)
      (Surgery.ne_zero_of_mem_shell hq) (smul_right_injective _ hr0.ne' h)
  · have hjN : j ≤ N := by exact_mod_cast hj.trans (Nat.le_ceil L)
    have hzZ : z ∈ Z := hshell hz
    have hz0 : z ≠ 0 := hZ0 hzZ
    have hw := hmap z hzZ
    have hHb : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (dilate r m - shrinking t) (stretch a z)‖ ≤ η :=
      fun i hi => by
      rw [iteratedFDeriv_sub_apply
        ((hdil.contDiffAt (isOpen_compl_singleton.mem_nhds (hZ0 hw))).of_le
          (WithTop.coe_le_coe.2 le_top))
        (((contDiffOn_shrinking t).contDiffAt (isOpen_compl_singleton.mem_nhds (hZ0 hw))).of_le
          (WithTop.coe_le_coe.2 le_top))]
      exact hclose i hi _ hw
    have hest := norm_iteratedFDeriv_pullForm_stretch_le hH hz0 hC1
      (fun i hi => hC a ha z hzZ i hi) hHb hjN
    have hev : (fun w => (1 / (1 - t)) • Surgery.pullback g φ w - Surgery.cylinder w) =ᶠ[𝓝 z]
        fun w => (1 / (1 - t)) • pullForm (fderiv ℝ (stretch a) w)
          ((dilate r m - shrinking t) (stretch a w)) :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz0) fun w hw =>
        pullback_sub_cylinder (G := fun _ => m) (by linarith [ht.2] : t < 1) hg hw
    have hP : ContDiffAt ℝ ∞ (fun w => pullForm (fderiv ℝ (stretch a) w)
        ((dilate r m - shrinking t) (stretch a w))) z :=
      ((contDiff_pullForm.comp_contDiffOn ((contDiffOn_stretch_slice (n := 3) a)
      |>.fderiv_of_isOpen isOpen_compl_singleton (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))).clm_apply
      (hH.comp (contDiffOn_stretch_slice a)
        fun w hw => stretch_ne_zero a hw)).contDiffAt (isOpen_compl_singleton.mem_nhds hz0)
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' (hP.of_le (WithTop.coe_le_coe.2 le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_pos hQ]
    have hη0 : 0 ≤ η := (div_pos hε hM).le
    have h1 : ‖z‖ ^ (2 + j) ≤ Real.exp L ^ (2 + N) :=
      (pow_le_pow_left₀ (norm_nonneg _) hzZ.2 _).trans
        (pow_le_pow_right₀ (Real.one_le_exp hL0.le) (by omega))
    have h2 : (1 : ℝ) / (1 - t) ≤ 1 / (1 - τ) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [ht.2])
    have hBj : ‖ContinuousLinearMap.id ℝ (Form 3 →L[ℝ] Form 3)‖ * 2 ^ j ≤ B * 2 ^ N :=
      mul_le_mul hB (pow_le_pow_right₀ one_le_two hjN) (by positivity) hB0.le
    have hC0 : 0 ≤ C * (N.factorial * η * C ^ N) := by positivity
    refine (mul_le_mul h1 (mul_le_mul h2 (hest.trans (mul_le_mul_of_nonneg_right hBj hC0))
      (norm_nonneg _) (one_div_nonneg.2 (by linarith))) (mul_nonneg hQ.le (norm_nonneg _))
      (by positivity)).trans (le_of_eq_of_le ?_ (sub_le_self ε hη0))
    have hMη : M * η = ε := by rw [hη, mul_div_cancel₀ _ hM.ne']
    rw [← hMη, hMdef]
    ring


/-- **Necks at infinity.** For `τ < 1` and large `r`, the sphere of radius `r` at a time `t ≤ τ`
is the middle sphere of an `ε`-neck of scale `1 / (1 - t)`, uniformly among the standard solutions
with `|Rm|² ≤ K` up to a time `τ' ∈ [t, τ]`. -/
theorem exists_forall_isNeck {τ K : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
      ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ', ∀ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : Space 3 => TangentSpace (𝓡 3) x), (∀ y, g.inner y = G t y) →
      ∀ r, D ≤ r → Surgery.IsNeck g ε (1 / (1 - t)) fun z => r • stretch √(1 - t) z := by
  obtain ⟨Z, N, η, hZ, hZ0, hη, hneck⟩ := exists_isNeck_of_dilate_close hτ hτ1 hε
  choose D hD using fun i : Fin (N + 1) => exists_forall_dilate_close (K := K) (τ := τ)
    (fun η hη => exists_derivSq_one_le K τ hη) hZ hZ0 i (ε := η) hη
  have hD1 : 1 ≤ 1 + ∑ i, |D i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ i, |D i|, hD1, fun G T h τ' hτ' hT hK t ht g hg r hx => ?_⟩
  refine hneck (G t) (h.isFlowOn.isMetricOn t) t ⟨ht.1, ht.2.trans hτ'⟩ g hg r
    (one_pos.trans_le (hD1.trans hx)) fun i hi z hz => ?_
  refine hD ⟨i, Nat.lt_succ_of_le hi⟩ G T h τ' hτ' hT hK r ?_ t ht z hz
  exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))).trans
      ((le_add_of_nonneg_left zero_le_one).trans hx)

end IsStandardSolution

end Riemannian
