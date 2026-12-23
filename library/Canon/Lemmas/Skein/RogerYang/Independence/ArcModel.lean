/-
A disc around a regular arc in a closed surface, with the arc as a segment.
-/
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.Lemmas.Skein.RogerYang.Independence.BoxChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Models of arcs

A regular arc of a closed surface has a neighbourhood, inside any given one, that is a smooth disc
in which the arc is the segment `[-1, 1]`.  Extended beyond its ends, the arc is slid along itself
by a diffeomorphism into a chart where it is straight.

## Main statements

* `Skein.RogerYang.IsRegularArc.exists_arcModel`: the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Skein.RogerYang

/-- An increasing continuous function maps an open interval onto the open interval of its
values. -/
theorem image_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    f '' Ioo a b = Ioo (f a) (f b) := by
  refine subset_antisymm ?_ (intermediate_value_Ioo hab hc)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hx) hx.1,
    hm (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hab) hx.2⟩

/-- **The squeeze.**  The plane is squeezed into a rectangle so that `[-1, 1]` becomes a given
segment of the real axis. -/
theorem exists_squeeze {a A ε : ℝ} (ha : 0 < a) (haA : a < A) (hε : 0 < ε) :
    ∃ S : OpenPartialHomeomorph ℂ ℂ, S.source = univ ∧
      S.target ⊆ {z | |z.re| < A ∧ |z.im| < ε} ∧ ContDiff ℝ ∞ S ∧
      ContDiffOn ℝ ∞ S.symm S.target ∧ S (-1) = ((-a : ℝ) : ℂ) ∧ S 1 = ((a : ℝ) : ℂ) ∧
      (fun r : ℝ => S r) '' Ioo (-1) 1 = (fun r : ℝ => (r : ℂ)) '' Ioo (-a) a := by
  have hA : 0 < A := ha.trans haA
  set c : ℝ := (√(1 - (a / A) ^ 2))⁻¹ * (a / A)
  have hq : a / A < 1 := by rwa [div_lt_one hA]
  have hq2 : (a / A) ^ 2 < 1 := pow_lt_one₀ (by positivity) hq two_ne_zero
  have hc : 0 < c := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith))) (div_pos ha hA)
  let C : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  let T : ℂ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨A * z.re, ε * z.im⟩
      map_add' := fun z w => Complex.ext (by simp [mul_add]) (by simp [mul_add])
      map_smul' := fun t z => Complex.ext (by simp; ring) (by simp; ring)
      invFun := fun z => ⟨z.re / A, z.im / ε⟩
      left_inv := fun z => Complex.ext (by field_simp) (by field_simp)
      right_inv := fun z => Complex.ext (by field_simp) (by field_simp) }
  have hT : ∀ z, T z = ⟨A * z.re, ε * z.im⟩ := fun z => rfl
  let S : OpenPartialHomeomorph ℂ ℂ :=
    (C.toHomeomorph.toOpenPartialHomeomorph.trans OpenPartialHomeomorph.univUnitBall).trans
      T.toHomeomorph.toOpenPartialHomeomorph
  have hS : ∀ z, S z = T (OpenPartialHomeomorph.univUnitBall (c • z)) := fun z => rfl
  have hcS : ContDiff ℝ ∞ S :=
    T.contDiff.comp (OpenPartialHomeomorph.contDiff_univUnitBall.comp C.contDiff)
  have hsrc : S.source = univ := eq_univ_of_forall fun z => ⟨⟨trivial, trivial⟩, trivial⟩
  set h : ℝ → ℝ := fun r => (S (r : ℂ)).re
  have hreal : ∀ r : ℝ, S (r : ℂ) = ((h r : ℝ) : ℂ) := fun r => Complex.ext rfl (by
    rw [hS, hT, OpenPartialHomeomorph.univUnitBall_apply]
    simp)
  have hh : ∀ r : ℝ, h r = A * ((√(1 + (c * r) ^ 2))⁻¹ * (c * r)) := fun r => by
    simp only [h, hS, hT, OpenPartialHomeomorph.univUnitBall_apply]
    simp [mul_pow]
  have hh1 : h 1 = a := by
    have e : (1 : ℝ) + (c * 1) ^ 2 = (1 - (a / A) ^ 2)⁻¹ := by
      have h0 : 1 - (a / A) ^ 2 ≠ 0 := by linarith
      simp only [c, mul_one, mul_pow, inv_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - (a / A) ^ 2)]
      generalize (a / A) ^ 2 = u at h0 ⊢
      field_simp
      ring
    rw [hh, e, Real.sqrt_inv, inv_inv, mul_one]
    simp only [c]
    rw [← mul_assoc (√(1 - (a / A) ^ 2)), mul_inv_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne',
      one_mul, mul_div_cancel₀ _ hA.ne']
  have hhn : h (-1) = -a := by
    rw [← hh1, hh, hh]
    ring_nf
  have hinj : InjOn h (Icc (-1) 1) := fun r _ r' _ e => Complex.ofReal_injective
    (S.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) (by rw [hreal, hreal, e]))
  have hhc : ContinuousOn h (Icc (-1) 1) :=
    (Complex.continuous_re.comp (hcS.continuous.comp Complex.continuous_ofReal)).continuousOn
  have hmono : StrictMonoOn h (Icc (-1) 1) :=
    hhc.strictMonoOn_of_injOn_Icc (by norm_num) (by rw [hhn, hh1]; linarith) hinj
  refine ⟨S, hsrc, fun y hy => ?_, hcS, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, -, rfl⟩ : y ∈ S '' S.source := by rwa [S.image_source_eq_target]
    have hu : ‖OpenPartialHomeomorph.univUnitBall (c • z)‖ < 1 :=
      mem_ball_zero_iff.1 ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source trivial)
    rw [mem_ofPred_eq, hS, hT]
    simp only [abs_mul, abs_of_pos hA, abs_of_pos hε]
    exact ⟨mul_lt_of_lt_one_right hA ((Complex.abs_re_le_norm _).trans_lt hu),
      mul_lt_of_lt_one_right hε ((Complex.abs_im_le_norm _).trans_lt hu)⟩
  · exact C.symm.contDiff.comp_contDiffOn
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp T.symm.contDiff.contDiffOn
        fun y hy => hy.2.1)
  · rw [← hhn, ← hreal]; norm_num
  · rw [← hh1, ← hreal]; norm_num
  · have himg := image_Ioo_of_strictMonoOn (by norm_num : (-1 : ℝ) ≤ 1) hhc hmono
    rw [hhn, hh1] at himg
    rw [← himg, image_image]
    exact image_congr fun r _ => hreal r

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- **A disc around an arc.**  Inside every neighbourhood a regular arc of a closed surface is the
segment `[-1, 1]` of a smooth open disc. -/
theorem IsRegularArc.exists_arcModel [T2Space M] [CompactSpace M] {k : ℝ → M}
    (hk : IsRegularArc k 0 1) {U : Set M} (hU : IsOpen U) (hkU : k '' Icc 0 1 ⊆ U) :
    ∃ e : ℂ → M, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧ range e ⊆ U ∧
      e (-1) = k 0 ∧ e 1 = k 1 ∧ k '' Ioo 0 1 = (fun r : ℝ => e r) '' Ioo (-1) 1 := by
  obtain ⟨a', b', K, ha', hb', hK, hKk⟩ := hk.exists_extension
  set η := min (-a') (b' - 1)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 := min_le_left (-a') (b' - 1)
  have hη2 := min_le_right (-a') (b' - 1)
  -- the arc in the middle of a longer one
  set γ : ℝ → M := fun s => K ((1 / 2 + η) * s + 1 / 2)
  have hγ : IsRegularArc γ (-1) 1 := hK.comp_affine (by norm_num) (by positivity)
    fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  set s₁ : ℝ := (1 / 2) / (1 / 2 + η) with hs₁def
  have hs₁ : 0 < s₁ := by positivity
  have hs₁1 : s₁ < 1 := by rw [hs₁def, div_lt_one (by positivity)]; linarith
  have hks : ∀ s ∈ Icc (-s₁) s₁, γ s = k ((1 / 2 + η) * s + 1 / 2) := fun s hs => by
    have e : (1 / 2 + η) * s₁ = 1 / 2 := by rw [hs₁def]; field_simp
    exact hKk ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨r, X, hr, hr1, hXs, hXsm, hXinv, hXγ⟩ := hγ.exists_boxChart
  -- the slide of the arc into the chart
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < r / 4 by positivity) hs₁1
  set ε' : ℝ := r / 4 with hε'
  set φ : ℝ → ℝ := fun s => ε' * s + (1 - ε') * s ^ (2 * N + 1) with hφdef
  have hφd : ∀ s, HasDerivAt φ (ε' + (1 - ε') * ((2 * N + 1 : ℕ) * s ^ (2 * N))) s := fun s => by
    simpa using (((hasDerivAt_id s).const_mul ε').fun_add
      (((hasDerivAt_id s).fun_pow (2 * N + 1)).const_mul (1 - ε')))
  have hφpos : ∀ s, 0 < deriv φ s := fun s => by
    rw [(hφd s).deriv]
    have : 0 ≤ s ^ (2 * N) := (even_two_mul N).pow_nonneg s
    have : (0 : ℝ) ≤ (1 - ε') * ((2 * N + 1 : ℕ) * s ^ (2 * N)) :=
      mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) this)
    linarith
  have hφc : ContDiff ℝ ∞ φ := by fun_prop
  have hodd : ∀ s, φ (-s) = -φ s := fun s => by
    simp only [φ, (odd_two_mul_add_one N).neg_pow]
    ring
  have hφ1 : φ 1 = 1 := by simp only [φ, one_pow]; ring
  obtain ⟨f, -, hf⟩ := Manifold.exists_diffeomorph_slide (I := 𝓡 2) (ι := Unit)
    (γ := fun _ => γ) (fun _ => hγ.contMDiffOn)
    (fun _ t ht h0 => hγ.mfderivWithin_ne_zero t ht (by
      have h1 := DFunLike.congr_fun h0 (1 : ℝ)
      exact h1))
    (fun i j t ht s hs e => ⟨Subsingleton.elim i j, hγ.injOn ht hs e⟩)
    (φ := fun _ => φ) (fun _ => hφc) (fun _ t _ => hφpos t)
    (fun _ => by rw [hodd, hφ1]) (fun _ => hφ1)
  set a := φ s₁ with hadef
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hφ0 : φ 0 = 0 := by simp [φ]
  have ha : 0 < a := hφ0 ▸ hφm hs₁
  have har : a < r / 2 := by
    have h1 : s₁ ^ (2 * N + 1) ≤ s₁ ^ N := pow_le_pow_of_le_one hs₁.le hs₁1.le (by omega)
    have h2 : ε' * s₁ ≤ ε' := mul_le_of_le_one_right (by positivity) hs₁1.le
    have h3 : (1 - ε') * s₁ ^ (2 * N + 1) ≤ 1 * s₁ ^ (2 * N + 1) :=
      mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ ε' by positivity]) (by positivity)
    simp only [hadef, φ]
    linarith
  have hseg : ∀ s : ℝ, |s| ≤ s₁ → f.symm (X (φ s : ℂ)) = γ s := fun s hs => by
    have hs' := abs_le.1 hs
    have hφs : |φ s| ≤ a := abs_le.2 ⟨hodd s₁ ▸ hφm.monotone hs'.1, hφm.monotone hs'.2⟩
    rw [hXγ _ (by linarith), ← hf () s ⟨by linarith, by linarith⟩, f.symm_apply_apply]
  -- a rectangle around the segment that goes into `U`
  set W : Set ℂ := X.source ∩ (fun z => f.symm (X z)) ⁻¹' U
  have hW : IsOpen W :=
    (f.symm.continuous.comp_continuousOn X.continuousOn).isOpen_inter_preimage X.open_source hU
  have hsW : (fun s : ℝ => (s : ℂ)) '' Icc (-a) a ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ : x ∈ φ '' Icc (-s₁) s₁ := by
      refine intermediate_value_Icc (by linarith) hφc.continuous.continuousOn ?_
      rwa [hodd]
    refine ⟨by rw [hXs]; exact ⟨by
      rw [Complex.ofReal_re, abs_lt]; constructor <;> linarith [hx.1, hx.2],
      by simpa using hr⟩, ?_⟩
    show f.symm (X (φ s : ℂ)) ∈ U
    rw [hseg s (abs_le.2 hs), hks s hs]
    have e : (1 / 2 + η) * s₁ = 1 / 2 := by rw [hs₁def]; field_simp
    exact hkU ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hW hsW
  obtain ⟨S, hSsrc, hStgt, hSc, hSinv, hSn, hS1, hSimg⟩ :=
    exists_squeeze ha (show a < a + δ / 4 by linarith) (show 0 < δ / 4 by positivity)
  have hSW : ∀ z, S z ∈ W := fun z => by
    obtain ⟨h1, h2⟩ := hStgt (S.map_source (by rw [hSsrc]; trivial) : S z ∈ S.target)
    rw [abs_lt] at h1
    refine hthick (Metric.mem_thickening_iff.2 ⟨((max (-a) (min (S z).re a) : ℝ) : ℂ),
      mem_image_of_mem _ ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩, ?_⟩)
    have hre : |(S z).re - max (-a) (min (S z).re a)| ≤ δ / 4 := by
      rw [abs_le]
      rcases le_total (S z).re a with h | h
      · rw [min_eq_left h]
        rcases le_total (-a) (S z).re with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
      · rw [min_eq_right h, max_eq_right (by linarith)]; constructor <;> linarith
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linarith
  have hsrc : (S.trans X).source = univ := eq_univ_of_forall fun z => by
    simp only [OpenPartialHomeomorph.trans_source, hSsrc, univ_inter, mem_preimage]
    exact (hSW z).1
  have he : IsOpenEmbedding fun z => f.symm (X (S z)) :=
    f.symm.toHomeomorph.isOpenEmbedding.comp ((S.trans X).isOpenEmbedding hsrc)
  have hXat : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ X (S z) := fun z =>
    hXsm.contMDiffAt (X.open_source.mem_nhds (hSW z).1)
  have hesm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun z => f.symm (X (S z)) := fun z =>
    f.symm.contMDiff.contMDiffAt.comp z
      ((hXat z).comp z hSc.contMDiff.contMDiffAt)
  refine ⟨fun z => f.symm (X (S z)), he, hesm, fun z => ?_, ?_, ?_, ?_, ?_⟩
  · refine injective_mfderiv_of_leftInverse (g := fun y => S.symm (X.symm (f y)))
      ((hesm z).mdifferentiableAt (by simp)) ?_ (Eventually.of_forall fun w => ?_)
    · have hSz : S z ∈ S.target := S.map_source (by rw [hSsrc]; trivial)
      have hXz : X (S z) ∈ X.target := X.map_source (hSW z).1
      refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) (g := S.symm) (f := fun y => X.symm (f y)) _
        ?_ (MDifferentiableAt.comp (I' := 𝓡 2) (g := X.symm) (f := f) _ ?_
          ((f.contMDiff _).mdifferentiableAt (by simp)))
      · rw [f.apply_symm_apply, X.left_inv (hSW z).1]
        exact ((hSinv.contDiffAt (S.open_target.mem_nhds hSz)).differentiableAt (by simp)
          ).mdifferentiableAt
      · rw [f.apply_symm_apply]
        exact (hXinv.contMDiffAt (X.open_target.mem_nhds hXz)).mdifferentiableAt (by simp)
    · simp only [Function.comp_apply, f.apply_symm_apply, X.left_inv (hSW w).1, id,
        S.left_inv (show w ∈ S.source by rw [hSsrc]; trivial)]
  · rintro _ ⟨z, rfl⟩
    exact (hSW z).2
  · have hm : -s₁ ∈ Icc (-s₁) s₁ := left_mem_Icc.2 (by linarith)
    show f.symm (X (S (-1))) = k 0
    rw [hSn, hadef, ← hodd, hseg _ (by rw [abs_neg, abs_of_pos hs₁]), hks _ hm]
    congr 1
    rw [hs₁def]
    field_simp
    ring
  · have hm : s₁ ∈ Icc (-s₁) s₁ := right_mem_Icc.2 (by linarith)
    show f.symm (X (S 1)) = k 1
    rw [hS1, hadef, hseg _ (le_of_eq (abs_of_pos hs₁)), hks _ hm]
    congr 1
    rw [hs₁def]
    field_simp
    ring
  · have h1 : (fun r : ℝ => f.symm (X (S r))) '' Ioo (-1) 1 =
        (fun x : ℝ => f.symm (X (x : ℂ))) '' Ioo (-a) a := by
      have := congrArg (fun A : Set ℂ => (fun z => f.symm (X z)) '' A) hSimg
      simpa only [image_image] using this
    have h2 : Ioo (-a) a = φ '' Ioo (-s₁) s₁ := by
      rw [image_Ioo_of_strictMonoOn (by linarith) hφc.continuous.continuousOn
        (hφm.strictMonoOn _), hodd]
    have h3 : Ioo (0 : ℝ) 1 = (fun s => (1 / 2 + η) * s + 1 / 2) '' Ioo (-s₁) s₁ := by
      rw [image_affine_Ioo (by positivity)]
      congr 1 <;> rw [hs₁def] <;> field_simp <;> ring
    rw [h1, h2, h3, image_image, image_image]
    exact image_congr fun s hs => by
      rw [hseg s (abs_le.2 ⟨hs.1.le, hs.2.le⟩), hks s (Ioo_subset_Icc_self hs)]

end Skein.RogerYang

end
