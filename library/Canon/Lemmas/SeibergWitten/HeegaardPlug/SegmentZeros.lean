/-
Paths of exact fields with cubic zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CubicZeroBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment

/-!
# Paths of fields with cubic zeros

On the way from linear zeros to cubic ones the zeros are mild, with the same constants for all
fields.

## Main result

* `SeibergWitten.HeegaardPlug.isMildPath_of_isCubicZero`: paths of fields in one frame.
-/

open Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace ExactField

private theorem density_eq_zero {F : ExactField o} {x : M} (h : F.field x = 0) :
    F.density x = 0 := by
  rw [density, F.form_vector, h]
  simp

private theorem dirDeriv_sum {F : ExactField o} {J : Type*} {φ : J → M → ℝ}
    (hφ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (φ j)) (s : Finset J) (x : M) (v : Fin 3 → ℝ) :
    F.dirDeriv (∑ j ∈ s, φ j) x v = ∑ j ∈ s, F.dirDeriv (φ j) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact F.dirDeriv_zero x v
  | insert j s hj hs =>
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (∑ j ∈ s, φ j) :=
      contMDiff_finsetSum' fun j _ => hφ j
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← hs]
    exact congrArg (fun A => A (F.vector v x)) (mfderiv_add ((hφ j).mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp)))

section Path

variable {J : Type*} {σ : J → ℝ} {ρ c : ℝ} {f : J → OpenPartialHomeomorph (ℂ × ℝ) M}
  {r : J → ℝ} {G : ℝ → ExactField o} {t : ℝ → ℝ}

section Smooth

variable (hform : IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => (G s).frame k x)

include hform

/-- The components of the one-form depend continuously on the parameter and on the point. -/
private theorem continuous_form (k : Fin 3) :
    Continuous fun p : ℝ × M => (G p.1).form p.2 ![(G p.1).frame k p.2] := by
  simp only [Matrix.vec_single_eq_const]
  exact (continuous_apply k).comp hform.continuous

variable (hframe : ∀ s, (G s).frame = (G 0).frame)

include hframe

/-- The fields of a smooth path of one-forms in one frame are a smooth family. -/
private theorem isSmoothFunctionFamily_field : IsSmoothFunctionFamily fun s => (G s).field := by
  have hE : LargeField.IsFrameFamily fun s => (G s).frame := by
    rw [funext hframe]
    exact LargeField.isFrameFamily_const (G 0).isFrame
  exact (hE.frameCurl (he := fun s => (G s).isFrame) hform).congr fun p =>
    (congrFun (G p.1).exactForm_eq p.2).symm

/-- The value of the one-form on the field depends continuously on the parameter and on the
point. -/
private theorem continuous_uncurry_density : Continuous fun p : ℝ × M => (G p.1).density p.2 :=
  (continuous_finsetSum Finset.univ fun k _ => ((continuous_apply k).comp
    (isSmoothFunctionFamily_field hform hframe).continuous).mul
      (continuous_form hform k)).congr fun p => ((G p.1).form_vector p.2 _).symm

end Smooth

section Bounds

variable [T2Space M] [CompactSpace M] [Finite J] (hσ : ∀ j, |σ j| = 1) (hρ : 0 < ρ) (hc : 0 < c)
  (hframe : ∀ s, (G s).frame = (G 0).frame)
  (hform : IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => (G s).frame k x)
  (ht : ∀ s ∈ Icc (0 : ℝ) 1, t s ∈ Icc (0 : ℝ) 1)
  (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsCubicZero (σ j) ρ ((1 - t s) / 2) (t s * c) (f j))
  (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∀ j, x ≠ f j 0) → 0 < (G s).density x)
  (hr : ∀ j, 0 < r j) (hrc : ∀ j, 12 * c * r j ^ 2 ≤ 1) (hrf : ∀ j, closedBall 0 (r j) ⊆
    (f j).source ∩ f j ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f j 0)).source)

include hσ hρ hc hframe hform ht hf hd hr hrc hrf

/-- The volume of the set of the points with a small field. -/
private theorem exists_forall_volume_le [MeasurableSpace M] [BorelSpace M] :
    ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0, (frameVolume (G s).frame).real
      {x | √((G s).field x ⬝ᵥ (G s).field x) ≤ ε} ≤ C * ε ^ (7 / 3 : ℝ) := by
  cases nonempty_fintype J
  have := isLocallyFiniteMeasure_frameVolume (G 0).isFrame
  choose C hC0 hC using fun j =>
    (hf 0 (left_mem_Icc.2 zero_le_one) j).exists_volume_le hρ (hr j) (hrf j)
  have hfc := (isSmoothFunctionFamily_field hform hframe).continuous
  -- off the balls the fields have a positive length
  have hU : IsOpen (⋃ j, f j '' ball 0 (r j)) := isOpen_iUnion fun j =>
    (f j).isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans ((hrf j).trans inter_subset_left))
  obtain ⟨b, hb, hbU⟩ := (isCompact_Icc.prod hU.isClosed_compl.isCompact).exists_forall_le'
    (hfc.dotProduct hfc).sqrt.continuousOn (a := 0) (fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ _) =>
      Real.sqrt_pos.2 ((Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' fun h =>
        (hd p.1 hp.1 p.2 fun j hj =>
          hp.2 (mem_iUnion.2 ⟨j, 0, mem_ball_self (hr j), hj.symm⟩)).ne'
            (density_eq_zero (dotProduct_self_eq_zero.1 h))))
  set μ := frameVolume (G 0).frame
  set e : ℝ := (3 : ℝ)⁻¹
  refine ⟨∑ j, C j * (4 / c ^ e) + μ.real univ / b ^ (7 / 3 : ℝ), fun s hs ε hε => ?_⟩
  have h0 : 0 ≤ ∑ j, C j * (4 / c ^ e) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hC0 j) (by positivity)
  rw [hframe s, add_mul]
  by_cases h : b ≤ ε
  · refine (measureReal_mono (subset_univ _)).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le h (by norm_num)) measureReal_nonneg
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    set α : Fin 3 → ℝ := ![(ε / c) ^ e, 4 * ε, ε]
    have hα : 0 ≤ α := fun i => by fin_cases i <;> simp [α] <;> positivity
    rw [Finset.sum_mul]
    refine (measureReal_mono (fun x hx => ?_)).trans ((measureReal_iUnion_fintype_le
      fun j => f j '' (closedBall 0 (r j) ∩
        {p | |p.1.re| ≤ α 0 ∧ |p.1.im| ≤ α 1 ∧ |p.2| ≤ α 2})).trans (Finset.sum_le_sum fun j _ =>
          (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hC0 j) (Finset.prod_nonneg fun i _ => hα i))
            (hC j α hα)).trans_eq ?_))
    · obtain ⟨j, p, hp, rfl⟩ :=
        mem_iUnion.1 (by_contra fun hxU => h ((hbU (s, x) ⟨hs, hxU⟩).trans hx))
      have hp' := ball_subset_closedBall hp
      obtain ⟨-, h1, h2, h3⟩ :=
        (hf s hs j).field_bounds (hσ j) hc (ht s hs) (hrc j) (hrf j hp').1 hp'
      refine mem_iUnion.2 ⟨j, p, ⟨hp', ?_, h2.trans ?_, h3.trans hx⟩, rfl⟩
      · have h4 : |p.1.re| ^ 3 ≤ ε / c := (le_div_iff₀' hc).2 (h1.trans hx)
        have h5 := Real.rpow_le_rpow (by positivity) h4 (show 0 ≤ e by positivity)
        have h6 := Real.pow_rpow_inv_natCast (abs_nonneg p.1.re) three_ne_zero
        rw [Nat.cast_ofNat] at h6
        exact h6.ge.trans h5
      · exact mul_le_mul_of_nonneg_left hx four_pos.le
    · have h1 : ε ^ (7 / 3 : ℝ) = ε ^ e * ε * ε := by
        rw [← Real.rpow_add_one hε.ne', ← Real.rpow_add_one hε.ne']
        norm_num [e]
      rw [Fin.prod_univ_three, h1]
      change C j * ((ε / c) ^ e * (4 * ε) * ε) = _
      rw [Real.div_rpow hε.le hc.le]
      ring

/-- The functions that increase along the fields near the zeros. -/
private theorem exists_forall_energy : ∃ K k : ℝ, 0 < k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0,
    ∃ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, ∀ y : Fin 3 → ℝ, y ⬝ᵥ y ≤ 1 →
      |(G s).form x (fun _ => (G s).vector y x) + (G s).dirDeriv φ x y| ≤ K ∧
        k * √((G s).field x ⬝ᵥ (G s).field x) - ε ≤
          (G s).density x + (G s).dirDeriv φ x ((G s).field x) := by
  cases nonempty_fintype J
  have hrf' (j) : closedBall 0 (r j) ⊆ (f j).source := (hrf j).trans inter_subset_left
  have hr2 (j) : ball (0 : ℂ × ℝ) (r j / 2) ⊆ closedBall 0 (r j) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (hr j).le))
  choose B hB0 hB using fun j =>
    (hf 0 (left_mem_Icc.2 zero_le_one) j).exists_saddle (hσ j) hρ (hr j) (hrf' j)
  have hfc := (isSmoothFunctionFamily_field hform hframe).continuous
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨A, hA⟩ : ∃ A, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, √((G s).field x ⬝ᵥ (G s).field x) ≤ A := by
    obtain ⟨A, hA⟩ := hI.bddAbove_image (hfc.dotProduct hfc).sqrt.continuousOn
    exact ⟨A, fun s hs x => hA ⟨(s, x), ⟨hs, mem_univ x⟩, rfl⟩⟩
  obtain ⟨A', hA'⟩ : ∃ A', ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ∑ k, |(G s).form x ![(G s).frame k x]| ≤ A' := by
    obtain ⟨A, hA⟩ := hI.bddAbove_image (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_form hform k).abs).continuousOn
    exact ⟨A, fun s hs x => hA ⟨(s, x), ⟨hs, mem_univ x⟩, rfl⟩⟩
  set U : Set M := ⋃ j, f j '' ball 0 (r j / 2)
  set V : Set M := ⋃ j, f j '' (closedBall 0 (r j) \ ball 0 (r j / 2))
  have hU : IsOpen U := isOpen_iUnion fun j =>
    (f j).isOpen_image_of_subset_source isOpen_ball ((hr2 j).trans (hrf' j))
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j =>
    (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      ((f j).continuousOn.mono (sdiff_subset.trans (hrf' j)))).isClosed
  obtain ⟨b, hb, hbD⟩ := (isCompact_Icc.prod
    (hU.isClosed_compl.union hV).isCompact).exists_forall_le'
      (continuous_uncurry_density hform hframe).continuousOn (a := 0) (by
        rintro ⟨s, x⟩ ⟨hs, hx | hx⟩
        · exact hd s hs x fun j hj =>
            hx (mem_iUnion.2 ⟨j, 0, mem_ball_self (half_pos (hr j)), hj.symm⟩)
        · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
          refine hd s hs _ fun i hi => hp.2 ?_
          rw [(hf s hs j).eq_zero (hσ j) hc (ht s hs) (hrc j) (hrf' j hp.1) hp.1
            ((congrArg (G s).field hi).trans (hf s hs i).field_zero)]
          exact mem_ball_self (half_pos (hr j)))
  have hD0 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : M) : 0 ≤ (G s).density x := by
    by_cases h : ∀ j, x ≠ f j 0
    · exact (hd s hs x h).le
    · push Not at h
      obtain ⟨j, rfl⟩ := h
      exact (density_eq_zero (hf s hs j).field_zero).ge
  have hG (s : ℝ) (φ : M → ℝ) (x : M) (v : Fin 3 → ℝ) :
      (G s).dirDeriv φ x v = (G 0).dirDeriv φ x v := by
    rw [dirDeriv, dirDeriv, vector, vector, hframe s]
  set D := ∑ j, B j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => hB0 j
  have hk : 0 < (D + 1) * |A| + 1 := by positivity
  set k := b / ((D + 1) * |A| + 1)
  have hk0 : 0 < k := div_pos hb hk
  refine ⟨A' + k * D, k, hk0, fun s hs ε hε => ?_⟩
  choose φ hφ h1 h2 h3 using fun j => hB j (ε / k) (by positivity)
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (∑ j, φ j) := contMDiff_finsetSum' fun j _ => hφ j
  have h5 (x v) : (G s).dirDeriv (k • ∑ j, φ j) x v = k * ∑ j, (G 0).dirDeriv (φ j) x v := by
    rw [hG, ← dirDeriv_sum hφ]
    exact congrArg (fun A => A ((G 0).vector v x))
      (const_smul_mfderiv (h4.mdifferentiableAt (by simp)) k)
  have h6 (x v) : |∑ j, (G 0).dirDeriv (φ j) x v| ≤ D * √(v ⬝ᵥ v) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 j x v)
  refine ⟨k • ∑ j, φ j, contMDiff_const.mul h4, fun x v hv => ⟨?_, ?_⟩⟩
  · rw [h5, (G s).form_vector]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (hA' s hs x))
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_iff_mul_self_le_one.2 ?_)
      exact (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i)).trans hv
    · rw [abs_mul, abs_of_pos hk0]
      exact mul_le_mul_of_nonneg_left ((h6 x v).trans
        (mul_le_of_le_one_right hD (Real.sqrt_le_one.2 hv))) hk0.le
  · rw [h5]
    by_cases hx : x ∈ Uᶜ ∪ V
    · have h7 : k * ((D + 1) * |A| + 1) = b := div_mul_cancel₀ b hk.ne'
      have h8 := (hA s hs x).trans (le_abs_self A)
      have h9 := (h6 x ((G s).field x)).trans (mul_le_mul_of_nonneg_left h8 hD)
      have h10 := mul_le_mul_of_nonneg_left (abs_le.1 h9).1 hk0.le
      have h11 := mul_le_mul_of_nonneg_left h8 hk0.le
      linarith [hbD (s, x) ⟨hs, hx⟩]
    · rw [mem_union, not_or, notMem_compl_iff] at hx
      have h7 (j) (p : ℂ × ℝ) (hp : p ∈ ball 0 (r j / 2)) (hpx : f j p = x) :
          max 0 (√((G s).field x ⬝ᵥ (G s).field x) - ε / k) ≤
            (G 0).dirDeriv (φ j) x ((G s).field x) := by
        subst hpx
        obtain ⟨⟨l, hl, h8⟩, -⟩ := (hf s hs j).field_bounds (hσ j) hc (ht s hs) (hrc j)
          (hrf' j (hr2 j hp)) (hr2 j hp)
        exact h3 j p hp l hl _ h8
      have h8 (j) : 0 ≤ (G 0).dirDeriv (φ j) x ((G s).field x) := by
        by_cases hxj : x ∈ f j '' closedBall 0 (r j)
        · obtain ⟨p, hp, hpx⟩ := hxj
          refine (le_max_left _ _).trans (h7 j p (by_contra fun h => hx.2 ?_) hpx)
          exact mem_iUnion.2 ⟨j, p, ⟨hp, h⟩, hpx⟩
        · exact (h2 j x hxj _).ge
      obtain ⟨j, p, hp, hpx⟩ := mem_iUnion.1 hx.1
      have h9 := ((le_max_right _ _).trans (h7 j p hp hpx)).trans
        (Finset.single_le_sum (fun j _ => h8 j) (Finset.mem_univ j))
      have h10 := mul_le_mul_of_nonneg_left h9 hk0.le
      rw [mul_sub, mul_div_cancel₀ _ hk0.ne'] at h10
      linarith [hD0 hs x]

end Bounds

end Path

end ExactField

open ExactField

/-- **Paths of fields with cubic zeros** are mild, if the coefficients of the zeros are those of a
segment at the times `t s`. -/
theorem isMildPath_of_isCubicZero [T2Space M] [CompactSpace M] {J : Type*} [Finite J] {σ : J → ℝ}
    (hσ : ∀ j, |σ j| = 1) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} {G : ℝ → ExactField o}
    (hframe : ∀ s, (G s).frame = (G 0).frame)
    (hform : IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => (G 0).frame k x) {t : ℝ → ℝ}
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, t s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, (G s).IsCubicZero (σ j) ρ ((1 - t s) / 2) (t s * c) (f j))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∀ j, x ≠ f j 0) → 0 < (G s).density x) :
    IsMildPath G := by
  replace hform : IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => (G s).frame k x :=
    hform.congr fun p => by simp only [hframe p.1]
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h0 (j : J) : ∃ r > 0, 12 * c * r ^ 2 ≤ 1 ∧ closedBall 0 r ⊆
      (f j).source ∩ f j ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f j 0)).source := by
    obtain ⟨r, hr, hrf⟩ := nhds_basis_closedBall.mem_iff.1 (((f j).isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin 3)) (f j 0)).open_source).mem_nhds
        ⟨(hf 0 (left_mem_Icc.2 zero_le_one) j).zero_mem, mem_chart_source _ _⟩)
    refine ⟨min r (12 * c + 1)⁻¹, by positivity, ?_,
      (closedBall_subset_closedBall (min_le_left _ _)).trans hrf⟩
    have h1 : (min r (12 * c + 1)⁻¹) ^ 2 ≤ (12 * c + 1)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  choose r hr hrc hrf using h0
  obtain ⟨C, hC⟩ := exists_forall_volume_le hσ hρ hc hframe hform ht hf hd hr hrc hrf
  obtain ⟨K, k, hk, hK⟩ := exists_forall_energy hσ hρ hc hframe hform ht hf hd hr hrc hrf
  refine ⟨?_, hform, isSmoothFunctionFamily_field hform hframe, fun s hs => ⟨fun x hx => ?_,
    fun x hx => ?_, ⟨C, 7 / 3, by norm_num, hC s hs⟩, K, k, hk, hK s hs⟩,
    ⟨C, 7 / 3, by norm_num, hC⟩, K, k, hk, hK⟩
  · rw [funext hframe]
    exact LargeField.isFrameFamily_const (G 0).isFrame
  · exact hd s hs x fun j hj => hx (hj ▸ (hf s hs j).field_zero)
  · have h1 (x : M) : 0 ≤ (G s).density x := by
      by_cases h : (G s).field x = 0
      · exact (density_eq_zero h).ge
      · exact (hd s hs x fun j hj => h (hj ▸ (hf s hs j).field_zero)).le
    obtain ⟨j, rfl⟩ : ∃ j, x = f j 0 := by
      by_contra! h
      exact (hd s hs x h).ne' (density_eq_zero hx)
    have h2 := ht s hs
    refine (hf s hs j).form_eq_zero (hσ j) ?_ ?_ (mul_nonneg h2.1 hc.le) ?_ h1
    · linarith [h2.2]
    · linarith [h2.1]
    · rcases h2.2.lt_or_eq with h | h
      · nlinarith [mul_nonneg h2.1 hc.le]
      · simpa [h] using hc

end SeibergWitten.HeegaardPlug
