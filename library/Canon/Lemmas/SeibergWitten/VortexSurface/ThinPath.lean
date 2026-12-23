/-
Contact forms changed in thin tubes: the path of data and the energy of the connection zero.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FramePath
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.Manifold.CurveVolume
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.SeibergWitten.Generic.Piece
import Canon.Lemmas.SeibergWitten.LargeField.ZeroEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# Thin changes of a contact form

A contact form and its frame are changed in thin tubes around closed orbits, with bounds for the
first derivatives.  The change is a slow path of data, and the energy of the connection zero hardly
changes, as the tubes have little volume.

## Main results

* `SeibergWitten.VortexSurface.exists_isSlow_of_isFrameChange`: the path of data.
* `SeibergWitten.VortexSurface.IsZeroEnergy.eventually_abs_sub_le`: the energy.
-/

open EmbeddedContact.Flat Filter Manifold MeasureTheory
open FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ}

private theorem exists_hasDerivAt_sin_sq (s : ℝ) :
    ∃ w, |w| ≤ 4 ∧ HasDerivAt (fun s => Real.sin (Real.pi / 2 * s) ^ 2) w s := by
  refine ⟨Real.sin (Real.pi / 2 * s) * Real.cos (Real.pi / 2 * s) * Real.pi, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have h := mul_le_mul (mul_le_one₀ (Real.abs_sin_le_one (Real.pi / 2 * s)) (abs_nonneg _)
      (Real.abs_cos_le_one (Real.pi / 2 * s))) Real.pi_le_four Real.pi_pos.le zero_le_one
    linarith
  · refine ((((hasDerivAt_id s).const_mul (Real.pi / 2)).sin).fun_pow 2).congr_deriv ?_
    simp
    ring

/-- A matrix near the identity hardly changes another one. -/
private theorem abs_le_of_mul_eq {B M W : Matrix (Fin 3) (Fin 3) ℝ} (h : B * M = W) {c : ℝ}
    (hc : c ≤ 1 / 100) (hM : ∀ i j, |M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ c)
    (hW : ∀ i j, |W i j| ≤ 4 * c) (i j : Fin 3) : |B i j| ≤ 5 * c := by
  obtain ⟨⟨k, l⟩, hkl⟩ := Finite.exists_max fun p : Fin 3 × Fin 3 => |B p.1 p.2|
  refine (hkl (i, j)).trans ?_
  have h1 : B = W - B * (M - 1) := by rw [Matrix.mul_sub, h, mul_one, sub_sub_cancel]
  have h2 := congrFun (congrFun h1 k) l
  have h3 : |(B * (M - 1)) k l| ≤ 3 * (|B k l| * c) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (|B k l| * c)
      fun m _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (hkl (k, m)) (hM m l) (abs_nonneg _) (abs_nonneg _)
  have h4 : |B k l| ≤ 4 * c + 3 * (|B k l| * c) := by
    conv_lhs => rw [h2]
    exact (abs_sub _ _).trans (add_le_add (hW k l) h3)
  nlinarith [abs_nonneg (B k l)]

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem differentiable_apply {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    {A : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ∀ s y, A s y = α y + Real.smoothTransition s • (α' y - α y)) (y : Y)
    (w : TangentSpace (𝓡 3) y) : Differentiable ℝ fun s => A s y fun _ => w := by
  have h (s : ℝ) : (A s y fun _ => w) =
      (α y fun _ => w) + Real.smoothTransition s * ((α' y fun _ => w) - α y fun _ => w) := by
    rw [hA]
    rfl
  simp only [h]
  exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).mul_const _
    ).const_add _

omit [CompactSpace Y] [T2Space Y] in
/-- The frames and forms of a slow path from `e` and `α` remain near them. -/
private theorem path_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {E : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {c K : ℝ} (hc : c ≤ 1) (hE : E 0 = e)
    (hM : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix he (E p.1) p.2 i j)
    {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    {A : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hA0 : A 0 = α)
    (hA : ∀ s y, A s y = α y + Real.smoothTransition s • (α' y - α y))
    (hs : ∀ s y i, (∀ j, |deriv (fun s => frameMatrix he (E s) y i j) s| ≤ c) ∧
      |deriv (fun s => A s y fun _ => e i y) s| ≤ c)
    (hK : ∀ y i, |α y fun _ => e i y| ≤ K) {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) (y : Y) (i : Fin 3) :
    (∀ j, |frameMatrix he (E s) y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ c) ∧
      (∀ (a : Fin 3 → ℝ) (b : ℝ), (∀ j, |a j| ≤ b) →
        |∑ j, frameMatrix he (E s) y i j * a j| ≤ 6 * b) ∧
      |A s y fun _ => E s i y| ≤ 6 * (K + 1) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hs 0 y 0).2
  have h0 {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h1 : ∀ s, |deriv f s| ≤ c) : |f s - f 0| ≤ c := by
    refine (convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ => hf s) (fun s _ => h1 s)
      (mem_univ 0) (mem_univ s)).trans (mul_le_of_le_one_right hc0 ?_)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have h1 (j : Fin 3) :
      |frameMatrix he (E s) y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ c := by
    have h2 : |frameMatrix he (E s) y i j - frameMatrix he (E 0) y i j| ≤ c :=
      h0 (((hM i j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp))
        fun s => (hs s y i).1 j
    rwa [hE, frameMatrix_self] at h2
  have h2 (a : Fin 3 → ℝ) (b : ℝ) (ha : ∀ j, |a j| ≤ b) :
      |∑ j, frameMatrix he (E s) y i j * a j| ≤ 6 * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * b)
      fun j _ => ?_).trans_eq (by simp; ring))
    rw [abs_mul]
    refine mul_le_mul ?_ (ha j) (abs_nonneg _) zero_le_two
    have h3 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    linarith [h1 j, abs_sub_abs_le_abs_sub (frameMatrix he (E s) y i j)
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)]
  refine ⟨h1, h2, ?_⟩
  rw [apply_eq_sum_frameMatrix_mul he]
  refine h2 _ _ fun j => ?_
  have h3 := h0 (differentiable_apply hA y (e j y)) fun s => (hs s y j).2
  rw [hA0] at h3
  linarith [hK y j, abs_sub_abs_le_abs_sub (A s y fun _ => e j y) (α y fun _ => e j y)]

/-- **The path of a thin change** of a contact form is slow. -/
theorem exists_isSlow_of_isFrameChange {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : IsReebFrame o he α v)
    {ι : Type} [Finite ι]
    {Ψ : ι → ℝ × ℂ → Y} {T ρ : ι → ℝ} {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (he0 : ∀ i t, e 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      e 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      e 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I))
    {n : Y → Fin 3 → ℝ} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) (C : ℝ) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ K, ∀ c > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v' : Y → Fin 3 → ℝ),
      IsReebFrame o he' α' v' → IsFrameChange Ψ C δ e e' α α' v v' →
      ∃ (Q : DataPath Y) (l : _), Q.opposite.IsSlow l K c ∧ Q.direction = n ∧
        Q.frame 0 = e ∧ Q.frame 1 = e' ∧ Q.form 0 = v ∧ Q.form 1 = v' := by
  borelize Y
  obtain ⟨K₀, hK₀⟩ := exists_forall_eventually_exists_path h hT hΨ hd he0 hn hn0 C
  obtain ⟨K₁, hK₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi fun k => (h.contMDiff_apply k).continuous).continuousOn
  refine ⟨max K₀ (6 * (K₁ + 1)), fun c hc => ?_⟩
  set c₀ := min (c / 24) (1 / 100)
  have hc₀ : 0 < c₀ := by positivity
  have hcc : 24 * c₀ ≤ c := by linarith [min_le_left (c / 24) (1 / 100)]
  have hc1 : c₀ ≤ 1 / 100 := min_le_right _ _
  filter_upwards [hK₀ c₀ hc₀] with δ hδ e' he' α' v' h' hf
  obtain ⟨E, hE, A, V, ⟨hE0, hA0, hV0⟩, ⟨hE1, hA1, hV1⟩, hM, hV, hEs⟩ := hδ e' he' α' v' h' hf
  -- the path is run through between the times `0` and `1` only
  let σ (s : ℝ) : ℝ := Real.sin (Real.pi / 2 * s) ^ 2
  have hσ : ContDiff ℝ ∞ σ := by fun_prop
  have hσ1 (s : ℝ) : σ s ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have hMd (y : Y) (i j : Fin 3) : Differentiable ℝ fun s => frameMatrix he (E s) y i j :=
    ((hM i j).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
  have hA (s : ℝ) (y : Y) (i : Fin 3) : (A s y fun _ => e i y) = (α y fun _ => e i y) +
      Real.smoothTransition s * ((α' y fun _ => e i y) - α y fun _ => e i y) := by
    rw [(hEs s).2.2.1]
    rfl
  have hα' (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => α' y fun _ => e k y :=
    (h'.isSmoothForm.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn k))).congr
      fun y => congrArg (α' y) (Matrix.vec_single_eq_const _).symm
  have hAd (y : Y) (i : Fin 3) : Differentiable ℝ fun s => A s y fun _ => e i y :=
    differentiable_apply (fun s => (hEs s).2.2.1) y (e i y)
  have hp (s : ℝ) := path_le (hc1.trans (by norm_num)) hE0 hM hA0 (fun s => (hEs s).2.2.1)
    (fun s => (hEs s).2.2.2)
    (fun y i => (norm_le_pi_norm (fun k => α y fun _ => e k y) i).trans (hK₁ y (mem_univ y)))
    (hσ1 s)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσe : σ 1 = 1 := by simp [σ]
  have hM2 : frameMatrix (hE (σ 0)) = frameMatrix he := by
    have h1 {e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        (h₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ) (h2 : e₁ = e) :
        frameMatrix h₁ = frameMatrix he := by
      subst h2
      rfl
    exact h1 _ (by rw [hσ0, hE0])
  have hσ2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (σ p.1, p.2) :=
    (hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hM3 (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix he (E (σ p.1)) p.2 i j := (hM i j).comp hσ2
  have hAs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun (p : ℝ × Y) k => A (σ p.1) p.2 fun _ => E (σ p.1) k p.2 := by
    refine contMDiff_pi_space.2 fun k => ?_
    simp only [apply_eq_sum_frameMatrix_mul he (E _), hA]
    exact .sum fun j _ => (hM3 k j).mul (((h.contMDiff_apply j).comp contMDiff_snd).add
      ((Real.smoothTransition.contDiff.contMDiff.comp (hσ.contMDiff.comp contMDiff_fst)).mul
        (((hα' j).comp contMDiff_snd).sub ((h.contMDiff_apply j).comp contMDiff_snd))))
  have hs (t : ℝ) (y : Y) (i j : Fin 3) :
      |deriv (fun s => frameMatrix (hE (σ t)) (E (σ s)) y i j) t +
        deriv (fun s => frameMatrix (hE (σ t)) (E (σ s)) y j i) t| ≤ 2 * c := by
    obtain ⟨w, hw, hσw⟩ := exists_hasDerivAt_sin_sq t
    have h1 (s : ℝ) : frameMatrix (hE (σ t)) (E (σ s)) y * frameMatrix he (E (σ t)) y =
        frameMatrix he (E (σ s)) y := by
      ext k l
      exact (coeff_eq_sum_coeff_mul_frameMatrix (hE (σ t)) he y (E (σ s) k y) l).symm
    have h2 := isUnit_det_frameMatrix he (hE (σ t)) y
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      .of fun k l => deriv (fun s => frameMatrix he (E s) y k l) (σ t) * w
    have h3 (k l : Fin 3) : deriv (fun s => frameMatrix (hE (σ t)) (E (σ s)) y k l) t =
        (W * (frameMatrix he (E (σ t)) y)⁻¹) k l := by
      have h4 (s : ℝ) : frameMatrix (hE (σ t)) (E (σ s)) y =
          frameMatrix he (E (σ s)) y * (frameMatrix he (E (σ t)) y)⁻¹ := by
        rw [← h1 s, Matrix.mul_nonsing_inv_cancel_right _ _ h2]
      simp only [h4, Matrix.mul_apply]
      exact (HasDerivAt.fun_sum fun m _ =>
        ((hMd y k m (σ t)).hasDerivAt.comp t hσw).mul_const _).deriv
    have h5 (k l : Fin 3) : |(W * (frameMatrix he (E (σ t)) y)⁻¹) k l| ≤ 5 * c₀ :=
      abs_le_of_mul_eq (Matrix.nonsing_inv_mul_cancel_right _ _ h2) hc1 (fun k => (hp t y k).1)
        (fun k l => ((abs_mul _ _).trans (mul_comm _ _)).trans_le
          (mul_le_mul hw (((hEs _).2.2.2 y k).1 l) (abs_nonneg _) zero_le_four)) k l
    rw [h3, h3]
    linarith [abs_add_le ((W * (frameMatrix he (E (σ t)) y)⁻¹) i j)
      ((W * (frameMatrix he (E (σ t)) y)⁻¹) j i), h5 i j, h5 j i]
  have hA' (t : ℝ) (y : Y) (k : Fin 3) :
      |deriv (fun s => A (σ s) y fun _ => E (σ t) k y) t| ≤ c := by
    obtain ⟨w, hw, hσw⟩ := exists_hasDerivAt_sin_sq t
    simp only [apply_eq_sum_frameMatrix_mul he (E (σ t))]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hAd y j (σ t)).hasDerivAt.comp t hσw).const_mul (frameMatrix he (E (σ t)) y k j)
    refine (congrArg abs h1.deriv).trans_le (((hp t y k).2.1 _ (4 * c₀) fun j => ?_).trans
      (by linarith))
    rw [abs_mul, mul_comm]
    exact mul_le_mul hw ((hEs _).2.2.2 y j).2 (abs_nonneg _) zero_le_four
  obtain ⟨Q, l, hQ, hQn, hQE, hQV⟩ := exists_isSlow_of_isReebFrame (E := fun s => E (σ s))
    (hE := fun s => hE (σ s)) (A := fun s => A (σ s)) (V := fun s => V (σ s))
    (K := max K₀ (6 * (K₁ + 1))) (fun s => (hEs (σ s)).1) (fun i j => by
      rw [hM2]
      exact hM3 i j) hAs (hV.comp hσ2) hn hn0
    (fun s => (hEs (σ s)).2.1.mono (le_max_left _ _))
    (fun s y k => (hp s y k).2.2.trans (le_max_right _ _)) hs hA'
  exact ⟨Q, l, hQ, hQn, by simp [hQE, hσ0, hE0], by simp [hQE, hσe, hE1],
    by simp [hQV, hσ0, hV0], by simp [hQV, hσe, hV1]⟩

omit [CompactSpace Y] [T2Space Y] in
/-- The density of the energy is continuous. -/
private theorem continuous_zeroDensity [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {l : Y → Fin 3 → ℝ} {K : ℝ}
    (hb : LargeField.HasFrameBounds he u v K) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) :
    Continuous (LargeField.zeroDensity he u v l) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => .mul ?_ ?_
  · exact (continuous_apply k).comp (FrameHodge.contMDiff_frameCurl_pi he
      (contMDiff_pi_space.2 fun k => (LargeField.contMDiff_partWeight hb.smooth
        hb.contMDiff_direction hb.dotProduct_self hb.dotProduct_direction i).mul
          (contMDiff_pi_space.1 hl k))).continuous
  · exact (continuous_apply k).comp (LargeField.contMDiff_diracForm hb.contMDiff_direction
      ⟨contMDiff_const,
        LargeField.contMDiff_unitPart hb.smooth hb.contMDiff_direction _⟩).continuous

/-- **The energy of the connection zero** after thin changes. -/
theorem IsZeroEnergy.eventually_abs_sub_le {P : DataPath Y} {c : ℝ} (hP : IsReebPath P o α v)
    (hc : IsZeroEnergy P α v c) {ι : Type} [Finite ι]
    {Ψ : ι → ℝ × ℂ → Y} {T ρ : ι → ℝ} {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (he0 : ∀ i t, P.frame 0 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      P.frame 0 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      P.frame 0 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (P' : DataPath Y)
      (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
      (v' : Y → Fin 3 → ℝ) (c' : ℝ), IsReebPath P' o α' v' → IsZeroEnergy P' α' v' c' →
      P'.direction = P.direction → IsFrameChange Ψ C δ (P.frame 0) (P'.frame 0) α α' v v' →
      |c' - c| ≤ ε := by
  borelize Y
  set e := P.frame 0
  have he := P.isLocalFrameOn 0
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨K₀, hK₀⟩ := exists_forall_eventually_exists_path hP.isReebFrame hT hΨ hd he0
    P.contMDiff_direction P.direction_ne_zero C
  have hα := contMDiff_pi_space.2 hP.isReebFrame.contMDiff_apply
  obtain ⟨K₁, hK₁⟩ := isCompact_univ.exists_bound_of_continuousOn hα.continuous.continuousOn
  obtain ⟨B, hB⟩ := LargeField.exists_abs_zeroDensity_le (Y := Y) (max K₀ (6 * (K₁ + 1)))
  -- matrices near the identity
  obtain ⟨c₁, hc₁, hdet⟩ : ∃ c₁ > 0, ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, |M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ c₁) → |M.det|⁻¹ ≤ 2 := by
    have h1 : ContinuousAt (fun M : Fin 3 → Fin 3 → ℝ => |Matrix.det M|⁻¹)
        (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      ((Continuous.matrix_det continuous_id).abs.continuousAt).inv₀ (by simp)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const (u := 2) (by simp))
    refine ⟨r / 2, half_pos hr, fun M hM => (h2 ?_).le⟩
    exact ((dist_pi_le_iff (half_pos hr).le).2 fun i => (dist_pi_le_iff (half_pos hr).le).2
      fun j => hM i j).trans_lt (half_lt_self hr)
  -- a neighbourhood of the orbits of small volume
  obtain ⟨U, hUo, hU, hUμ⟩ : ∃ U, IsOpen U ∧ (∀ i t, Ψ i (t, 0) ∈ U) ∧
      frameVolume e U < ENNReal.ofReal (ε / (3 * |B| + 1)) := by
    obtain ⟨U, hU, hUo, hUμ⟩ := (⋃ i, (fun t => Ψ i (t, 0)) '' Icc 0 (T i)).exists_isOpen_lt_of_lt
      (μ := frameVolume e) (ENNReal.ofReal (ε / (3 * |B| + 1))) (by
        rw [measure_iUnion_null fun i => frameVolume_image_Icc_eq_zero (by simp) e
          (fun t => ?_) _ _]
        · exact ENNReal.ofReal_pos.2 (by positivity)
        · exact (((hΨ i).contMDiffAt ((hΨ i).norm_axis_lt t)).mdifferentiableAt (by simp)).comp t
            (mdifferentiableAt_id.prodMk_space mdifferentiableAt_const))
    refine ⟨U, hUo, fun i t => ?_, hUμ⟩
    obtain ⟨s, hs, h⟩ := (hΨ i).exists_mem_Ioc (hT i) (p := (t, 0)) (by
      simpa using (hΨ i).radius_pos)
    exact h ▸ hU (mem_iUnion.2 ⟨i, s, Ioc_subset_Icc_self hs, rfl⟩)
  have hr (i : ι) : ∀ᶠ δ in 𝓝[>] 0, δ < ρ i ∧ Ψ i '' {p | ‖p.2‖ ≤ δ} ⊆ U := by
    obtain ⟨r, h1, h2⟩ := (((hΨ i).eventually_image_subset (hT i) hUo (hU i)).and
      self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (lt_min h2 (hΨ i).radius_pos)] with δ hδ
    exact ⟨hδ.2.trans_le (min_le_right _ _), (image_mono fun p hp =>
      lt_of_le_of_lt hp (hδ.2.trans_le (min_le_left _ _))).trans h1⟩
  filter_upwards [hK₀ (min c₁ 1) (lt_min hc₁ one_pos), eventually_all.2 hr] with δ h1 h2 P' α' v' c'
    hP' hc' hdir hch
  obtain ⟨E, hE, A, V, ⟨hE0, hA0, hV0⟩, ⟨hE1, hA1, hV1⟩, hM, -, hEs⟩ :=
    h1 _ _ α' v' hP'.isReebFrame hch
  have hb : LargeField.HasFrameBounds (P.isLocalFrameOn 0)
      (fun y => ∑ k, P.direction y k • P.frame 0 k y) v K₀ := by
    simpa only [hE0, hV0] using (hEs 0).2.1
  have hb' : LargeField.HasFrameBounds (P'.isLocalFrameOn 0)
      (fun y => ∑ k, P'.direction y k • P'.frame 0 k y) v' K₀ := by
    simpa only [hE1, hV1, hdir] using (hEs 1).2.1
  have hp (y : Y) (i : Fin 3) := path_le (min_le_right _ _) hE0 hM hA0 (fun s => (hEs s).2.2.1)
    (fun s => (hEs s).2.2.2) (K := K₁) (fun y i => (norm_le_pi_norm (fun k => α y fun _ => e k y)
      i).trans (hK₁ y (mem_univ y))) (right_mem_Icc.2 zero_le_one) y i
  rw [hE1, hA1] at hp
  have hα' := contMDiff_pi_space.2 hP'.isReebFrame.contMDiff_apply
  set D := LargeField.zeroDensity (P.isLocalFrameOn 0)
    (fun y => ∑ k, P.direction y k • P.frame 0 k y) v fun y k => α y fun _ => P.frame 0 k y
  set D' := LargeField.zeroDensity (P'.isLocalFrameOn 0)
    (fun y => ∑ k, P'.direction y k • P'.frame 0 k y) v' fun y k => α' y fun _ => P'.frame 0 k y
  have hD (y : Y) : |D y| ≤ B := by
    refine hB _ _ _ _ _ (hb.mono (le_max_left _ _)) hα y (fun k => ?_)
      fun k => hP.isReebFrame.frameCurl_eq k y
    have h3 := (norm_le_pi_norm (fun k => α y fun _ => e k y) k).trans (hK₁ y (mem_univ y))
    exact h3.trans (le_max_of_le_right (by linarith [(norm_nonneg _).trans h3]))
  have hD' (y : Y) : |D' y| ≤ B := hB _ _ _ _ _ (hb'.mono (le_max_left _ _)) hα' y (fun k =>
    (hp y k).2.2.trans (le_max_right _ _)) fun k => hP'.isReebFrame.frameCurl_eq k y
  -- nothing changes off the tubes
  set S := ⋃ i, Ψ i '' {p | ‖p.2‖ ≤ δ}
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i => (hΨ i).isClosed_image (hT i) (h2 i).1
  have hoff (y : Y) (hy : y ∉ S) : frameRatio he (P'.frame 0) y • D' y - D y = 0 := by
    have h3 : ∀ᶠ z in 𝓝 y, α' z = α z ∧ v' z = v z ∧ ∀ k, P'.frame 0 k z = e k z := by
      filter_upwards [hS.isOpen_compl.mem_nhds hy] with z hz
      exact hch.eq_of_notMem z fun i ⟨p, hp, hpz⟩ => hz (mem_iUnion.2
        ⟨i, p, (show ‖p.2‖ < δ from hp).le, hpz⟩)
    have h4 : frameMatrix he (P'.frame 0) y = 1 := by
      rw [← frameMatrix_self he]
      ext i j
      exact congrArg (he.coeff j y) (h3.self_of_nhds.2.2 i)
    have h5 : D' y = D y := LargeField.zeroDensity_congr (h3.mono fun z hz => hz.2.2)
      (.of_forall fun z => by
        simp only [direction, IsLocalFrameOn.coeff_sum_smul _ (mem_univ z), hdir])
      (h3.mono fun z hz => hz.2.1) (h3.mono fun z hz => funext fun k => by
        change (α' z fun _ => P'.frame 0 k z) = α z fun _ => e k z
        rw [hz.1, hz.2.2])
    rw [frameRatio, h4, h5]
    simp
  obtain ⟨W, hW, rfl⟩ := hc
  obtain ⟨W', hW', rfl⟩ := hc'
  rw [hb.energy_zero hα hW, hb'.energy_zero hα' hW', ← mul_sub,
    integral_frameVolume_eq_integral_frameRatio_smul he (P'.isLocalFrameOn 0), ← integral_sub,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  · have h3 := norm_setIntegral_le_of_norm_le_const (μ := frameVolume e) (s := S) (C := 3 * |B|)
      (f := fun y => frameRatio he (P'.frame 0) y • D' y - D y) (measure_lt_top _ _) fun y _ => by
        have h4 : |frameRatio he (P'.frame 0) y * D' y| ≤ 2 * |B| := by
          rw [abs_mul, abs_of_pos (frameRatio_pos he (P'.isLocalFrameOn 0) y)]
          exact mul_le_mul (hdet _ fun i j => ((hp y i).1 j).trans (min_le_left _ _))
            ((hD' y).trans (le_abs_self B)) (abs_nonneg _) zero_le_two
        exact (abs_sub _ _).trans
          ((add_le_add h4 ((hD y).trans (le_abs_self B))).trans_eq (by ring))
    have h4 : (frameVolume e).real S ≤ ε / (3 * |B| + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (iUnion_subset fun i => (h2 i).2)).trans hUμ.le)
    have h5 : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) h5).trans (h3.trans ?_)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg B]
  · exact ((contMDiff_frameRatio he (P'.isLocalFrameOn 0)).continuous.smul
      (continuous_zeroDensity hb' hα')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact (continuous_zeroDensity hb hα).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end SeibergWitten.VortexSurface
