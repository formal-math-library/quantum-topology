/-
The one-form of a small handle in the place of a linear zero.
-/
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame

/-!
# Small handles

A linear zero of an exact field is replaced by a small copy of a handle. The one-form changes only
in a small ball, and the change is as small as the square of its radius.

## Main results

* `SeibergWitten.HeegaardPlug.IsSmoothChart.exists_isSmoothForm`: forms with compact support in a
  chart.
* `SeibergWitten.HeegaardPlug.Handle.exists_form`: the one-form of a small handle.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A form with compact support in a chart** is one on the manifold. -/
theorem IsSmoothChart.exists_isSmoothForm {E H E' H' A B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I ∞ A]
    [IsManifold I' ∞ B] [T2Space B] {f : OpenPartialHomeomorph A B} {k : ℕ}
    {η : (x : A) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hf : IsSmoothChart I I' f)
    (hη : IsSmoothForm I η) {S : Set A} (hS : IsCompact S) (hSf : S ⊆ f.source)
    (h0 : ∀ x ∉ S, η x = 0) : ∃ θ : (y : B) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm I' θ ∧ (∀ y ∉ f '' S, θ y = 0) ∧
        ∀ y ∈ f.target, θ y = pullback I' I f.symm η y := by
  classical
  have h1 (y) (hy : y ∉ f '' S) :
      (if y ∈ f.target then pullback I' I f.symm η y else 0) = 0 := by
    split_ifs with h
    · ext v
      rw [pullback_apply, h0 _ fun h2 => hy ⟨_, h2, f.right_inv h⟩]
      rfl
    · rfl
  refine ⟨fun y => if y ∈ f.target then pullback I' I f.symm η y else 0,
    isSmoothForm_of_eventually_eq fun y => ?_, h1, fun y hy => if_pos hy⟩
  by_cases hy : y ∈ f.target
  · refine ⟨pullback I' I f.symm η, contDiffWithinAt_formInChart_pullback
      (hf.symm.eventually_contMDiffAt hy) (hη.contDiffWithinAt _), ?_⟩
    filter_upwards [f.open_target.mem_nhds hy] with z hz using if_pos hz
  · have h2 := (hS.image_of_continuousOn (f.continuousOn.mono hSf)).isClosed.isOpen_compl
    refine ⟨0, isSmoothForm_zero.contDiffWithinAt y, ?_⟩
    filter_upwards [h2.mem_nhds fun h => hy ((f.image_source_eq_target ▸ image_mono hSf) h)]
      with z hz using h1 z hz

/-- The exterior derivative of a scaled one-form. -/
theorem extDeriv_scaled {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : ContDiff ℝ ∞ β) {c s : ℝ} (hs : s ≠ 0) (q a b : EuclideanSpace ℝ (Fin 3)) :
    extDeriv (𝓡 3) (fun p => c • β (s⁻¹ • p)) (s • q) ![a, b] =
      c * s⁻¹ * extDeriv (𝓡 3) β q ![a, b] := by
  have h1 (v a) : fderiv ℝ (fun p => (c • β (s⁻¹ • p)) ![v]) (s • q) a =
      c * s⁻¹ * fderiv ℝ (fun p => β p ![v]) q a := by
    have h2 : HasFDerivAt (fun p => β p ![v]) (fderiv ℝ (fun p => β p ![v]) q) (s⁻¹ • s • q) := by
      rw [inv_smul_smul₀ hs]
      exact ((ContinuousAlternatingMap.apply ℝ _ ℝ ![v]).differentiableAt.comp q
        (hβ.differentiable (by simp) q)).hasFDerivAt
    have h3 := (h2.comp (s • q) ((hasFDerivAt_id (s • q)).const_smul s⁻¹)).const_smul c
    refine (congrArg (· a) h3.fderiv).trans ?_
    simp [mul_assoc]
  have h2 : Differentiable ℝ fun p => c • β (s⁻¹ • p) :=
    ((hβ.comp (contDiff_const_smul s⁻¹)).const_smul c).differentiable (by simp)
  rw [extDeriv_oneForm_apply (h2 _), extDeriv_oneForm_apply (hβ.differentiable (by simp) _), h1, h1,
    mul_sub]

/-- The one-form of a linear zero. -/
theorem exists_linearForm :
    ∃ l : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ ∞ l ∧
      (∀ p v, l p ![v] = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2) ∧
      ∀ p a b : EuclideanSpace ℝ (Fin 3),
        extDeriv (𝓡 3) l p ![a, b] = ![p 0 / 2, p 1 / 2, -p 2] ⬝ᵥ (a.ofLp ⨯₃ b.ofLp) := by
  let π (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  let l (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      ((-π 2 p / 2) • (π 0 p • π 1 - π 1 p • π 0))
  have h1 : ContDiff ℝ ∞ l := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (0 : Fin 1)).contDiff.comp
      (((π 2).contDiff.neg.div_const 2).smul (((π 0).contDiff.smul contDiff_const).sub
        ((π 1).contDiff.smul contDiff_const)))
  have h2 (p v : EuclideanSpace ℝ (Fin 3)) : l p ![v] = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2 := by
    simp [l, π]
    ring
  refine ⟨l, h1, h2, fun p a b => ?_⟩
  have h3 (v a : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (fun p => l p ![v]) p a =
      -(a 2 * (p 0 * v 1 - p 1 * v 0) + p 2 * (a 0 * v 1 - a 1 * v 0)) / 2 := by
    have h4 := (((π 2).hasFDerivAt (x := p)).mul ((((π 0).hasFDerivAt (x := p)).mul_const (v 1)).sub
      (((π 1).hasFDerivAt (x := p)).mul_const (v 0)))).mul_const (-1 / 2)
    refine (congrArg (· a) (h4.congr_of_eventuallyEq (.of_forall fun p => (h2 p v).trans
      (by simp [π]; ring))).fderiv).trans ?_
    simp [π]
    ring
  rw [extDeriv_oneForm_apply (h1.differentiable (by simp) p), h3, h3, cross_apply]
  simp [Fin.sum_univ_three, dotProduct]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A frame is bounded in a chart. -/
theorem IsSmoothChart.exists_norm_le {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S) (hSφ : S ⊆ φ.source) :
    ∃ D, 0 ≤ D ∧ ∀ p ∈ S, ∀ k,
      ‖(show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) φ.symm (φ p) (e k (φ p)))‖ ≤ D := by
  have h1 := hφ.symm.isLocalFrameOn_pushedFrame (he.mono (subset_univ φ.target)) subset_rfl
  rw [φ.symm_image_target_eq_source] at h1
  choose D hD using fun k => hS.exists_bound_of_continuousOn
    ((contMDiffOn_vectorSpace_iff_contDiffOn.1 (h1.contMDiffOn k)).continuousOn.mono hSφ)
  refine ⟨∑ k, |D k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun p hp k => ?_⟩
  exact (hD k p hp).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |D k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ k)))

/-- **The one-form of a small handle** in the place of a linear zero. -/
theorem Handle.exists_form {w d : ℝ} (H : Handle w d) [T2Space M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ)
    (h1 : φ.source = ball 0 1) {C : ℝ}
    (hC : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ a b : EuclideanSpace ℝ (Fin 3),
      extDeriv (𝓡 3) α (φ p) ![mfderiv (𝓡 3) (𝓡 3) φ p a, mfderiv (𝓡 3) (𝓡 3) φ p b] =
        C * (![p 0 / 2, p 1 / 2, -p 2] ⬝ᵥ (a.ofLp ⨯₃ b.ofLp))) :
    ∃ K : ℝ, ∀ s : ℝ, 0 < s → s * H.core ≤ 1 / 2 →
      ∃ γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) γ ∧
        (∀ x ∉ φ '' closedBall 0 (s * H.core), γ x = 0) ∧
        (∀ x, ∀ u : Fin 3 → ℝ, u ⬝ᵥ u ≤ 1 → |γ x fun _ => ∑ k, u k • e k x| ≤ K * s ^ 2) ∧
        ∀ p : EuclideanSpace ℝ (Fin 3), s • p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          ∀ a b : EuclideanSpace ℝ (Fin 3), extDeriv (𝓡 3) (α + γ) (φ (s • p))
            ![mfderiv (𝓡 3) (𝓡 3) φ (s • p) a, mfderiv (𝓡 3) (𝓡 3) φ (s • p) b] =
              C * s * extDeriv (𝓡 3) H.form p ![a, b] := by
  obtain ⟨l, hl, hl1, hl2⟩ := exists_linearForm
  let h (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := H.form p
  let β (p : EuclideanSpace ℝ (Fin 3)) := h p - l p
  have hH : ContDiff ℝ ∞ h := (isSmoothForm_self_iff _).1 H.isSmoothForm
  have hβ : ContDiff ℝ ∞ β := hH.sub hl
  have hβ0 (p) (hp : H.core ≤ ‖p‖) : β p = 0 := by
    refine ContinuousAlternatingMap.ext_fin_one fun v => sub_eq_zero.2 (Eq.trans ?_ (hl1 p v).symm)
    exact (congrArg (H.form p) (funext fun i => by fin_cases i; rfl)).trans (H.form_apply p hp v)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    H.core).exists_bound_of_continuousOn hβ.continuous.continuousOn
  have hB' (p) : ‖β p‖ ≤ |B| := by
    by_cases hp : ‖p‖ ≤ H.core
    · exact (hB p (mem_closedBall_zero_iff.2 hp)).trans (le_abs_self B)
    · rw [hβ0 p (le_of_not_ge hp), norm_zero]
      exact abs_nonneg B
  have hS : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ φ.source :=
    h1 ▸ closedBall_subset_ball (by norm_num)
  obtain ⟨D, hD0, hD⟩ := hφ.exists_norm_le he.isFrame (isCompact_closedBall 0 (1 / 2)) hS
  refine ⟨|C| * |B| * (3 * D), fun s hs hsc => ?_⟩
  have hSs := (closedBall_subset_closedBall hsc).trans hS
  let η (p : EuclideanSpace ℝ (Fin 3)) := (C * s ^ 2) • β (s⁻¹ • p)
  have hη : IsSmoothForm (𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) η :=
    (isSmoothForm_self_iff _).2 ((hβ.comp (contDiff_const_smul s⁻¹)).const_smul _)
  have hη0 (p) (hp : p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (s * H.core)) : η p = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hp
    refine (congrArg ((C * s ^ 2) • ·) (hβ0 _ ?_)).trans (smul_zero _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul, le_div_iff₀' hs]
    exact hp.le
  obtain ⟨γ, hγ, hγ0, hγ1⟩ :=
    hφ.exists_isSmoothForm hη (isCompact_closedBall 0 (s * H.core)) hSs hη0
  refine ⟨γ, hγ, hγ0, fun x u hu => ?_, fun p hp a b => ?_⟩
  · by_cases hx : x ∈ φ '' closedBall 0 (s * H.core)
    · obtain ⟨p, hp, rfl⟩ := hx
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) φ.symm (φ p)
      let f (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := e k (φ p)
      let v : EuclideanSpace ℝ (Fin 3) := ∑ k, u k • f k
      have h2 : γ (φ p) (fun _ => v) = η p fun _ => A v :=
        (congrArg (fun B => B fun _ => v) (hγ1 _ (φ.map_source (hSs hp)))).trans
          ((pullback_apply φ.symm η (φ p) _).trans
            (congrArg (fun q => η q fun _ => A v) (φ.left_inv (hSs hp))))
      have h3 (k : Fin 3) : |u k| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one, sq]
        exact (Finset.single_le_sum (f := fun k => u k * u k) (fun k _ => mul_self_nonneg _)
          (Finset.mem_univ k)).trans hu
      have h4 : ‖A v‖ ≤ 3 * D := by
        rw [map_sum]
        refine (norm_sum_le_of_le _ (n := fun _ => D) fun k _ => ?_).trans_eq (by simp)
        rw [map_smul, norm_smul]
        exact (mul_le_mul (h3 k) (hD p (closedBall_subset_closedBall hsc hp) k) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul D)
      refine (congrArg abs h2).trans_le (((η p).le_opNorm _).trans ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, norm_smul, norm_mul,
        norm_pow, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
      calc |C| * s ^ 2 * ‖β (s⁻¹ • p)‖ * ‖A v‖ ≤ |C| * s ^ 2 * |B| * (3 * D) := by
            gcongr
            exact hB' _
        _ = _ := by ring
    · rw [hγ0 x hx]
      exact abs_zero.trans_le (by positivity)
  · have hps : s • p ∈ φ.source := h1 ▸ hp
    have h2 : extDeriv (𝓡 3) γ (φ (s • p)) ![mfderiv (𝓡 3) (𝓡 3) φ (s • p) a,
        mfderiv (𝓡 3) (𝓡 3) φ (s • p) b] = extDeriv (𝓡 3) η (s • p) ![a, b] := by
      refine Eq.trans ?_ (congrArg (fun A => A ![a, b]) (hφ.pullback_extDeriv hη hγ1 hps))
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (pullback_apply φ _ (s • p) _).symm
      fin_cases i <;> rfl
    have h3 : extDeriv (𝓡 3) β p ![a, b] =
        extDeriv (𝓡 3) H.form p ![a, b] - extDeriv (𝓡 3) l p ![a, b] := by
      have h4 := extDeriv_add (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (η₁ := β) (η₂ := l)
        ((isSmoothForm_self_iff _).2 hβ) ((isSmoothForm_self_iff _).2 hl)
      have h5 : β + l = h := sub_add_cancel h l
      exact eq_sub_of_add_eq ((congrArg (fun η => extDeriv (𝓡 3) η p ![a, b]) h5).symm.trans
        (congrArg (fun η => η p ![a, b]) h4)).symm
    rw [extDeriv_add hα hγ]
    refine (congrArg₂ (· + ·) (hC _ hp a b) (h2.trans (extDeriv_scaled hβ hs.ne' p a b))).trans ?_
    have h4 : ![(s • p) 0 / 2, (s • p) 1 / 2, -(s • p) 2] = s • ![p 0 / 2, p 1 / 2, -p 2] := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [h3, hl2, h4, smul_dotProduct, smul_eq_mul]
    field_simp
    ring

end SeibergWitten.HeegaardPlug
