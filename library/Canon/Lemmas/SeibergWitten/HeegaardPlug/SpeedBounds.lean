/-
The fields of a sliding line and of its speeds: bounds and ends.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.Manifold.AngularVelocity
import Canon.Lemmas.Manifold.DifferentialForm.MovedPullback
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingLine
import Canon.Lemmas.SeibergWitten.LargeField.CoefficientBound
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Fields for the speeds of a sliding line

The line `n (0, t)` slides in a family of exact fields `K s`. The exact fields `G s r` belong to the
line at the place `s` that moves with the speed `r`.

## Main results

* `SeibergWitten.HeegaardPlug.IsSlidingLine.contMDiff_velocity`: the velocity is smooth.
* `SeibergWitten.HeegaardPlug.IsSlidingLine.exists_norm_le`: the bounds for `G s r`, from the values
  on the line.
* `SeibergWitten.HeegaardPlug.IsSpeedFamily.isMovingField`: a clock gives a moving field.
-/

open Filter Manifold Metric Set FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The second differences of a smooth function. -/
private theorem exists_norm_sub_sub_le {P Q V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set Q}
    (hU : IsOpen U) {F : P × Q → V} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {A : Set P} {B : Set Q}
    (hA : IsCompact A) (hA' : Convex ℝ A) (hB : IsCompact B) (hB' : Convex ℝ B) (hBU : B ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ p' ∈ A, ∀ q ∈ B, ∀ q' ∈ B,
      ‖F (p, q) - F (p', q) - (F (p, q') - F (p', q'))‖ ≤ C * ‖p - p'‖ * ‖q - q'‖ := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ F) (univ ×ˢ U) :=
    hF.fderiv_of_isOpen (isOpen_univ.prod hU) (by simp)
  obtain ⟨C, hC⟩ := (h1.mono (prod_mono (subset_univ A) hBU)).exists_lipschitzOnWith (by simp)
    (hA'.prod hB') (hA.prod hB)
  refine ⟨C, C.2, fun p hp p' hp' q hq q' hq' => ?_⟩
  have h2 (p : P) {q : Q} (hq : q ∈ B) : HasFDerivAt (fun q => F (p, q))
      ((fderiv ℝ F (p, q)).comp (.inr ℝ P Q)) q :=
    ((hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ p, hBU hq⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right p q)
  refine hB'.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun q => F (p, q) - F (p', q))
    (fun q hq => ((h2 p hq).sub (h2 p' hq)).hasFDerivWithinAt) (fun q hq => ?_) hq' hq
  rw [← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_inr_le_one ℝ P Q)).trans ?_)
  refine (hC.norm_sub_le ⟨hp, hq⟩ ⟨hp', hq⟩).trans_eq ?_
  simp [Prod.norm_def]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A smooth family of functions on a closed manifold is Lipschitz in the parameter. -/
private theorem exists_norm_sub_le [CompactSpace M] {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Set W} (hA : IsCompact A)
    (hA' : Convex ℝ A) {f : W → M → V} (hf : IsSmoothFunctionFamily f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ q ∈ A, ∀ y, ‖f q y - f p y‖ ≤ C * ‖q - p‖ := by
  have h1 := ParametricManifoldIntegral.contMDiffOn_fderiv (f := fun p : W × M => f p.1 p.2)
    isOpen_univ hf.contMDiffOn
  rw [univ_prod_univ, contMDiffOn_univ] at h1
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_isCompact hA
    (f := fun _ : Unit => fun w y => fderiv ℝ (fun z => f z y) w) fun _ => h1
  refine ⟨C, hC0, fun p hp q hq y => hA'.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w _ => ?_) (fun w hw => hC () w hw y) hp hq⟩
  exact ((hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) w

variable {o : Manifold.Orientation (𝓡 3) M} {K : ℝ → ExactField o} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {Z : ℝ → M → Fin 3 → ℝ} {n : ℂ × ℝ → M} {a b η : ℝ} {G : ℝ → ℝ → ExactField o}

/-- The velocity of a sliding line is smooth. -/
theorem IsSlidingLine.contMDiff_velocity (h : IsSlidingLine K Θ Z n a b η) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => Z p.1 (Θ p.1 p.2) := by
  refine contMDiff_pi_space.2 fun k => ?_
  have h1 := contMDiff_form_velocity (Ψ := fun s => Θ s) h.isIsotopy.1
    (isSmoothForm_ofFrame (K 0).isFrame fun j =>
      contMDiff_const (c := if j = k then (1 : ℝ) else 0))
  refine h1.congr fun p => ?_
  rw [h.velocity_eq]
  have h2 (j : Fin 3) : (K 0).isFrame.coeff j (Θ p.1 p.2)
      ((K 0).vector (Z p.1 (Θ p.1 p.2)) (Θ p.1 p.2)) = Z p.1 (Θ p.1 p.2) j := by
    have h3 := (K 0).isFrame.coeff_apply_of_mem (mem_univ (Θ p.1 p.2))
      (fun x => (K 0).vector (Z p.1 (Θ p.1 p.2)) x) j
    have h4 (k : Fin 3) := (K 0).isFrame.toBasisAt_coe (mem_univ (Θ p.1 p.2)) k
    rw [h3]
    simp only [ExactField.vector, ← h4]
    exact congrFun (Module.Basis.repr_sum_self _ _) j
  rw [← h2 k]
  refine Eq.trans ?_ (congrArg _ (Matrix.vec_single_eq_const _))
  rw [ofFrame_apply]
  simp

/-- The bounds in `IsSpeedFamily` follow from the rest. -/
theorem IsSlidingLine.exists_norm_le [CompactSpace M] (h : IsSlidingLine K Θ Z n a b η)
    (hη : 0 < η) (hf : ∀ s r, (G s r).frame = (K 0).frame) (h0 : ∀ s, G s 0 = K s)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : (ℝ × ℝ) × M => formField (K 0).frame (G q.1.1 q.1.2).form q.2)
    (hG' : ∀ s r, ∀ t ∈ Ioo (a - η) (b + η), let y := Θ s (n (0, t))
      let x := r • (Z s y ⨯₃ (K s).field y)
      √(1 + x ⬝ᵥ x) • (G s r).field y = (K s).field y + x) :
    ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ y,
      (∀ k, ‖frameDeriv (K 0).frame k (fun y => (G s r).field y - (K s).field y) y‖ ≤ C * |r|) ∧
      let x := r • (Z s (Θ s y) ⨯₃ (K s).field (Θ s y))
      let d := ‖√(1 + x ⬝ᵥ x) • (G s r).field (Θ s y) - ((K s).field (Θ s y) + x)‖
      d ≤ C * |r| ∧ ∀ p ∈ closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2), n p = y →
        d ≤ C * |r| * ‖p.1‖ := by
  have hE : IsFrameFamily fun _ : ℝ × ℝ => (K 0).frame := isFrameFamily_const (K 0).isFrame
  have h1 : IsSmoothFunctionFamily fun q : ℝ × ℝ => (G q.1 q.2).field :=
    (hE.frameCurl (he := fun _ => (K 0).isFrame)
      (c := fun q => formField (K 0).frame (G q.1 q.2).form) hG).congr fun q => funext fun k =>
        (frameCurl_eq_of_extDeriv_apply (he := (K 0).isFrame) (G q.1.1 q.1.2).isSmoothForm
          (hf q.1.1 q.1.2 ▸ (G q.1.1 q.1.2).extDeriv_apply) k q.2).symm
  let x (q : ℝ × ℝ) (y : M) : Fin 3 → ℝ := q.2 • (Z q.1 (Θ q.1 y) ⨯₃ (K q.1).field (Θ q.1 y))
  let D (q : ℝ × ℝ) (y : M) : Fin 3 → ℝ :=
    √(1 + x q y ⬝ᵥ x q y) • (G q.1 q.2).field (Θ q.1 y) - ((K q.1).field (Θ q.1 y) + x q y)
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × M => (p.1.1, p.2) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hD : IsSmoothFunctionFamily D := by
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : (ℝ × ℝ) × M => Θ p.1.1 p.2 :=
      h.isIsotopy.1.comp hs
    have h3 : IsSmoothFunctionFamily fun (q : ℝ × ℝ) y => (K q.1).field (Θ q.1 y) := by
      simp only [← h0]
      exact h1.comp (((contDiff_fst.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk h2)
    have h4 : IsSmoothFunctionFamily x :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).smul
        (contMDiff_cross (h.contMDiff_velocity.comp hs) h3)
    have h5 : IsSmoothFunctionFamily fun q y => √(1 + x q y ⬝ᵥ x q y) := fun p =>
      (Real.contDiffAt_sqrt (ne_of_gt (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ => mul_self_nonneg _)))).contMDiffAt.comp p
          (contMDiff_const.add (contMDiff_dotProduct h4 h4) p)
    exact (ContMDiff.smul h5 (h1.comp (contMDiff_fst.prodMk h2))).sub (h3.add h4)
  have hD0 (s : ℝ) (y : M) : D (s, 0) y = 0 := by simp [D, x, h0]
  have hA : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hA' : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨C₁, hC₁, h6⟩ := exists_norm_sub_le hA hA' (f := fun (q : ℝ × ℝ) y k =>
    frameDeriv (K 0).frame k (G q.1 q.2).field y) (contMDiff_pi_space.2 fun k => hE.frameDeriv h1 k)
  obtain ⟨C₂, hC₂, h7⟩ := exists_norm_sub_le hA hA' hD
  have h8 : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℂ × ℝ => D p.1 (n p.2)) (univ ×ˢ lineBox a b η) := by
    rintro p ⟨-, hp⟩
    have h9 := (h.isLocalDiffeomorphAt p.2 hp).contMDiffAt
    exact ((hD (p.1, n p.2)).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk
      (h9.comp p contDiff_snd.contMDiff.contMDiffAt))).contDiffAt.contDiffWithinAt
  obtain ⟨C₃, hC₃, h9⟩ := exists_norm_sub_sub_le (isOpen_ball.prod isOpen_Ioo) h8 hA hA'
    (B := closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2))
    ((isCompact_closedBall _ _).prod isCompact_Icc) ((convex_closedBall _ _).prod (convex_Icc _ _))
    (prod_mono (closedBall_subset_ball (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith)))
  refine ⟨C₁ + C₂ + C₃, fun s hs r hr y => ?_⟩
  have hs0 : (s, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, hr⟩
  have hs1 : (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, by simp⟩
  have hsr : ‖(s, r) - (s, (0 : ℝ))‖ = |r| := by simp [Prod.norm_def]
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have h10 := (norm_le_pi_norm _ k).trans (h6 _ hs1 _ hs0 y)
    rw [hsr] at h10
    have h11 (r : ℝ) := ((G s r).contMDiff.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
    have h12 : frameDeriv (K 0).frame k (fun y => (G s r).field y - (K s).field y) y =
        frameDeriv (K 0).frame k (G s r).field y - frameDeriv (K 0).frame k (G s 0).field y := by
      rw [← h0 s]
      exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] (Fin 3 → ℝ) => L ((K 0).frame k y))
        ((h11 r).sub (h11 0)).mfderiv
    rw [h12]
    exact h10.trans (by gcongr; linarith)
  · have h10 := h7 _ hs1 _ hs0 y
    rw [hsr, hD0, sub_zero] at h10
    exact h10.trans (by gcongr; linarith)
  · rintro p hp rfl
    have hp0 : ((0 : ℂ), p.2) ∈ closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2) :=
      ⟨mem_closedBall_self (by linarith), hp.2⟩
    have h10 := h9 _ hs0 _ hs1 _ hp _ hp0
    have h11 : D (s, r) (n (0, p.2)) = 0 := sub_eq_zero.2 (hG' s r p.2
      (Icc_subset_Ioo (by linarith) (by linarith) hp.2))
    have h12 : ‖p - ((0 : ℂ), p.2)‖ = ‖p.1‖ := by simp [Prod.norm_def]
    simp only [hsr, hD0, h11, h12, sub_zero] at h10
    exact h10.trans (by gcongr; linarith)

/-- The one-forms of the fields do not change where the isotopy does not move. -/
theorem IsSlidingLine.form_eq (h : IsSlidingLine K Θ Z n a b η) {A : Set M} (hA : IsClosed A)
    (hΘA : ∀ s, ∀ y ∉ A, Θ s y = y) (s : ℝ) {y : M} (hy : y ∉ A) :
    (K s).form y = (K 0).form y := by
  have h1 : (Θ s : M → M) =ᶠ[𝓝 y] id :=
    (hA.isOpen_compl.eventually_mem hy).mono fun z hz => hΘA s z hz
  rw [← h.pullback_form s, pullback_congr h1]
  ext v
  rw [pullback_apply, mfderiv_id]
  rfl

/-- Every clock gives a moving field. -/
theorem IsSpeedFamily.isMovingField [CompactSpace M] (h : IsSpeedFamily K Θ Z n a b η G)
    (h' : IsSlidingLine K Θ Z n a b η) {A : Set M} (hA : IsClosed A)
    (hΘA : ∀ s, ∀ y ∉ A, Θ s y = y)
    (hnA : n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2)) ⊆ A) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {s₀ s₁ : ℝ} (h0 : ∀ᶠ t in atBot, ρ t = s₀)
    (h1 : ∀ᶠ t in atTop, ρ t = s₁) :
    IsMovingField (fun t => G (ρ t) (deriv ρ t)) A (K s₀) (K s₁) := by
  have hf (s : ℝ) : (K s).frame = (K 0).frame := h'.frame_eq s
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => formField (K 0).frame (G (ρ p.1) (deriv ρ p.1)).form p.2 :=
    h.contMDiff_form.comp (((hρ.prodMk hρ').contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- the ends
  obtain ⟨R₀, h2⟩ := eventually_atBot.1 h0
  obtain ⟨R₁, h3⟩ := eventually_atTop.1 h1
  obtain ⟨R, hR₀, hR₁⟩ : ∃ R, -R < R₀ ∧ R₁ < R :=
    ⟨max (-R₀) R₁ + 1, by linarith [le_max_left (-R₀) R₁], by linarith [le_max_right (-R₀) R₁]⟩
  have hG {s t : ℝ} (ht : ∀ᶠ t in 𝓝 t, ρ t = s) : G (ρ t) (deriv ρ t) = K s := by
    rw [ht.self_of_nhds, EventuallyEq.deriv_eq (f := fun _ => s) ht, deriv_const, h.eq_static]
  have h4 (t : ℝ) (ht : R ≤ t) : G (ρ t) (deriv ρ t) = K s₁ ∧ G (ρ (-t)) (deriv ρ (-t)) = K s₀ :=
    ⟨hG ((lt_mem_nhds (hR₁.trans_le ht)).mono fun t ht => h3 t (le_of_lt ht)),
      hG ((gt_mem_nhds (by linarith : -t < R₀)).mono fun t ht => h2 t (le_of_lt ht))⟩
  refine
  { frame_eq := fun t => (h.frame_eq _ _).trans (hf s₀).symm
    frame_end_eq := (hf s₁).trans (hf s₀).symm
    contMDiff_form := by rwa [hf s₀]
    form_eq := fun t y hy => ?_
    hasEnd_neg := ?_
    hasEnd := ?_ }
  · have h5 := h.form_eq (ρ t) (deriv ρ t) y fun h3 => hy (hnA h3)
    rw [hΘA _ y hy] at h5
    exact (h5.trans (h'.form_eq hA hΘA _ hy)).trans (h'.form_eq hA hΘA _ hy).symm
  · have h5 := hasEnd_of_eq (K 0).isFrame (σ := fun t y => imQ (formField (K 0).frame
      (G (ρ (-t)) (deriv ρ (-t))).form y)) (imQCLM.contMDiff.comp (hs.comp
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))) (R := R) (by
      rintro s (rfl | rfl) t ht y
      · simp [(h4 t ht).1, (h4 R le_rfl).1]
      · simp [(h4 t ht).2, (h4 R le_rfl).2])
    rw [hf s₀]
    simpa only [(h4 R le_rfl).2] using h5
  · have h5 := hasEnd_of_eq (K 0).isFrame (σ := fun t y => imQ (formField (K 0).frame
      (G (ρ t) (deriv ρ t)).form y)) (imQCLM.contMDiff.comp hs) (R := R) (by
      rintro s (rfl | rfl) t ht y
      · simp [(h4 t ht).2, (h4 R le_rfl).2]
      · simp [(h4 t ht).1, (h4 R le_rfl).1])
    rw [hf s₀]
    simpa only [(h4 R le_rfl).1] using h5

end SeibergWitten.HeegaardPlug
