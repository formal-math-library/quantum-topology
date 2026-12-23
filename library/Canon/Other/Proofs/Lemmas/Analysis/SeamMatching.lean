import Canon.Other.Proofs.Lemmas.Analysis.SeamChord

/-!
# Matching two coordinates along a seam

Two smooth maps of the plane near the segment `(-1, 1) × {0}` that both take it increasingly onto
the horizontal axis and keep the sides become equal near the segment after precomposition with
diffeomorphisms of the open disc that are the identity on the circle and keep the sides.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

/-- The inverse of an increasing diffeomorphism of the interval onto the line. -/
lemma contDiff_invFunOn_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo (-1) 1))
    (hd : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < deriv g X) (hb : BijOn g (Ioo (-1) 1) univ) :
    ContDiff ℝ ∞ (invFunOn g (Ioo (-1) 1)) ∧
      (∀ t, invFunOn g (Ioo (-1) 1) t ∈ Ioo (-1 : ℝ) 1 ∧ g (invFunOn g (Ioo (-1) 1) t) = t) ∧
      ∀ t, 0 < deriv (invFunOn g (Ioo (-1) 1)) t := by
  have hmem : ∀ t, invFunOn g (Ioo (-1) 1) t ∈ Ioo (-1 : ℝ) 1 ∧
      g (invFunOn g (Ioo (-1) 1) t) = t := fun t => invFunOn_pos (hb.surjOn (mem_univ t))
  have hsm : ContDiff ℝ ∞ (invFunOn g (Ioo (-1) 1)) := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨hX, ht⟩ := hmem t
    have h := contDiffAt_invFunOn isOpen_Ioo hg hb.injOn hX ?_
    · rw [ht] at h
      exact h.1
    · have he := ((hg.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hX)).hasDerivAt.hasFDerivAt.fderiv
      rw [he]
      simp [ContinuousLinearMap.det, LinearMap.det_ring, (hd _ hX).ne']
  refine ⟨hsm, hmem, fun t => ?_⟩
  obtain ⟨hX, ht⟩ := hmem t
  have h₁ := (((hg.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds hX)).hasDerivAt).comp t ((hsm.differentiable (by simp)) t).hasDerivAt
  have h₂ : HasDerivAt (fun s => s) _ t :=
    h₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ((hmem s).2).symm)
  have h₃ := h₂.unique (hasDerivAt_id t)
  exact (pos_iff_pos_of_mul_pos (by rw [h₃]; exact one_pos)).1 (hd _ hX)

/-- The first row of the derivative along the seam. -/
lemma deriv_eq_fderiv_fst {Ψ : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ} {X : ℝ}
    (hd : DifferentiableAt ℝ Ψ (X, 0)) (hg : ∀ᶠ x in 𝓝 X, Ψ (x, 0) = (g x, 0)) :
    deriv g X = (fderiv ℝ Ψ (X, 0) (1, 0)).1 ∧ (fderiv ℝ Ψ (X, 0) (1, 0)).2 = 0 := by
  have h := hasDerivAt_horizontal hd
  refine ⟨(((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X h).congr_of_eventuallyEq
    (hg.mono fun x hx => (congrArg Prod.fst hx).symm)).deriv, ?_⟩
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X h).unique
    ((hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq (hg.mono fun x hx => congrArg Prod.snd hx))

/-- **Matching along a seam.** -/
theorem exists_seam_matching {O₁ O₂ : Set (ℝ × ℝ)} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    {Ψ₁ Ψ₂ : ℝ × ℝ → ℝ × ℝ} (hΨ₁ : ContDiffOn ℝ ∞ Ψ₁ O₁) (hΨ₂ : ContDiffOn ℝ ∞ Ψ₂ O₂)
    (hseam₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O₁)
    (hseam₂ : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O₂)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, Ψ₁ (X, 0) = (g₁ X, 0))
    (hg₂ : ∀ X ∈ Ioo (-1 : ℝ) 1, Ψ₂ (X, 0) = (g₂ X, 0))
    (hb₁ : BijOn g₁ (Ioo (-1) 1) univ) (hb₂ : BijOn g₂ (Ioo (-1) 1) univ)
    (hu₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ₁ (X, 0) (1, 0)).1)
    (hu₂ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ₂ (X, 0) (1, 0)).1)
    (hs₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ₁ (X, 0) (0, 1)).2)
    (hs₂ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ Ψ₂ (X, 0) (0, 1)).2) :
    ∃ h₁ h₂, IsDiscShift h₁ ∧ IsDiscShift h₂ ∧ ∃ O, IsOpen O ∧ O ⊆ seamDisc ∧
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) ∧ MapsTo h₁ O O₁ ∧ MapsTo h₂ O O₂ ∧
      ∀ p ∈ O, Ψ₁ (h₁ p) = Ψ₂ (h₂ p) := by
  have hd₁ : ∀ p ∈ O₁, DifferentiableAt ℝ Ψ₁ p := fun p hp =>
    (hΨ₁.contDiffAt (hO₁.mem_nhds hp)).differentiableAt (by simp)
  have hd₂ : ∀ p ∈ O₂, DifferentiableAt ℝ Ψ₂ p := fun p hp =>
    (hΨ₂.contDiffAt (hO₂.mem_nhds hp)).differentiableAt (by simp)
  have hrow : ∀ {Ψ : ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ}, (∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = (g X, 0)) →
      ∀ X ∈ Ioo (-1 : ℝ) 1, ∀ᶠ x in 𝓝 X, Ψ (x, 0) = (g x, 0) := fun h X hX =>
    eventually_of_mem (isOpen_Ioo.mem_nhds hX) h
  have hgsm : ∀ {Ψ : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)} {g : ℝ → ℝ}, ContDiffOn ℝ ∞ Ψ O →
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) →
      (∀ X ∈ Ioo (-1 : ℝ) 1, Ψ (X, 0) = (g X, 0)) → ContDiffOn ℝ ∞ g (Ioo (-1) 1) :=
    fun hΨ hs hg => (contDiff_fst.comp_contDiffOn (hΨ.comp
      ((contDiff_id.prodMk contDiff_const).contDiffOn) hs)).congr
        fun X hX => (congrArg Prod.fst (hg X hX)).symm
  have hg₁d : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < deriv g₁ X := fun X hX =>
    (deriv_eq_fderiv_fst (hd₁ _ (hseam₁ X hX)) (hrow hg₁ X hX)).1 ▸ hu₁ X hX
  have hg₂d : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < deriv g₂ X := fun X hX =>
    (deriv_eq_fderiv_fst (hd₂ _ (hseam₂ X hX)) (hrow hg₂ X hX)).1 ▸ hu₂ X hX
  obtain ⟨hinv, hinvm, hinvd⟩ := contDiff_invFunOn_of_deriv_pos (hgsm hΨ₂ hseam₂ hg₂) hg₂d hb₂
  set χ : ℝ → ℝ := invFunOn g₂ (Ioo (-1) 1) ∘ g₁ with hχdef
  have hχm : ∀ X, χ X ∈ Ioo (-1 : ℝ) 1 ∧ g₂ (χ X) = g₁ X := fun X => hinvm (g₁ X)
  have hχ : ContDiffOn ℝ ∞ χ (Ioo (-1) 1) := hinv.comp_contDiffOn (hgsm hΨ₁ hseam₁ hg₁)
  have hχd : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < deriv χ X := fun X hX => by
    rw [deriv_comp X ((hinv.differentiable (by simp)) _)
      (((hgsm hΨ₁ hseam₁ hg₁).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hX))]
    exact mul_pos (hinvd _) (hg₁d X hX)
  have hχmono : StrictMonoOn χ (Ioo (-1) 1) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    hχ.continuousOn (by rwa [interior_Ioo])
  have hχb : BijOn χ (Ioo (-1) 1) (Ioo (-1) 1) := by
    refine ⟨fun X _ => (hχm X).1, hχmono.injOn, fun Y hY => ?_⟩
    obtain ⟨X, hX, e⟩ := hb₁.surjOn (mem_univ (g₂ Y))
    exact ⟨X, hX, hb₂.injOn (hχm X).1 hY ((hχm X).2.trans e)⟩
  obtain ⟨hKs, hKd⟩ := contDiffOn_chordShift_and_det_pos hχ hχd
  have hKc := continuous_chordShift hχmono hχb
  have hK : IsDiscShift (chordShift χ) :=
    { continuous := hKc
      eq_self := fun p hp => if_neg hp
      bijOn := bijOn_chordShift hχb
      contDiffOn := hKs
      det_pos := hKd
      pos := fun p hp => by rwa [chordShift_snd]
      neg := fun p hp => by rwa [chordShift_snd] }
  set O₃ := seamDisc ∩ chordShift χ ⁻¹' O₂ with hO₃def
  have hO₃ : IsOpen O₃ := isOpen_seamDisc.inter (hO₂.preimage hKc)
  have hseamD : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ seamDisc := fun X hX => by
    show X ^ 2 + (0 : ℝ) ^ 2 < 1
    nlinarith [hX.1, hX.2]
  have hseam₃ : ∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O₃ := fun X hX =>
    ⟨hseamD X hX, by rw [mem_preimage, chordShift_apply_seam χ hX]; exact hseam₂ _ (hχm X).1⟩
  have hΨ₃ : ContDiffOn ℝ ∞ (Ψ₂ ∘ chordShift χ) O₃ :=
    hΨ₂.comp (hKs.mono inter_subset_left) fun p hp => hp.2
  have hg₃ : ∀ X ∈ Ioo (-1 : ℝ) 1, (Ψ₂ ∘ chordShift χ) (X, 0) = (g₁ X, 0) := fun X hX => by
    rw [comp_apply, chordShift_apply_seam χ hX, hg₂ _ (hχm X).1, (hχm X).2]
  have hd₃ : ∀ p ∈ O₃, DifferentiableAt ℝ (Ψ₂ ∘ chordShift χ) p := fun p hp =>
    (hΨ₃.contDiffAt (hO₃.mem_nhds hp)).differentiableAt (by simp)
  have hu₃ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (1, 0)).1 :=
    fun X hX => (deriv_eq_fderiv_fst (hd₃ _ (hseam₃ X hX)) (hrow hg₃ X hX)).1 ▸ hg₁d X hX
  have hs₃ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (0, 1)).2 := by
    intro X hX
    have hdK : DifferentiableAt ℝ (chordShift χ) (X, 0) :=
      (hKs.contDiffAt (isOpen_seamDisc.mem_nhds (hseamD X hX))).differentiableAt (by simp)
    have hsnd : (fderiv ℝ (chordShift χ) (X, 0) (0, 1)).2 = 1 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_vertical hdK)).unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => chordShift_snd χ (X, y)))
    have hχX : (chordShift χ (X, 0)) = (χ X, 0) := chordShift_apply_seam χ hX
    have hdΨ : DifferentiableAt ℝ Ψ₂ (chordShift χ (X, 0)) := by
      rw [hχX]; exact hd₂ _ (hseam₂ _ (hχm X).1)
    rw [fderiv_comp _ hdΨ hdK, hχX, ContinuousLinearMap.comp_apply,
      show fderiv ℝ (chordShift χ) (X, 0) (0, 1) =
        (fderiv ℝ (chordShift χ) (X, 0) (0, 1)).1 • (1, (0 : ℝ)) + (0, 1) from
        Prod.ext (by simp) (by simp [hsnd]), map_add, map_smul, Prod.snd_add, Prod.smul_snd,
      (deriv_eq_fderiv_fst (hd₂ _ (hseam₂ _ (hχm X).1)) (hrow hg₂ _ (hχm X).1)).2,
      smul_zero, zero_add]
    exact hs₂ _ (hχm X).1
  have hcont : ∀ {Ψ : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)}, IsOpen O → ContDiffOn ℝ ∞ Ψ O →
      (∀ X ∈ Ioo (-1 : ℝ) 1, (X, (0 : ℝ)) ∈ O) →
      ContinuousOn (fun X : ℝ => (fderiv ℝ Ψ (X, 0) (0, 1)).2) (Ioo (-1) 1) :=
    fun hO hΨ hs => continuous_snd.comp_continuousOn
      (((hΨ.continuousOn_fderiv_of_isOpen hO (by simp)).comp
        (Continuous.prodMk_left (0 : ℝ)).continuousOn hs).clm_apply continuousOn_const)
  obtain ⟨κ, hκ, hκb⟩ := exists_contDiffOn_le_deriv_le
    (η := fun X => min (fderiv ℝ Ψ₁ (X, 0) (0, 1)).2
      (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (0, 1)).2 / 2)
    (((continuous_min.comp_continuousOn
      ((hcont hO₁ hΨ₁ hseam₁).prodMk (hcont hO₃ hΨ₃ hseam₃)))).div_const 2)
    fun X hX => half_pos (lt_min (hs₁ X hX) (hs₃ X hX))
  have hκ₁ : ∀ X ∈ Ioo (-1 : ℝ) 1, 0 < κ X ∧ κ X < (fderiv ℝ Ψ₁ (X, 0) (0, 1)).2 ∧
      κ X < (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (0, 1)).2 := fun X hX => by
    obtain ⟨h₀, hle, -⟩ := hκb X hX
    have := lt_min (hs₁ X hX) (hs₃ X hX)
    refine ⟨h₀, ?_, ?_⟩ <;>
      linarith [min_le_left (fderiv ℝ Ψ₁ (X, 0) (0, 1)).2
        (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (0, 1)).2,
        min_le_right (fderiv ℝ Ψ₁ (X, 0) (0, 1)).2
        (fderiv ℝ (Ψ₂ ∘ chordShift χ) (X, 0) (0, 1)).2]
  obtain ⟨k₁, hk₁, -, P₁, hP₁, hP₁d, hP₁s, hP₁m, hP₁e⟩ :=
    exists_seam_normal_form hO₁ hΨ₁ hseam₁ hg₁ hu₁ hκ fun X hX => ⟨(hκ₁ X hX).1, (hκ₁ X hX).2.1⟩
  obtain ⟨k₂, hk₂, -, P₂, hP₂, -, hP₂s, hP₂m, hP₂e⟩ :=
    exists_seam_normal_form hO₃ hΨ₃ hseam₃ hg₃ hu₃ hκ fun X hX => ⟨(hκ₁ X hX).1, (hκ₁ X hX).2.2⟩
  exact ⟨k₁, chordShift χ ∘ k₂, hk₁, hK.comp hk₂, P₁ ∩ P₂, hP₁.inter hP₂, fun p hp => hP₁d hp.1,
    fun X hX => ⟨hP₁s X hX, hP₂s X hX⟩, fun p hp => hP₁m hp.1, fun p hp => (hP₂m hp.2).2,
    fun p hp => (hP₁e p hp.1).trans (hP₂e p hp.2).symm⟩

end Canon
