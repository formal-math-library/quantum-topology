/-
Contraction of the height part of a loop of diffeomorphisms near a boundary circle.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CollarMoves
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyHeight

/-!
# The height part of a loop near a boundary circle

A loop of families of heights on a short collar of a circle is near the end the last member of a
contractible family of moves of the whole collar along its half lines.

## Main results

* `StatementNotions.OpenModuli.exists_heightPart`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The height part.** -/
theorem exists_heightPart {h : P × (EuclideanHalfSpace 1 × Circle) → EuclideanHalfSpace 1}
    {δ R : ℝ} (hδ : 0 < δ)
    (hh : ∀ w : P × (EuclideanHalfSpace 1 × Circle), halfLineCoord w.2.1 < δ →
      ContMDiffAt (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) (𝓡∂ 1) ∞ h w)
    (h0 : ∀ p y, h (p, (halfLineMk 0, y)) = halfLineMk 0)
    (hd : ∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < δ →
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) (fun z => (h (p, z), z.2)) z))
    (hR : ∀ p (z : EuclideanHalfSpace 1 × Circle), R ≤ ‖p‖ → halfLineCoord z.1 < δ →
      h (p, z) = z.1) :
    ∃ (Ψ : Move ((𝓡∂ 1).prod (𝓡 1)) (ℝ × P) (EuclideanHalfSpace 1 × Circle)) (ε : ℝ), 0 < ε ∧
      (∀ p z, Ψ.toFun ((0, p), z) = z) ∧
      (∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        Ψ.toFun ((1, p), z) = (h (p, z), z.2)) ∧
      ∀ p t y, (∀ t', halfLineCoord t' ≤ halfLineCoord t → halfLineCoord t' < δ →
        h (p, (t', y)) = t') → ∀ s, Ψ.toFun ((s, p), (t, y)) = (t, y) := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hhc : ∀ w : P × (EuclideanHalfSpace 1 × Circle), halfLineCoord w.2.1 < δ →
      ContMDiffAt (𝓘(ℝ, P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ (fun w => halfLineCoord (h w)) w :=
    fun w hw => contMDiff_halfLineCoord.contMDiffAt.comp w (hh w hw)
  -- the heights increase along the half lines
  have hpos : ∀ p y, ∀ s ∈ Ioo 0 δ,
      0 < deriv (fun s' => halfLineCoord (h (p, (halfLineMk s', y)))) s := fun p y s hs => by
    refine deriv_pos_of_deriv_ne_zero_of_nonneg (fun s hs => ?_) (by rw [h0, hzero])
      (fun _ => halfLineCoord_nonneg _) (fun s hs => ?_) hs
    · refine ContinuousAt.continuousWithinAt (ContinuousAt.comp
        (f := fun s' => ((p, (halfLineMk s', y)) : P × (EuclideanHalfSpace 1 × Circle)))
        (g := fun w => halfLineCoord (h w)) (hhc _ ?_).continuousAt ?_)
      · exact (halfLineCoord_mk_of_nonneg hs.1).trans_lt hs.2
      · exact (continuous_const.prodMk (continuous_halfLineMk.prodMk continuous_const)).continuousAt
    · have hsδ : halfLineCoord (halfLineMk s) < δ :=
        (halfLineCoord_mk_of_nonneg hs.1.le).trans_lt hs.2
      refine (injective_mfderiv_iff_deriv_ne_zero (J := 𝓡 1)
        (Ψ := fun z : EuclideanHalfSpace 1 × Circle => (h (p, z), z.2)) hs.1 y ?_ fun _ => rfl).1
        (hd p (halfLineMk s, y) hsδ)
      exact (ContMDiffAt.prodMk (ContMDiffAt.comp (g := h) (halfLineMk s, y)
        (hh (p, (halfLineMk s, y)) hsδ) (contMDiffAt_const.prodMk contMDiffAt_id))
        contMDiffAt_snd).mdifferentiableAt (by simp)
  obtain ⟨A, ε, R', hε, hAsm, hAnn, hAnear, hAfar, hAd, hAfix⟩ :=
    exists_family_height (h := fun w => halfLineCoord (h w)) hδ hhc
      (fun p y => by rw [h0, hzero]) hpos (fun p z hp hz => by rw [hR p z hp hz])
  have hA0 : ∀ p y, A (p, (halfLineMk 0, y)) = 0 := fun p y => by
    rw [hAnear _ (by rwa [hzero]), h0, hzero]
  have hAp : ∀ p, ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun z : EuclideanHalfSpace 1 × Circle => A (p, z) := fun p =>
    hAsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hApos : ∀ p y, (0 : ℝ) < mfderiv (𝓡∂ 1) 𝓘(ℝ)
      (fun t : EuclideanHalfSpace 1 => A (p, (t, y))) (halfLineMk 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro p y
    refine lt_of_le_of_ne (mfderiv_single_nonneg
      ((((hAp p) _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
      (hA0 p y) fun _ => hAnn _) (Ne.symm ?_)
    refine (injective_mfderiv_prodMk_halfLineMk_iff (hAp p) (fun _ => hAnn _) y).1 ?_
    have hopen : IsOpen {z : EuclideanHalfSpace 1 × Circle | halfLineCoord z.1 < min ε δ} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    have hev : (fun z : EuclideanHalfSpace 1 × Circle => (halfLineMk (A (p, z)), z.2))
        =ᶠ[𝓝 (halfLineMk 0, y)] fun z => (h (p, z), z.2) := by
      filter_upwards [hopen.mem_nhds (show halfLineCoord ((halfLineMk 0, y) :
        EuclideanHalfSpace 1 × Circle).1 < min ε δ by rw [hzero]; exact lt_min hε hδ)] with z hz
      rw [hAnear _ (lt_of_lt_of_le hz (min_le_left _ _)), halfLineMk_coord]
    rw [hev.mfderiv_eq]
    exact hd p _ (by rwa [hzero])
  -- the heights, on their way from the coordinate
  set σ : ℝ → ℝ := SmoothReparam.step 0 1 with hσdef
  have hσ01 : ∀ s, 0 ≤ σ s ∧ σ s ≤ 1 := fun s =>
    ⟨SmoothReparam.step_nonneg _ _ _, SmoothReparam.step_le_one _ _ _⟩
  set B : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) → ℝ :=
    fun q => (1 - σ q.1.1) * halfLineCoord q.2.1 + σ q.1.1 * A (q.1.2, q.2) with hB
  have hBsm : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ B := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞
        fun q : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) => σ q.1.1 :=
      ((SmoothReparam.contDiff_step 0 1).comp contDiff_fst).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × P).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ, P) ∞
        fun q : (ℝ × P) × (EuclideanHalfSpace 1 × Circle) => q.1.2 :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub h1).mul
      (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd))).add
      (h1.mul (hAsm.comp (h2.prodMk contMDiff_snd)))
  obtain ⟨Ψ, hΨ⟩ := exists_heightMove hBsm
    (fun q => add_nonneg (mul_nonneg (sub_nonneg.2 (hσ01 _).2) (halfLineCoord_nonneg _))
      (mul_nonneg (hσ01 _).1 (hAnn _)))
    (fun q y => by simp only [hB, hA0, hzero, mul_zero, add_zero]) (R := R')
    (fun q z hz => by
      simp only [hB]
      rw [hAfar (q.2, z) hz]
      ring)
    (fun q y s hs => by
      have hAs := hAd q.2 y s hs
      have hev : (fun s' => B (q, (halfLineMk s', y))) =ᶠ[𝓝 s]
          fun s' => (1 - σ q.1) * s' + σ q.1 * A (q.2, (halfLineMk s', y)) := by
        filter_upwards [lt_mem_nhds hs] with s' hs'
        simp only [hB, halfLineCoord_mk_of_nonneg hs'.le]
      have hsum : HasDerivAt (fun s' => (1 - σ q.1) * s' + σ q.1 * A (q.2, (halfLineMk s', y)))
          ((1 - σ q.1) * 1 + σ q.1 * deriv (fun s' => A (q.2, (halfLineMk s', y))) s) s :=
        ((hasDerivAt_id s).const_mul _).add
          ((differentiableAt_of_deriv_ne_zero hAs.ne').hasDerivAt.const_mul _)
      rw [hev.deriv_eq, hsum.deriv]
      rcases (hσ01 q.1).1.eq_or_lt with hz | hz
      · rw [← hz]; simp
      · have := mul_pos hz hAs
        linarith [(hσ01 q.1).2])
    (fun q y => by
      have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 => A (q.2, (t, y)))
          (halfLineMk 0) :=
        (((hAp q.2) _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 => A (q.2, (t, y))) (halfLineMk 0)
      have hD : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 => A (q.2, (t, y)))
          (halfLineMk 0) D := h1.hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 => B (q, (t, y)))
          (halfLineMk 0) ((1 - σ q.1) •
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) + σ q.1 • D) :=
        ((hasMFDerivAt_halfLineCoord (halfLineMk 0)).const_smul (1 - σ q.1)).add
          (hD.const_smul (σ q.1))
      rw [h2.mfderiv]
      show (1 - σ q.1) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 +
        σ q.1 * D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ)
      refine ne_of_gt ?_
      rw [PiLp.single_apply, if_pos rfl, mul_one]
      rcases (hσ01 q.1).1.eq_or_lt with hs | hs
      · rw [← hs]; simp
      · have : (0 : ℝ) < σ q.1 * D (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
          mul_pos hs (hApos q.2 y)
        linarith [(hσ01 q.1).2])
  have hid : ∀ s p (z : EuclideanHalfSpace 1 × Circle), A (p, z) = halfLineCoord z.1 →
      Ψ.toFun ((s, p), z) = z := fun s p z hz => by
    rw [hΨ]
    simp only [hB, hz]
    refine Prod.ext (halfLine_ext ?_) rfl
    rw [← add_mul, sub_add_cancel, one_mul, halfLineMk_coord]
  refine ⟨Ψ, min ε δ, lt_min hε hδ, fun p z => ?_, fun p z hz => ?_, fun p t y hty s => ?_⟩
  · rw [hΨ]
    simp only [hB, hσdef, SmoothReparam.step_of_le zero_lt_one le_rfl, sub_zero, one_mul, zero_mul,
      add_zero, halfLineMk_coord]
  · rw [hΨ]
    simp only [hB, hσdef, SmoothReparam.step_of_ge zero_lt_one le_rfl, sub_self, one_mul, zero_mul,
      zero_add]
    rw [hAnear _ (lt_of_lt_of_le hz (min_le_left _ _)), halfLineMk_coord]
  · exact hid s p (t, y) (hAfix p t y fun t' ht ht' => by rw [hty t' ht ht'])

end StatementNotions.OpenModuli
