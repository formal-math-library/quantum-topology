import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GluedTurn

/-!
# The glued map cuts out a sheet

At small scale the glued map takes the value one transversally to the levels of the height near
the edge and to the levels of the weight `|φ - 1|² height` up to `ε`, and it cuts out a sheet.

## Main results

* `Canon.Sutured.Piece.surjective_height_gluedMap`
* `Canon.Sutured.Piece.surjective_weight_gluedMap`
* `Canon.Sutured.Piece.isSheet_gluedMap`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {φ : N → ℂ} {g o : N → ℝ} {w ε η a δ : ℝ} {x : N}

/-- On the piece the weight is at most four times the height. -/
theorem IsSheet.cutHeight_le (hφ : P.IsSheet φ) (hx : 0 ≤ P.height x) :
    P.cutHeight φ 0 x ≤ 4 * P.height x := by
  have hn : Complex.normSq (φ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx, one_pow]
  have hre : -1 ≤ (φ x).re := by
    have := neg_le_of_abs_le ((Complex.abs_re_le_norm (φ x)).trans_eq (hφ.norm_eq_one x hx))
    linarith
  have hG : cutGauge φ x ≤ 4 := by
    simp only [cutGauge, Complex.normSq_sub, hn, map_one, mul_one]
    linarith
  simpa [cutHeight] using mul_le_mul_of_nonneg_right hG hx

/-- Above the scale of the profile the glued map is not one on the sheet. -/
theorem IsSheet.mem_offSheet_of_gluedMap (hφ : P.IsSheet φ) (hw : 0 < w) (hh : w ≤ P.height x)
    (h1 : P.gluedMap φ g o w ε η x = 1) : x ∈ P.offSheet φ := by
  refine hφ.mem_offSheet (hw.trans_le hh) fun hp => ?_
  have hF : P.cutHeight φ 0 x = 0 := by simp [cutHeight, cutGauge, hp]
  rw [gluedMap, gluedShift, if_neg (by simp [hF]), sideProfile_of_ge hw hh, hp, one_mul,
    Circle.coe_eq_one, Circle.exp_eq_one] at h1
  obtain ⟨n, hn⟩ := h1
  have hA : cutAngle (P.sign x) (P.height x) = n :=
    mul_left_cancel₀ (two_ne_zero' ℝ) (mul_right_cancel₀ pi_ne_zero (by linarith))
  obtain ⟨h2, h3⟩ := cutAngle_mem_Ioo (P.sign x) (P.height x)
  rw [hA] at h2 h3
  have h4 : (0 : ℤ) < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- All cut heights have the same differential. -/
theorem mfderiv_cutHeight_eq [IsManifold (𝓡 3) ∞ N] (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (ε δ : ℝ) (v : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ δ) x v) := by
  obtain ⟨c, -, -, hc⟩ := exists_curve_hasDerivAt x v
  have h1 := hc _ ((contMDiff_cutHeight (P := P) hφ ε x).mdifferentiableAt (by simp))
  have h2 : HasDerivAt (P.cutHeight φ ε ∘ c)
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ δ) x v) 0 :=
    ((hc _ ((contMDiff_cutHeight (P := P) hφ δ x).mdifferentiableAt (by simp))).add_const
      (δ - ε)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp only [comp_apply, cutHeight]
        ring)
  exact h1.unique h2

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near the edge the glued map is transversal to the levels of the height. -/
theorem surjective_height_gluedMap (hφ : P.IsSheet φ) (hη : η ∈ Ioo 0 ε)
    (hedge : ∀ x, P.height x ∈ Icc 0 a → P.shiftedMap φ o w x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (P.shiftedMap φ o w y).im)) x))
    (ha : 4 * a < ε - η) (hx : P.height x ∈ Icc 0 a) (h1 : P.gluedMap φ g o w ε η x = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (P.gluedMap φ g o w ε η y).im)) x) := by
  have hF : P.cutHeight φ 0 x < ε - η := by linarith [hφ.cutHeight_le hx.1, hx.2]
  have hev : (fun y => (P.height y, (P.gluedMap φ g o w ε η y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, (P.shiftedMap φ o w y).im) := by
    filter_upwards [((continuous_cutHeight hφ.contMDiff.continuous 0).continuousAt).eventually
      (gt_mem_nhds hF)] with y hy
    rw [gluedMap_of_le hη.1 hy.le]
  rw [hev.mfderiv_eq]
  exact hedge x hx (gluedMap_of_le hη.1 hF.le ▸ h1)

/-- Up to the weight `ε` the glued map is transversal to the levels of the weight. -/
theorem surjective_weight_gluedMap (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ho : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o) (hw : 0 < w)
    (hη : η ∈ Ioo 0 ε)
    (hwidth : ∀ x ∈ P.side, P.cutHeight φ 0 x ∈ Icc (ε - η) ε → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) * P.slopeGap φ x + s * arctan (g x) = 0 →
      ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v = (0 : ℝ) ∧
        0 < (1 - s) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
          s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v))
    (hh : w < P.height x) (hF : P.cutHeight φ 0 x ∈ Ioc 0 ε)
    (h1 : P.gluedMap φ g o w ε η x = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.cutHeight φ ε y, (P.gluedMap φ g o w ε η y).im)) x) := by
  have hx := hφ.mem_offSheet_of_cutHeight hF.1
  have hK := (gluedMap_eq_one_iff hφ hw hx hh.le).1 h1
  have hf := contMDiff_cutHeight (P := P) hφ.contMDiff ε
  obtain ⟨hside, hsut⟩ := hε.2 _ hF
  have hzero : P.cutHeight φ (P.cutHeight φ 0 x) x = 0 := by simp [cutHeight]
  have hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x ≠ 0 := fun h =>
    hside.regular x hzero (ContinuousLinearMap.ext fun v =>
      (mfderiv_cutHeight_eq hφ.contMDiff _ ε v).trans (DFunLike.congr_fun h v))
  obtain ⟨v, hv, hpos⟩ : ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v = (0 : ℝ) ∧
      0 < (1 - glueWeight ε η (P.cutHeight φ 0 x)) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
        glueWeight ε η (P.cutHeight φ 0 x) *
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v) := by
    rcases le_total (ε - η) (P.cutHeight φ 0 x) with h | h
    · exact hwidth x hx.1.le ⟨h, hF.2⟩ _ (glueWeight_mem_Icc _ _ _) hK
    have hm := glueWeight_of_le hη.1 h
    have hC : P.cutSign φ x = 0 := (hφ.slopeGap_eq_zero_iff hx).1 (by
      simpa [gluedGap, hm] using hK)
    obtain ⟨v, hv⟩ := hsut x hzero hC ((0 : ℝ), (1 : ℝ))
    have hp := (mfderiv_pair_apply (((contMDiff_cutHeight hφ.contMDiff _) x).mdifferentiableAt
      (by simp)) ((contMDiff_cutSign (P := P) hφ.contMDiff x).mdifferentiableAt (by simp))
        v).symm.trans hv
    obtain ⟨ρ, hρ, hρD⟩ := exists_mfderiv_slopeGap hφ hx hC
    refine ⟨v, (mfderiv_cutHeight_eq hφ.contMDiff ε _ v).trans (congrArg Prod.fst hp), ?_⟩
    rw [hm, hρD v, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x v) = 1 from
      congrArg Prod.snd hp]
    exact (fun q => by simpa using hρ : ∀ q : ℝ, 0 < (1 - 0) * (ρ * 1) + 0 * q) _
  refine surjective_mfderiv_pair ((hf x).mdifferentiableAt (by simp))
    (((Complex.imCLM.contDiff.contMDiff.comp (contMDiff_gluedMap hφ hg ho hw hη))
      x).mdifferentiableAt
      (by simp)) hne hv (fun h => ?_)
  have hd := mfderiv_im_gluedMap hφ hg ho hw hη hx hh hK (v := v) (by
    rw [mfderiv_cutHeight_eq hφ.contMDiff 0 ε v,
      show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v) = 0 from hv, mul_zero])
  exact (mul_pos two_pos hpos).ne' (hd.symm.trans h)

/-- The glued map cuts out a sheet. -/
theorem isSheet_gluedMap (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hδ : 0 ≤ δ) (ho : P.IsSideChoice δ o) (hw : 0 < w)
    (hη : η ∈ Ioo 0 ε)
    (hgreg : ∀ x, 0 ≤ P.cutHeight φ ε x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hwidth : ∀ x ∈ P.side, P.cutHeight φ 0 x ∈ Icc (ε - η) ε → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) * P.slopeGap φ x + s * arctan (g x) = 0 →
      ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v = (0 : ℝ) ∧
        0 < (1 - s) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
          s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v))
    (hedge : ∀ x, P.height x ∈ Icc 0 a → P.shiftedMap φ o w x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (P.shiftedMap φ o w y).im)) x))
    (ha : 4 * a < ε - η) (hwa : w < a) : P.IsSheet (P.gluedMap φ g o w ε η) := by
  have hφ' := contMDiff_gluedMap hφ hg ho.contMDiff hw hη
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (P.gluedMap φ g o w ε η y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ'
  have htr : ∀ x, P.height x ∈ Icc 0 a → P.gluedMap φ g o w ε η x = 1 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (P.gluedMap φ g o w ε η y).im)) x) :=
    fun x hx h1 => surjective_height_gluedMap hφ hη hedge ha hx h1
  have hF0 : ∀ x, P.height x = 0 → P.cutHeight φ 0 x < ε - η := fun x hx => by
    simpa [cutHeight, hx] using hη.2
  have hsut : ∀ x, P.height x = 0 → P.sign x = 0 → P.gluedMap φ g o w ε η x = φ x :=
    fun x hx hs => (gluedMap_of_le hη.1 (hF0 x hx).le).trans
      (shiftedMap_eq_of_mem_sutures hδ ho hw ⟨hx, hs⟩)
  refine ⟨hφ', fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => htr x ⟨hx.ge, by linarith⟩ h1,
    fun x hx hs h1 => ?_, fun x hx => ?_⟩
  · rw [gluedMap, norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  · rcases le_total (P.height x) a with hxa | hxa
    · exact mfderiv_ne_zero_of_surjective_pair ((P.isCompactSide.contMDiff x).mdifferentiableAt
        (by simp)) ((him x).mdifferentiableAt (by simp)) (htr x ⟨hx, hxa⟩ h1)
    have hh : w < P.height x := hwa.trans_le hxa
    have hxO := hφ.mem_offSheet_of_gluedMap hw hh.le h1
    rcases le_or_gt (P.cutHeight φ 0 x) ε with hxε | hxε
    · have hFp : 0 < P.cutHeight φ 0 x := by
        simpa [cutHeight, cutGauge] using mul_pos (Complex.normSq_pos.2
          (sub_ne_zero.2 (ne_one_of_mem_offSheet hxO))) hxO.1
      exact mfderiv_ne_zero_of_surjective_pair
        ((contMDiff_cutHeight (P := P) hφ.contMDiff ε x).mdifferentiableAt (by simp))
        ((him x).mdifferentiableAt (by simp))
        (surjective_weight_gluedMap hφ hε hg ho.contMDiff hw hη hwidth hh ⟨hFp, hxε⟩ h1)
    have hK := (gluedMap_eq_one_iff hφ hw hxO hh.le).1 h1
    have hm := glueWeight_of_ge hη.1 hxε.le
    have hgx : g x = 0 := by simpa [gluedGap, hm] using hK
    have hne := hgreg x (by simp only [cutHeight, sub_zero] at hxε ⊢; linarith) hgx
    intro h0
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have hd := mfderiv_im_gluedMap hφ hg ho.contMDiff hw hη hxO hh hK (v := v)
      (by rw [deriv_glueWeight_of_ge hη.1 hxε.le, zero_mul])
    obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
    have h2 := (hc g ((hg x).mdifferentiableAt (by simp))).arctan
    simp only [comp_apply, hc0, hgx] at h2
    have h3 := (hc (fun y => arctan (g y)) (((contDiff_arctan.contMDiff.comp hg)
      x).mdifferentiableAt (by simp))).unique h2
    rw [hm, h0, h3] at hd
    have : (0 : ℝ) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) := by
      have e : ∀ p q : ℝ, (0 : ℝ) = 2 * ((1 - 1) * p + 1 * (1 / (1 + 0 ^ 2) * q)) → 0 = q := by
        intro p q hpq
        linarith
      exact e _ _ hd
    exact this.symm
  · -- at the sutures nothing changes to first order
    have hev : (fun y => (P.height y, P.sign y, (P.gluedMap φ g o w ε η y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (P.shiftedMap φ o w y).im) := by
      filter_upwards [(continuous_cutHeight hφ.contMDiff.continuous 0).continuousAt.eventually
        (gt_mem_nhds (hF0 x hx))] with y hy
      rw [gluedMap_of_le hη.1 hy.le]
    rw [hev.mfderiv_eq]
    exact hφ.surjective_sutures_shiftedMap hδ ho hw hx hs (gluedMap_of_le hη.1 (hF0 x hx).le ▸ h1)
  · rw [hsut x (P.filled_subset hx).1 (P.filled_subset hx).2]
    exact hφ.ne_one_of_filled x hx

end Canon.Sutured.Piece

end
