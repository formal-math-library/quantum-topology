import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Outside
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.ProductFrames
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of time over a disc

Two cobordisms supported over a disc that correspond under a change of time are isotopic over it:
the change is faded out between two concentric circles, where both cobordisms are products.

## Main results

* `LinkCobordism.IsProductAt.isPositiveFrame_shear`;
* `LinkCobordism.isIsotopicOver_retime`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- A smooth function of a point of space that is `1` over the disc of radius `a` and `0` outside
that of radius `b`. -/
def discFade (c : ℝ × ℝ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ((x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2)) / (b ^ 2 - a ^ 2))

theorem contDiff_discFade (c : ℝ × ℝ) (a b : ℝ) : ContDiff ℝ ∞ (discFade c a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem discFade_of_mem {c : ℝ × ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∈ roundDisc c a) : discFade c a b x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (sub_pos.2 (pow_lt_pow_left₀ hab ha two_ne_zero)), one_mul]
  have hx' : (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 ≤ a ^ 2 := hx
  linarith

theorem discFade_of_notMem {c : ℝ × ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∉ openRoundDisc c b) :
    discFade c a b x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
    (sub_nonneg.2 (pow_le_pow_left₀ ha hab.le 2)))
  exact sub_nonpos.2 (not_lt.1 hx)

namespace LinkCobordism

variable {L₀ L₁ L : Link} {S T : LinkCobordism L₀ L₁}

/-- A linear map that keeps space and stretches time carries positive frames of a product to
positive frames of a product. -/
theorem IsProductAt.isPositiveFrame_shear {t t' : ℝ} (hS : S.IsProductAt L t)
    (hT : T.IsProductAt L t') {x : EuclideanSpace ℝ (Fin 3)} {u v : SpaceTime}
    (h : S.IsPositiveFrame (x, t) u v) {D : SpaceTime → SpaceTime} {A : ℝ} (hA : 0 < A)
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hD : ∀ w, D w = (w.1, A * w.2 + B w.1)) :
    T.IsPositiveFrame (x, t') (D u) (D v) := by
  obtain ⟨hx, hu, hv, hf⟩ := (hS.pos_iff x u v).1 h
  obtain ⟨α, hα⟩ := (hS.mem_span_iff x hx u).1 hu
  obtain ⟨β, hβ⟩ := (hS.mem_span_iff x hx v).1 hv
  refine (hT.pos_iff x _ _).2 ⟨hx, (hT.mem_span_iff x hx _).2 ⟨α, by rw [hD, hα]⟩,
    (hT.mem_span_iff x hx _).2 ⟨β, by rw [hD, hβ]⟩, ?_⟩
  have he : Product.form L (x, t') (D u) (D v) = A * Product.form L (x, t) u v := by
    simp only [Product.form_apply, hD, hα, hβ, map_smul, smul_eq_mul, inner_smul_right]
    ring
  rw [he]
  exact mul_pos hA hf

/-- Supported cobordisms that correspond under a change of time are isotopic over the disc: at
each time either both are one product or the change carries the one oriented slice to the
other. -/
theorem isIsotopicOver_retime {c : ℝ × ℝ} {r : ℝ} (hS : S.IsSupportedOver c r)
    (hT : T.IsSupportedOver c r) (h : TimeChange)
    (H : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ L, S.IsProductAt L t ∧ T.IsProductAt L (h.toFun t)) ∨
      ((∀ x, (x, t) ∈ S.carrier ↔ (x, h.toFun t) ∈ T.carrier) ∧
        ∀ x u v, S.IsPositiveFrame (x, t) u v → T.IsPositiveFrame (x, h.toFun t)
          (u.1, deriv h.toFun t * u.2) (v.1, deriv h.toFun t * v.2))) :
    S.IsIsotopicOver T c r := by
  obtain ⟨a, ⟨ha₀, ha⟩, hSout⟩ := hS.exists_agreeOff
  obtain ⟨a', ⟨ha₀', ha'⟩, hTout⟩ := hT.exists_agreeOff
  set a₀ := max a a' with ha₀def
  obtain ⟨a₁, ha₁, ha₁r⟩ := exists_between (max_lt ha ha' : a₀ < r)
  obtain ⟨a₂, ha₂, ha₂r⟩ := exists_between ha₁r
  have h0₀ : 0 ≤ a₀ := ha₀.le.trans (le_max_left a a')
  have h0₁ : 0 ≤ a₁ := h0₀.trans ha₁.le
  set ψ := discFade c a₁ a₂
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s =>
    Equiv.prodShear (Equiv.refl _) fun x => h.interp (s * ψ x)
  have happ : ∀ s (p : SpaceTime), F s p = (p.1, h.interp (s * ψ p.1) p.2) := fun _ _ => rfl
  have hψ : ContDiff ℝ ∞ ψ := contDiff_discFade c a₁ a₂
  have hsymm : ∀ s (p : SpaceTime), (F s).symm p = (p.1, (h.interp (s * ψ p.1)).symm p.2) :=
    fun _ _ => rfl
  have hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (h.contDiff_interp.comp
      ((contDiff_fst.mul (hψ.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hG : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk (h.contDiff_interp_symm.comp
      ((contDiff_fst.mul (hψ.comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hin : ∀ p : SpaceTime, shadowPoint p ∈ roundDisc c a₁ → F 1 p = (p.1, h.toFun p.2) :=
    fun p hp => by
      rw [happ, one_mul, show ψ p.1 = 1 from discFade_of_mem h0₁ ha₂ hp, h.interp_one]
  -- outside the disc of radius `a₀` both cobordisms are the product of the first link
  have hprod : ∀ {R : LinkCobordism L₀ L₁} {b : ℝ}, 0 ≤ b → b ≤ a₀ →
      AgreeOff R (product L₀) c b univ → ∀ p : SpaceTime, shadowPoint p ∉ openRoundDisc c a₀ →
        ∀ u v, R.IsPositiveFrame p u v ↔ (product L₀).IsPositiveFrame p u v :=
    fun {R b} hb hba hR p hp u v =>
      hR p u v trivial fun hm => hp (openRoundDisc_mono c hb hba hm)
  have hSp := hprod ha₀.le (le_max_left a a') hSout
  have hTp := hprod ha₀'.le (le_max_right a a') hTout
  have hmix : ∀ σ t, h.interp σ t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := fun σ t => by
    have e₀ : h.mix σ 0 = 0 := h.mix_eq_self (fun hm => absurd hm.1 (not_le.2 h.margin_pos)) σ
    have e₁ : h.mix σ 1 = 1 :=
      h.mix_eq_self (fun hm => by linarith [hm.2, h.margin_pos]) σ
    rw [h.interp_apply, mem_Icc, mem_Icc]
    conv_lhs => rw [← e₀, ← e₁, (h.strictMono_mix σ).le_iff_le, (h.strictMono_mix σ).le_iff_le]
  have himg : ∀ p : SpaceTime, F 1 p ∈ T.carrier ↔ p ∈ S.carrier := fun p => by
    by_cases hp : shadowPoint p ∈ openRoundDisc c a₀
    · rw [hin p (le_of_lt (α := ℝ) (openRoundDisc_mono c h0₀ ha₁.le hp))]
      by_cases ht : p.2 ∈ Icc (0 : ℝ) 1
      · rcases H p.2 ht with ⟨L, hS, hT⟩ | ⟨hm, -⟩
        · exact (hT.mem_iff p.1).trans (hS.mem_iff p.1).symm
        · exact (hm p.1).symm
      · exact iff_of_false (fun hp => ht ((h.mem_Icc_iff _).1 (T.mem_slab _ hp)))
          fun hp => ht (S.mem_slab p hp)
    · rw [mem_carrier_iff_of_frames (T := product L₀) (hTp (F 1 p) hp),
        mem_carrier_iff_of_frames (T := product L₀) (hSp p hp)]
      exact and_congr_right fun _ => hmix _ _
  refine ⟨a₂, ⟨h0₁.trans_lt ha₂, ha₂r⟩, F, hF, hG, ?_, fun s x => ⟨?_, ?_⟩, fun s p => ?_,
    fun s p hp => ?_, ?_, fun p u v hpos => ?_⟩
  · refine Equiv.ext fun p => ?_
    simp [happ, h.interp_zero]
  · exact Prod.ext rfl (h.mix_eq_self (fun hm => absurd hm.1 (not_le.2 h.margin_pos)) _)
  · exact Prod.ext rfl (h.mix_eq_self (fun hm => by linarith [hm.2, h.margin_pos]) _)
  · exact hmix _ _
  · rw [happ, show ψ p.1 = 0 from discFade_of_notMem h0₁ ha₂ hp, mul_zero, h.interp_zero]
    rfl
  · ext q
    rw [mem_image_equiv, ← himg, Equiv.apply_symm_apply]
  by_cases hp : shadowPoint p ∈ openRoundDisc c a₁
  · have hd : HasFDerivAt (F 1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
          (deriv h.toFun p.2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
      (hasFDerivAt_fst.prodMk ((h.hasDerivAt p.2).comp_hasFDerivAt p hasFDerivAt_snd))
        |>.congr_of_eventuallyEq (eventually_of_mem
          ((isOpen_shadowPoint_preimage (isOpen_openRoundDisc c a₁)).mem_nhds hp)
          fun q hq => hin q (le_of_lt (α := ℝ) hq))
    rw [hd.fderiv, hin p (le_of_lt (α := ℝ) hp)]
    rcases H p.2 (S.mem_slab p (mem_carrier_of_isPositiveFrame S hpos)) with ⟨L, hS, hT⟩ | ⟨-, hfr⟩
    · exact hS.isPositiveFrame_shear hT hpos (h.deriv_pos p.2) (B := 0) fun w => by simp
    · simpa using hfr p.1 u v hpos
  · have hp₀ : shadowPoint p ∉ openRoundDisc c a₀ := fun hm =>
      hp (openRoundDisc_mono c h0₀ ha₁.le hm)
    have hcar := (mem_carrier_iff_of_frames (hSp p hp₀)).1 (mem_carrier_of_isPositiveFrame S hpos)
    set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Real.smoothTransition (ψ x) with hχdef
    have hχ : HasFDerivAt χ (fderiv ℝ χ p.1) p.1 :=
      ((Real.smoothTransition.contDiff.comp hψ).differentiable (by simp) p.1).hasFDerivAt
    have hd : HasFDerivAt (F 1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
            (χ p.1 • ((deriv h.toFun p.2 • ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin 3)) ℝ) - ContinuousLinearMap.snd ℝ
                (EuclideanSpace ℝ (Fin 3)) ℝ) +
              (h.toFun p.2 - p.2) • (fderiv ℝ χ p.1).comp
                (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)))) p := by
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add ((hχ.comp p hasFDerivAt_fst).mul
        (((h.hasDerivAt p.2).comp_hasFDerivAt p hasFDerivAt_snd).sub hasFDerivAt_snd))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp [happ, h.interp_apply, TimeChange.mix, hχdef]
    rw [hd.fderiv]
    refine (hTp (F 1 p) hp₀ _ _).2 ?_
    rw [happ, one_mul]
    refine (isProductAt_product L₀ hcar.2).isPositiveFrame_shear
      (isProductAt_product L₀ ((hmix _ _).2 hcar.2)) ((hSp p hp₀ u v).1 hpos)
      (h.deriv_mix_pos (ψ p.1) p.2) (B := (h.toFun p.2 - p.2) • fderiv ℝ χ p.1) fun w => ?_
    refine Prod.ext (by simp) ?_
    simp [hχdef]
    ring

end LinkCobordism

end Canon

end
