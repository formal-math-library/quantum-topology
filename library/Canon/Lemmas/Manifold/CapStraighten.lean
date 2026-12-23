/-
Straightening a self-map of a cap domain on a compact set by a family supported in the interior.
-/
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Straightening self-maps of cap domains

Let `φ` be an injective orientation-preserving local diffeomorphism near a cap domain `Q` without
a closed hole `H`, which maps `Q` without the hole onto itself and the frontier into itself and
fixes two neighbouring corners.  On every compact set `P` of `Q` outside the hole, near whose
frontier points `φ` is the identity, `φ` agrees with the end of a family of diffeomorphisms
supported in the interior of `Q` outside the hole.

On the frontier `φ` is joined to the identity by `(1 - s) • id + s • φ`, corrected outwards by a
multiple of `s (1 - s) D y • y`, `D` the defining function, so that its Jacobian stays positive.
Extending this isotopy, pushing `P` radially into the range of the extension and conjugating the
push by `φ` gives the family.

## Main results

* `Manifold.CapDomain.exists_supportedFamily_straighten`.
-/

open Set Function Filter Metric Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

/-- A real linear map of the plane with non-zero determinant is bijective. -/
theorem bijective_of_det_ne_zero_complex {L : ℂ →L[ℝ] ℂ} (h : L.det ≠ 0) : Bijective L :=
  (LinearEquiv.ofIsUnitDet (f := (L : ℂ →ₗ[ℝ] ℂ)) (v := Complex.basisOneI) (v' := Complex.basisOneI)
    (by rw [LinearMap.det_toMatrix]; exact h.isUnit)).bijective

/-- The correction term in the determinant of `A + α(·) y`. -/
def rankOneGain (A : ℂ →L[ℝ] ℂ) (α : ℂ →L[ℝ] ℝ) (y : ℂ) : ℝ :=
  α 1 * complexCross y (A Complex.I) + α Complex.I * complexCross (A 1) y

/-- The determinant of a rank one perturbation. -/
theorem det_add_smulRight (A : ℂ →L[ℝ] ℂ) (α : ℂ →L[ℝ] ℝ) (y : ℂ) (μ : ℝ) :
    (A + μ • α.smulRight y).det = A.det + μ * rankOneGain A α y := by
  simp only [det_eq_complexCross, rankOneGain, complexCross, add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The correction term in a basis whose first vector is killed by the functional. -/
theorem rankOneGain_mul_complexCross (A : ℂ →L[ℝ] ℂ) (α : ℂ →L[ℝ] ℝ) {v : ℂ} (y : ℂ)
    (hv : α v = 0) : rankOneGain A α y * complexCross v y = α y * complexCross (A v) y := by
  have h := complexCross_map (A + (1 : ℝ) • α.smulRight y) v y
  have h' := complexCross_map A v y
  rw [det_add_smulRight] at h
  simp only [add_apply, one_smul,
    ContinuousLinearMap.smulRight_apply, hv, zero_smul, add_zero] at h
  simp only [complexCross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at h h' ⊢
  linear_combination h' - h

namespace CapDomain

variable {n : ℕ} (Q : CapDomain n)

/-- A homeomorphism which carries the frontier of a cap domain into it carries the domain into
itself, and its interior into the interior. -/
theorem mapsTo_interior (h : ℂ ≃ₜ ℂ) (hh : h '' frontier Q.carrier ⊆ Q.carrier) :
    MapsTo h (interior Q.carrier) (interior Q.carrier) := by
  have hsub : h '' Q.carrier ⊆ Q.carrier := by
    intro z hz
    by_contra hzQ
    obtain ⟨L, u, hL, hu⟩ := geometric_hahn_banach_closed_point Q.convex Q.isCompact.isClosed hzQ
    obtain ⟨w, hw, hmax⟩ := (Q.isCompact.image h.continuous).exists_isMaxOn ⟨z, hz⟩
      L.continuous.continuousOn
    have hne : L ≠ 0 := fun h0 => by
      have := (hL 0 (interior_subset Q.zero_mem)).trans hu
      simp [h0] at this
    have hwf : w ∈ frontier (h '' Q.carrier) := by
      refine ⟨subset_closure hw, fun hwi => hne ?_⟩
      have hloc : IsLocalMax L w := hmax.isLocalMax (mem_interior_iff_mem_nhds.1 hwi)
      simpa using hloc.hasFDerivAt_eq_zero (L.hasFDerivAt)
    rw [← h.image_frontier] at hwf
    linarith [hL w (hh hwf), show L z ≤ L w from hmax hz]
  intro z hz
  have h1 : h z ∈ interior (h '' Q.carrier) := by
    rw [← h.image_interior]
    exact mem_image_of_mem h hz
  exact interior_mono hsub h1

variable {U : Set ℂ} {φ : ℂ → ℂ}

/-- The linear stage `(1 - s) • id + s • Dφ`. -/
private def mix (φ : ℂ → ℂ) (s : ℝ) (y : ℂ) : ℂ →L[ℝ] ℂ :=
  (1 - s) • ContinuousLinearMap.id ℝ ℂ + s • fderiv ℝ φ y

section

variable (hU : IsOpen U) (hfrU : frontier Q.carrier ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
  (hinj : InjOn φ U) (hdet : ∀ y ∈ U, 0 < (fderiv ℝ φ y).det)
  (hfr : MapsTo φ (frontier Q.carrier) (frontier Q.carrier)) {i₀ : Fin n}
  (ha : φ (Q.pt i₀ (Q.lo i₀)) = Q.pt i₀ (Q.lo i₀))
  (hb : φ (Q.pt i₀ (Q.hi i₀)) = Q.pt i₀ (Q.hi i₀))

include hU hfrU hφ hinj hdet hfr ha hb in
/-- A constant with which the outward correction makes all stages on the frontier orientation
preserving. -/
theorem exists_gain_constant {η : ℂ → ℝ} (hη : Continuous η) (hηnn : ∀ y, 0 ≤ η y)
    (hη0 : ∀ y ∈ frontier Q.carrier, η y = 0 → fderiv ℝ φ y = ContinuousLinearMap.id ℝ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier,
      0 < (mix φ s y).det + C * (s * (1 - s) * η y *
        rankOneGain (mix φ s y) (fderiv ℝ Q.defining y) y) := by
  choose u u' humono hulo huhi hu using
    Q.exists_param hU hfrU hφ hinj hdet hfr ha hb
  -- determinants along the frontier
  let G : ℝ × ℂ → ℝ := fun q =>
    q.1 * (1 - q.1) * η q.2 * rankOneGain (mix φ q.1 q.2) (fderiv ℝ Q.defining q.2) q.2
  have hmixτ : ∀ i, ∀ t ∈ Icc (Q.lo i) (Q.hi i), ∀ s : ℝ, mix φ s (Q.pt i t) (Q.tan i t) =
      (1 - s) • Q.tan i t + (s * u' i t) • Q.tan i (u i t) := fun i t ht s => by
    simp [mix, (hu i t ht).2.2.2, mul_assoc]
  have hdetcorner : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (mix φ s (Q.pt i (Q.hi i))).det := by
    intro i s hs
    have e1 := hmixτ i (Q.hi i) (right_mem_Icc.2 (Q.lo_lt_hi i).le) s
    have e2 := hmixτ (Q.next i) _ (left_mem_Icc.2 (Q.lo_lt_hi (Q.next i)).le) s
    rw [huhi, ← add_smul] at e1
    rw [hulo, ← add_smul, ← Q.pt_hi] at e2
    have h := complexCross_map (mix φ s (Q.pt i (Q.hi i))) (Q.tan i (Q.hi i))
      (Q.tan (Q.next i) (Q.lo (Q.next i)))
    rw [e1, e2] at h
    have hpos : ∀ v : ℝ, 0 < v → 0 < 1 - s + s * v := fun v hv => by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · simp
      · nlinarith [mul_pos h0 hv, hs.2]
    have hp1 := hpos _ (hu i _ (right_mem_Icc.2 (Q.lo_lt_hi i).le)).2.2.1
    have hp2 := hpos _ (hu (Q.next i) _ (left_mem_Icc.2 (Q.lo_lt_hi (Q.next i)).le)).2.2.1
    have hne : complexCross (Q.tan i (Q.hi i)) (Q.tan (Q.next i) (Q.lo (Q.next i))) ≠ 0 :=
      Q.corner_indep i
    have heq : (mix φ s (Q.pt i (Q.hi i))).det =
        (1 - s + s * u' i (Q.hi i)) * (1 - s + s * u' (Q.next i) (Q.lo (Q.next i))) := by
      refine mul_right_cancel₀ hne ?_
      rw [← h]
      simp only [complexCross, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hp1 hp2
  have hGcorner : ∀ i s, G (s, Q.pt i (Q.hi i)) = 0 := fun i s => by
    simp [G, rankOneGain, Q.fderiv_defining_corner i]
  -- the gain is positive over the interiors of the caps
  have hgain : ∀ i, ∀ t ∈ Ioo (Q.lo i) (Q.hi i), ∀ s ∈ Icc (0 : ℝ) 1,
      0 < rankOneGain (mix φ s (Q.pt i t)) (fderiv ℝ Q.defining (Q.pt i t)) (Q.pt i t) := by
    intro i t ht s hs
    have ht' := Ioo_subset_Icc_self ht
    have h := rankOneGain_mul_complexCross (mix φ s (Q.pt i t))
      (fderiv ℝ Q.defining (Q.pt i t)) (Q.pt i t) (Q.fderiv_defining_tan i ht')
    have e : complexCross (mix φ s (Q.pt i t) (Q.tan i t)) (Q.pt i t) =
        (1 - s) * (t * Q.slope i t - Q.height i t) +
          s * u' i t * (t * Q.slope i (u i t) - Q.height i t) := by
      rw [hmixτ i t ht' s, ← Q.complexCross_tan_pt i t t, ← Q.complexCross_tan_pt i (u i t) t]
      simp only [complexCross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      ring
    rw [e, Q.complexCross_tan_pt] at h
    have h1 := Q.star i t ht' t ht'
    have h2 := Q.star i t ht' (u i t) (hu i t ht').1
    have hα : 0 < fderiv ℝ Q.defining (Q.pt i t) (Q.pt i t) := Q.outward i t ht
    have hu' := (hu i t ht').2.2.1
    have hneg : (1 - s) * (t * Q.slope i t - Q.height i t) +
        s * u' i t * (t * Q.slope i (u i t) - Q.height i t) < 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · linarith
      · nlinarith [mul_pos (mul_pos h0 hu') h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]
    by_contra hle
    nlinarith [mul_pos hα (neg_pos.2 hneg),
      mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) h1.le]
  have hGnn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, 0 ≤ G (s, y) := by
    intro s hs y hy
    obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · obtain ⟨i', rfl⟩ := Finite.injective_iff_surjective.1 Q.next_injective i
      rw [← Q.pt_hi, hGcorner]
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · rw [hGcorner]
    exact mul_nonneg (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (hηnn _))
      (hgain i t ⟨h1, h2⟩ s hs).le
  let K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ frontier Q.carrier
  have hKc : IsCompact K := isCompact_Icc.prod Q.isCompact_frontier
  have hfd : ContinuousOn (fun q : ℝ × ℂ => fderiv ℝ φ q.2) K :=
    (hφ.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuous_snd.continuousOn
      fun q hq => hfrU hq.2
  have hmixc : ContinuousOn (fun q : ℝ × ℂ => mix φ q.1 q.2) K :=
    ((continuous_const.sub continuous_fst).smul continuous_const).continuousOn.add
      (continuous_fst.continuousOn.smul hfd)
  have hdetc : ContinuousOn (fun q : ℝ × ℂ => (mix φ q.1 q.2).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hmixc
  have hGc : ContinuousOn G K := by
    have hα : Continuous fun q : ℝ × ℂ => fderiv ℝ Q.defining q.2 :=
      (Q.contDiff_defining.continuous_fderiv (by simp)).comp continuous_snd
    have hAv : ∀ v : ℂ, ContinuousOn (fun q : ℝ × ℂ => mix φ q.1 q.2 v) K := fun v =>
      hmixc.clm_apply continuousOn_const
    simp only [G, rankOneGain, complexCross]
    refine ((continuous_fst.mul (continuous_const.sub continuous_fst)).continuousOn.mul
      (hη.comp continuous_snd).continuousOn).mul ?_
    refine ((hα.clm_apply continuous_const).continuousOn.mul ?_).add
      ((hα.clm_apply continuous_const).continuousOn.mul ?_)
    · exact ((continuous_re.comp continuous_snd).continuousOn.mul
        (continuous_im.comp_continuousOn (hAv _))).sub
        ((continuous_im.comp continuous_snd).continuousOn.mul
          (continuous_re.comp_continuousOn (hAv _)))
    · exact ((continuous_re.comp_continuousOn (hAv _)).mul
        (continuous_im.comp continuous_snd).continuousOn).sub
        ((continuous_im.comp_continuousOn (hAv _)).mul
          (continuous_re.comp continuous_snd).continuousOn)
  let S : Set (ℝ × ℂ) := K ∩ (fun q => (mix φ q.1 q.2).det) ⁻¹' Iic 0
  have hS : IsCompact S :=
    hKc.of_isClosed_subset (hdetc.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic)
      inter_subset_left
  have hSpos : ∀ q ∈ S, 0 < G q := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, hle⟩
    simp only [mem_preimage, mem_Iic] at hle hs hy
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      subst h
      norm_num [mix, ContinuousLinearMap.det] at hle
    have hs1 : s < 1 := by
      refine lt_of_le_of_ne hs.2 fun h => ?_
      subst h
      have : mix φ 1 y = fderiv ℝ φ y := by ext v; simp [mix]
      rw [this] at hle
      linarith [hdet y (hfrU hy)]
    have hηy : 0 < η y := by
      refine lt_of_le_of_ne (hηnn y) fun h => ?_
      have h1 := hη0 y hy h.symm
      have h2 : mix φ s y = ContinuousLinearMap.id ℝ ℂ := by
        ext v
        simp [mix, h1]
        ring
      simp [h2, ContinuousLinearMap.det] at hle
      linarith
    obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · obtain ⟨i', rfl⟩ := Finite.injective_iff_surjective.1 Q.next_injective i
      rw [← Q.pt_hi] at hle
      linarith [hdetcorner i' s hs]
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · linarith [hdetcorner i s hs]
    exact mul_pos (mul_pos (mul_pos hs0 (by linarith)) hηy) (hgain i t ⟨h1, h2⟩ s hs)
  have hGdef : ∀ s y, G (s, y) =
      s * (1 - s) * η y * rankOneGain (mix φ s y) (fderiv ℝ Q.defining y) y := fun _ _ => rfl
  have hSmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, (s, y) ∉ S →
      0 < (mix φ s y).det := fun s hs y hy h => not_le.1 fun hle => h ⟨⟨hs, hy⟩, hle⟩
  have hSK : S ⊆ K := inter_subset_left
  clear_value G S
  obtain ⟨C, hC, hCpos⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, 0 < (mix φ s y).det + C * G (s, y) := by
    rcases S.eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, fun s hs y hy => ?_⟩
      simpa using hSmem s hs y hy (by simp [he])
    · obtain ⟨q₁, hq₁, hmin₁⟩ := hS.exists_isMinOn hne (hGc.mono hSK)
      obtain ⟨q₂, hq₂, hmin₂⟩ := hS.exists_isMinOn hne (hdetc.mono hSK)
      have hγ := hSpos q₁ hq₁
      have hC0 : 0 ≤ (|(mix φ q₂.1 q₂.2).det| + 1) / G q₁ :=
        div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) hγ.le
      refine ⟨_, hC0, fun s hs y hy => ?_⟩
      by_cases hsy : (s, y) ∈ S
      · have h1 := (isMinOn_iff.1 hmin₁) (s, y) hsy
        have h2 := (isMinOn_iff.1 hmin₂) (s, y) hsy
        simp only at h2
        have h3 := mul_le_mul_of_nonneg_left h1 hC0
        rw [div_mul_cancel₀ _ hγ.ne'] at h3
        linarith [neg_abs_le (mix φ q₂.1 q₂.2).det]
      · have := hSmem s hs y hy hsy
        linarith [mul_nonneg hC0 (hGnn s hs y hy)]
  exact ⟨C, hC, fun s hs y hy => hGdef s y ▸ hCpos s hs y hy⟩

include hU hfrU hφ hinj hdet hfr ha hb in
/-- The isotopy near the frontier. -/
theorem exists_frontier_family {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηnn : ∀ y, 0 ≤ η y)
    (hη0 : ∀ y ∈ frontier Q.carrier, η y = 0 → fderiv ℝ φ y = ContinuousLinearMap.id ℝ ℂ)
    {r₀ : ℝ} (hr₀ : ∀ i, ∀ t ∈ Icc (Q.lo i) (Q.hi i), r₀ < Q.height i t) :
    ∃ f : ℝ → ℂ → ℂ, ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ U) ∧ (∀ y, f 0 y = y) ∧
      (∀ y, f 1 y = φ y) ∧
      (∀ s, ∀ y ∈ frontier Q.carrier, f s y = (1 - s) • y + s • φ y) ∧
      (∀ s y, η y = 0 → f s y = (1 - s) • y + s • φ y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (frontier Q.carrier)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, Bijective (fderiv ℝ (f s) y)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, r₀ < ‖f s y‖ := by
  choose u u' humono hulo huhi hu using
    Q.exists_param hU hfrU hφ hinj hdet hfr ha hb
  have hD := Q.contDiff_defining
  obtain ⟨C, -, hCpos⟩ :=
    Q.exists_gain_constant hU hfrU hφ hinj hdet hfr ha hb hη.continuous hηnn hη0
  let f : ℝ → ℂ → ℂ := fun s y =>
    (1 - s) • y + s • φ y + (C * (s * (1 - s)) * (η y * Q.defining y)) • y
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ U) := by
    have hφ' : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => φ q.2) (univ ×ˢ U) :=
      hφ.comp contDiff_snd.contDiffOn fun q hq => hq.2
    exact ((((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul hφ')).add
      ((((contDiff_const.mul (contDiff_fst.mul (contDiff_const.sub contDiff_fst))).mul
        ((hη.comp contDiff_snd).mul (hD.comp contDiff_snd))).smul contDiff_snd).contDiffOn))
  have hffr : ∀ s, ∀ y ∈ frontier Q.carrier, f s y = (1 - s) • y + s • φ y := fun s y hy => by
    simp [f, Q.defining_of_mem_frontier hy]
  have hfderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier,
      Bijective (fderiv ℝ (f s) y) := by
    intro s hs y hy
    have hφd : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hfrU hy))).hasFDerivAt
    have hfd' : HasFDerivAt (f s) (mix φ s y +
        (C * (s * (1 - s)) * η y) • (fderiv ℝ Q.defining y).smulRight y) y := by
      have h1 : HasFDerivAt (fun z => (1 - s) • z + s • φ z) (mix φ s y) y :=
        ((hasFDerivAt_id y).const_smul (1 - s)).add (hφd.const_smul s)
      have h2 := (((hη.differentiable (by simp) y).hasFDerivAt.mul
        (hD.differentiable (by simp) y).hasFDerivAt).const_mul (C * (s * (1 - s)))).smul
          (hasFDerivAt_id y)
      refine (h1.add h2).congr_fderiv ?_
      ext v
      simp [Q.defining_of_mem_frontier hy, smul_smul, mul_assoc]
    rw [hfd'.fderiv]
    refine bijective_of_det_ne_zero_complex (ne_of_gt ?_)
    rw [det_add_smulRight]
    calc (0 : ℝ) < (mix φ s y).det + C * (s * (1 - s) * η y *
          rankOneGain (mix φ s y) (fderiv ℝ Q.defining y) y) := hCpos s hs y hy
      _ = _ := by ring
  have hfacross : ∀ i, ∀ t ∈ Icc (Q.lo i) (Q.hi i), ∀ s : ℝ,
      Q.across i (f s (Q.pt i t)) = (1 - s) * Q.height i t + s * Q.height i (u i t) :=
    fun i t ht s => by
      rw [hffr s _ (Q.pt_mem_frontier i ht), (hu i t ht).2.1, map_add, map_smul, map_smul,
        across_pt, across_pt, smul_eq_mul, smul_eq_mul]
  have hfinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (frontier Q.carrier) := by
    intro s hs y hy z hz h
    obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
    by_cases hzi : z ∈ Q.cap i
    · obtain ⟨r, hr, rfl⟩ := hzi
      have he := congrArg (Q.along i) h
      rw [hffr s _ hy, hffr s _ hz, (hu i t ht).2.1, (hu i r hr).2.1] at he
      simp only [map_add, map_smul, along_pt, smul_eq_mul] at he
      congr 1
      rcases lt_trichotomy t r with hlt | heq | hgt
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · simpa using he
        · nlinarith [mul_pos h0 (sub_pos.2 (humono i ht hr hlt)),
            mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hlt).le]
      · exact heq
      · rcases eq_or_lt_of_le hs.1 with rfl | h0
        · simpa using he
        · nlinarith [mul_pos h0 (sub_pos.2 (humono i hr ht hgt)),
            mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hgt).le]
    · exfalso
      have hφz : φ z ∉ Q.cap i := by
        rintro ⟨w, hw, hwe⟩
        obtain ⟨r, hr, hre⟩ : w ∈ u i '' Icc (Q.lo i) (Q.hi i) := by
          have hc : ContinuousOn (u i) (Icc (Q.lo i) (Q.hi i)) :=
            ContinuousOn.congr
              ((Q.along i).continuous.comp_continuousOn fun r hr =>
                (Q.hasDerivWithinAt_comp_pt hU hfrU hφ i hr).continuousWithinAt)
              fun r hr => by simp [(hu i r hr).2.1]
          have := intermediate_value_Icc (Q.lo_lt_hi i).le hc
          rw [hulo, huhi] at this
          exact this hw
        refine hzi ⟨r, hr, hinj (hfrU (Q.pt_mem_frontier i hr)) (hfrU hz) ?_⟩
        rw [(hu i r hr).2.1, hre, hwe]
      have he := congrArg (Q.across i) h
      rw [hfacross i t ht, hffr s z hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
      have h1 : Q.across i z < Q.height i t := Q.separated i z hz hzi t ht
      have h2 : Q.across i (φ z) < Q.height i (u i t) :=
        Q.separated i _ (hfr hz) hφz _ (hu i t ht).1
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · linarith
      · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h1).le]
  refine ⟨f, hf, fun y => ?_, fun y => ?_, hffr, fun s y h => ?_, hfinj, hfderiv, ?_⟩
  · simp [f]
  · simp [f]
  · simp [f, h]
  intro s hs y hy
  obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
  have h1 : |Q.across i (f s (Q.pt i t))| ≤ ‖f s (Q.pt i t)‖ := by
    refine (abs_re_le_norm _).trans_eq ?_
    simp [Q.norm_dir]
  rw [hfacross i t ht] at h1
  have h3 := hr₀ i t ht
  have h4 := hr₀ i _ (hu i t ht).1
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
    linarith [le_abs_self (Q.height i t)]
  · nlinarith [le_abs_self ((1 - s) * Q.height i t + s * Q.height i (u i t)),
      mul_pos h0 (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h3).le]

end

/-- **Straightening.**  See the module documentation. -/
theorem exists_supportedFamily_straighten (hU : IsOpen U) {H : Set ℂ} (hH : IsClosed H)
    {r₀ : ℝ} (hHr : H ⊆ closedBall 0 r₀) (hr₀ : ∀ i, ∀ t ∈ Icc (Q.lo i) (Q.hi i), r₀ < Q.height i t)
    (hφ : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U) (hdet : ∀ y ∈ U, 0 < (fderiv ℝ φ y).det)
    (hQU : Q.carrier \ H ⊆ U) (hfr : MapsTo φ (frontier Q.carrier) (frontier Q.carrier))
    (hint : φ '' (interior Q.carrier \ H) = interior Q.carrier \ H) {i₀ : Fin n}
    (ha : φ (Q.pt i₀ (Q.lo i₀)) = Q.pt i₀ (Q.lo i₀))
    (hb : φ (Q.pt i₀ (Q.hi i₀)) = Q.pt i₀ (Q.hi i₀))
    {Z : Set ℂ} (hZ : IsOpen Z) (hZid : ∀ y ∈ Z, φ y = y)
    {P : Set ℂ} (hP : IsCompact P) (hPQ : P ⊆ Q.carrier) (hPZ : P ∩ frontier Q.carrier ⊆ Z)
    {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hbc : b < c) (hHb : ∀ y ∈ H, gauge Q.carrier y ≤ b)
    (hPc : ∀ y ∈ P, c ≤ gauge Q.carrier y) :
    ∃ X : ℝ → ℂ → ℂ, IsSupportedFamily (interior Q.carrier \ H) X ∧
      ∀ᶠ y in 𝓝ˢ P, X 1 y = φ y := by
  have hHfr : ∀ y ∈ frontier Q.carrier, y ∉ H := fun y hy hyH => by
    obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
    have h1 : |Q.height i t| ≤ ‖Q.pt i t‖ := by
      rw [← Q.across_pt i t]
      refine (abs_re_le_norm _).trans_eq ?_
      simp [Q.norm_dir, pt]
    have h2 := mem_closedBall_zero_iff.1 (hHr hyH)
    linarith [hr₀ i t ht, le_abs_self (Q.height i t)]
  have hfrU : frontier Q.carrier ⊆ U := fun y hy =>
    hQU ⟨Q.isCompact.isClosed.frontier_subset hy, hHfr y hy⟩
  have hsubU : interior Q.carrier \ H ⊆ U := (sdiff_subset_sdiff_left interior_subset).trans hQU
  have hOopen : IsOpen (interior Q.carrier \ H) := isOpen_interior.sdiff hH
  -- the weight of the correction
  obtain ⟨L, hL, hPL, hLZ⟩ :=
    exists_compact_between (hP.inter_right isClosed_frontier) hZ hPZ
  obtain ⟨η, hηsupp, hη, hηr⟩ := hL.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hη0 : ∀ y ∈ L, η y = 0 := fun y hy => by
    by_contra hne
    have hy' : y ∈ η.support := hne
    rw [hηsupp] at hy'
    exact hy' hy
  have hηnn : ∀ y, 0 ≤ η y := fun y => (hηr (mem_range_self y)).1
  obtain ⟨f, hf, hf0, hf1, hffr, hfη, hfinj, hfderiv, hfnorm⟩ :=
    Q.exists_frontier_family hU hfrU hφ hinj hdet hfr ha hb hη hηnn (fun y _ h => by
      have hyL : y ∈ L := by
        by_contra hne
        have hy' : y ∈ η.support := by rw [hηsupp]; exact hne
        exact hy' h
      have he : φ =ᶠ[𝓝 y] id := eventually_of_mem (hZ.mem_nhds (hLZ hyL)) hZid
      rw [he.fderiv_eq, fderiv_id]) hr₀
  have hfO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ frontier Q.carrier, f s y ∈ Hᶜ ∨ y ∈ (∅ : Set ℂ) :=
    fun s hs y hy => Or.inl fun hyH =>
      absurd (mem_closedBall_zero_iff.1 (hHr hyH)) (not_le.2 (hfnorm s hs y hy))
  obtain ⟨Θ, τ, hΘ, -, -, hτ0, hτ1, hτr, hΘev⟩ := exists_supportedFamily_extending
    Q.isCompact_frontier hU hfrU hf (fun y _ => hf0 y) hH.isOpen_compl isOpen_empty
    (fun s y hy => absurd hy.1 (notMem_empty y)) hfinj hfderiv hfO
  obtain ⟨N₀, hN₀, hfrN₀, hΘN⟩ := eventually_nhdsSet_iff_exists.1 hΘev
  -- the family keeps the interior of the domain
  have hΘint : ∀ t, MapsTo (Θ t) (interior Q.carrier) (interior Q.carrier) := fun t => by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    let e : ℂ ≃ₜ ℂ :=
      { toFun := Θ t
        invFun := Θ' t
        left_inv := fun x => (hinv t x).1
        right_inv := fun x => (hinv t x).2
        continuous_toFun := (hΘ.contDiff t).continuous
        continuous_invFun := (hΘ'.contDiff t).continuous }
    refine Q.mapsTo_interior e ?_
    rintro _ ⟨y, hy, rfl⟩
    change Θ t y ∈ Q.carrier
    rw [hΘN y (hfrN₀ hy) t, hffr _ y hy]
    exact Q.convex (Q.isCompact.isClosed.frontier_subset hy)
      (Q.isCompact.isClosed.frontier_subset (hfr hy)) (by linarith [(hτr t).2]) (hτr t).1 (by ring)
  -- push `P` into the range where the family is known
  obtain ⟨T, hT, hTP⟩ := exists_supportedFamily_radialPush Q.isCompact Q.convex Q.zero_mem
    (hN₀.inter hU) (subset_inter hfrN₀ hfrU) hPQ hb0 hb1 hbc hPc
  have hTO : IsSupportedFamily (interior Q.carrier \ H) T := hT.mono fun y hy =>
    ⟨hy.1, fun hyH => absurd (hHb y hyH) (not_le.2 hy.2)⟩
  have hPO : ∀ y ∈ P, y ∈ interior Q.carrier → y ∈ interior Q.carrier \ H := fun y hy hyi =>
    ⟨hyi, fun hyH => by linarith [hHb y hyH, hPc y hy]⟩
  have hfront : ∀ y ∈ P, y ∉ interior Q.carrier → y ∈ frontier Q.carrier ∧ y ∈ interior L :=
    fun y hy hyi => by
      have : y ∈ frontier Q.carrier := ⟨subset_closure (hPQ hy), hyi⟩
      exact ⟨this, hPL ⟨hy, this⟩⟩
  let V : Set ℂ := interior L ∩ (N₀ ∩ U)
  have hV : IsOpen V := isOpen_interior.inter (hN₀.inter hU)
  have hVfix : ∀ t, ∀ y ∈ V, Θ t y = y := fun t y hy => by
    rw [hΘN y hy.2.1 t]
    rw [hfη _ y (hη0 y (interior_subset hy.1)), hZid y (hLZ (interior_subset hy.1)), ← add_smul,
      sub_add_cancel, one_smul]
  have hKP : IsCompact (T 1 '' P) := hP.image (hT.contDiff 1).continuous
  obtain ⟨Θ₁, τ₁, hΘ₁, -, -, -, hτ₁, -, hΘ₁ev⟩ := exists_supportedFamily_extending hKP isOpen_univ
    (subset_univ _) hΘ.1.contDiffOn (fun y _ => hΘ.2.1 y) hOopen hV
    (fun s y hy => hVfix s y hy.1) (fun s _ => (hΘ.bijective s).1.injOn)
    (fun s _ y _ => hΘ.bijective_fderiv s y) (by
      rintro s - _ ⟨x, hx, rfl⟩
      by_cases hxi : x ∈ interior Q.carrier
      · have h1 := hTO.mapsTo 1 (hPO x hx hxi)
        exact Or.inl ⟨hΘint s h1.1, hΘ.mapsTo s (show T 1 x ∈ Hᶜ from h1.2)⟩
      · obtain ⟨h1, h2⟩ := hfront x hx hxi
        refine Or.inr ?_
        rw [hT.eq_of_notMem 1 fun h => hxi h.1]
        exact ⟨h2, hfrN₀ h1, hfrU h1⟩)
  obtain ⟨T', hT', hTinv⟩ := hTO.exists_inverse
  obtain ⟨R, hR, hRφ⟩ := hT'.exists_conj hOopen (hφ.mono hsubU) (hinj.mono hsubU)
    fun x hx => bijective_of_det_ne_zero_complex (hdet x (hsubU hx)).ne'
  rw [hint] at hR
  refine ⟨fun t y => R t (Θ₁ t (T t y)), hR.comp (hΘ₁.comp hTO), ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  by_cases hxi : x ∈ interior Q.carrier
  · have hmemK : T 1 x ∈ T 1 '' P := mem_image_of_mem _ hx
    have e1 : ∀ᶠ y in 𝓝 x, Θ₁ 1 (T 1 y) = Θ (τ₁ 1) (T 1 y) := by
      filter_upwards [(hT.contDiff 1).continuous.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 hΘ₁ev _ hmemK)] with y hy using hy 1
    have e2 : ∀ᶠ y in 𝓝 x, T 1 y ∈ N₀ :=
      (hT.contDiff 1).continuous.continuousAt.preimage_mem_nhds
        (hN₀.mem_nhds (hTP hmemK).1.1)
    have e3 : ∀ᶠ y in 𝓝 x, y ∈ interior Q.carrier \ H := hOopen.mem_nhds (hPO x hx hxi)
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    rw [h1, hτ₁, hΘN _ h2 1, hτ1]
    rw [hf1]
    rw [hRφ 1 _ (hTO.mapsTo 1 h3), (hTinv 1 y).1]
  · obtain ⟨h1, h2⟩ := hfront x hx hxi
    obtain ⟨-, -, -, C', hC', hC'O, hid⟩ := hR.comp (hΘ₁.comp hTO)
    have e1 : ∀ᶠ y in 𝓝 x, y ∈ C'ᶜ :=
      hC'.isClosed.isOpen_compl.mem_nhds fun h => hxi (hC'O h).1
    filter_upwards [e1, hZ.mem_nhds (hLZ (interior_subset h2))] with y hy1 hy2
    show R 1 (Θ₁ 1 (T 1 y)) = φ y
    rw [hZid y hy2]
    exact hid 1 y hy1

end CapDomain

end Manifold
