import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Other.Proofs.Lemmas.Manifold.TwistedStrand

/-!
# Exchanges about the circle with any framing

What is kept along families of frame maps only depends on the knot on the axis and the linking of
the field with it. A full twist of a strand through the disc adds `±1` to its framing number, so
exchanges about the round circle are trivial whatever its framing.

## Main results

* `Canon.IsFamilyInvariant.iff_of_isotopy`
* `Canon.hasTrivialExchanges_of_axis_circle`: exchanges about the round circle are trivial,
  whatever its framing
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology
open Canon.GaussIntegral Canon.SurgeryExamples

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Framings of a closed curve with equal linking of the shifts are homotopic. -/
theorem areFramingsHomotopic_of_hasPushOffLinking {c v w : ℝ → E} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c 1) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k) (hv : IsFraming c v) (hw : IsFraming c w)
    {k : ℤ} (hvk : HasPushOffLinking c v k) (hwk : HasPushOffLinking c w k) :
    AreFramingsHomotopic c v w := by
  let M : Link :=
    { numComponents := 1
      curve := fun _ => c
      smooth := fun _ => hc
      periodic := fun _ => hp
      deriv_ne_zero := fun _ => hd
      eq_imp := fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩ }
  have hnum : ∀ (u : ℝ → E) (hu : IsFraming c u), HasPushOffLinking c u k →
      (⟨M, fun _ => u, fun _ => hu⟩ : SpatialFramedLink).framingNumber (0 : Fin 1) = k :=
    fun u hu h => SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking
      (⟨M, fun _ => u, fun _ => hu⟩ : SpatialFramedLink) (0 : Fin 1) h
  exact SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := M) (v := fun _ => v)
    (w := fun _ => w) (fun _ => hv) (fun _ => hw) (0 : Fin 1)
    ((hnum v hv hvk).trans (hnum w hw hwk).symm)

/-- An isotopy moves what is kept along families from coordinates to coordinates with the same
linking of the field. -/
theorem IsFamilyInvariant.iff_of_isotopy {Φ : (ℝ → ℂ → E) → Prop} (hΦ : IsFamilyInvariant Φ)
    {G H : ℝ → ℂ → E} (hG : IsFrameMap G) (hH : IsFrameMap H) (ψ : AmbientIsotopy)
    (hax : ∀ x, ψ.toFun 1 (G x 0) = H x 0) {k : ℤ}
    (hGk : HasPushOffLinking (fun x => G x 0) (frameField G) k)
    (hHk : HasPushOffLinking (fun x => H x 0) (frameField H) k) : Φ G ↔ Φ H := by
  have hsm : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => ψ.toFun y.1 (G y.2.1 y.2.2) :=
    ψ.smooth.comp (contDiff_fst.prodMk (hG.contDiff.comp contDiff_snd))
  have h1 := hΦ (fun u x w => ψ.toFun u (G x w)) hsm fun u _ => hG.isotopy_comp ψ u
  simp only [ψ.map_zero] at h1
  set G₁ : ℝ → ℂ → E := fun x w => ψ.toFun 1 (G x w)
  have hG₁ : IsFrameMap G₁ := hG.isotopy_comp ψ 1
  have h₁k : HasPushOffLinking (fun x => G₁ x 0) (frameField G₁) k :=
    hasPushOffLinking_of_frameFamily hsm (fun u => hG.isotopy_comp ψ u)
      (by simpa [ψ.map_zero] using hGk)
  have e : (fun x => G₁ x 0) = fun x => H x 0 := funext hax
  have hhom := areFramingsHomotopic_of_hasPushOffLinking hH.contDiff_axis hH.periodic_axis
    hH.deriv_axis_ne_zero hH.injective_axis (e ▸ hG₁.isFraming_frameField)
    hH.isFraming_frameField (e ▸ h₁k) hHk
  rw [h1, hG₁.iff_linFrame hΦ, hH.iff_linFrame hΦ, e]
  refine IsFamilyInvariant.linFrame_iff hΦ hH.contDiff_axis hH.periodic_axis hH.deriv_axis_ne_zero
    hH.injective_axis (hG₁.contDiff_fderiv_apply _) (hG₁.periodic_fderiv_apply _)
    (hH.contDiff_fderiv_apply _) (hH.periodic_fderiv_apply _) (fun x => ?_) (fun x => ?_) hhom
  · rw [← e, hG₁.deriv_axis]
    exact hG₁.triple_pos x
  · rw [hH.deriv_axis]
    exact hH.triple_pos x

/-- Coordinates with the plane turned `k` times on the way round. -/
def turnedCoords (k : ℤ) (G : ℝ → ℂ → E) (x : ℝ) (w : ℂ) : E := G x (planeSpin k x * w)

/-- Turned coordinates are a frame map. -/
theorem IsFrameMap.turnedCoords {G : ℝ → ℂ → E} (hG : IsFrameMap G) (k : ℤ) :
    IsFrameMap (turnedCoords k G) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, planeSpin k p.1 * p.2) :=
    contDiff_fst.prodMk ((contDiff_planeSpin.comp contDiff_fst).mul contDiff_snd)
  refine ⟨hG.contDiff.comp hs, fun x w => ?_, fun x x' e => hG.injective_axis x x' ?_, fun x => ?_⟩
  · have := planeSpin_add_int (m := k) x 1
    simp only [Canon.turnedCoords, Int.cast_one] at this ⊢
    rw [this, hG.periodic]
  · simpa [Canon.turnedCoords] using e
  · set D := fderiv ℝ (uncurry G) (x, 0)
    have hline : ∀ v : ℝ × ℂ, fderiv ℝ (uncurry (Canon.turnedCoords k G)) (x, 0) v =
        D (v.1, planeSpin k x * v.2) := fun v => by
      have hl : HasDerivAt (fun r : ℝ => (x + r * v.1, r • v.2)) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x).prodMk
          ((hasDerivAt_id (0 : ℝ)).smul_const v.2)
      have hq := ((contDiff_planeSpin (m := k)).differentiable (by simp) x).hasDerivAt
      have hr : HasDerivAt (fun r : ℝ => (x + r * v.1, planeSpin k (x + r * v.1) * r • v.2))
          (v.1, planeSpin k x * v.2) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x
        have h2 := (hq.scomp_of_eq (0 : ℝ) h1 (by simp)).mul ((hasDerivAt_id
            (0 : ℝ)).smul_const v.2)
        simpa using (by simpa using h1 : HasDerivAt (fun r : ℝ => x + r * v.1) v.1 0).prodMk h2
      exact (((hG.contDiff.comp hs).differentiable (by simp) (x, 0)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique
          ((hG.contDiff.differentiable (by simp) (x, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
            (0 : ℝ) hr (by simp))
    have hv : ∀ ζ : ℂ, D (0, ζ) = ζ.re • D (0, 1) + ζ.im • D (0, Complex.I) := fun ζ => by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg D (Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
    have hlin : ∀ (a b : ℂ) (T A B : E), triple T (a.re • A + a.im • B) (b.re • A + b.im • B) =
        (a.re * b.im - a.im * b.re) * triple T A B := fun a b T A B => by
      simp [triple_def]
      ring
    simp only [hline, mul_zero, mul_one, hv (planeSpin k x), hv (planeSpin k x * Complex.I), hlin]
    refine mul_pos ?_ (hG.triple_pos x)
    simp
    nlinarith [sin_sq_add_cos_sq (2 * π * (k * x))]

lemma planeSpin_mul (k l : ℤ) (x : ℝ) : planeSpin k x * planeSpin l x = planeSpin (k + l) x := by
  simp only [planeSpin, ← Complex.exp_add, ← add_mul]
  push_cast
  ring_nf

lemma turnedCoords_circleTubeCoords (a b : ℝ) (k m : ℤ) :
    turnedCoords k (circleTubeCoords a b m) = circleTubeCoords a b (m + k) :=
  funext fun x => funext fun w => by
    simp only [turnedCoords, circleTubeCoords, ← mul_assoc, planeSpin_mul]

/-- A family invariant read in turned coordinates is one. -/
theorem IsFamilyInvariant.turnedCoords {Φ : (ℝ → ℂ → E) → Prop} (hΦ : IsFamilyInvariant Φ)
    (k : ℤ) : IsFamilyInvariant fun G => Φ (turnedCoords k G) := fun G hG hGf =>
  hΦ (fun u => Canon.turnedCoords k (G u))
    (hG.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((contDiff_planeSpin.comp contDiff_snd.fst).mul contDiff_snd.snd))))
    fun u hu => (hGf u hu).turnedCoords k

/-- Stretched sideways and turned by a constant angle, the turned field keeps its linking. -/
theorem IsShadowImmersed.hasPushOffLinking_normalField {γ : ℝ → E} (hγ : IsShadowImmersed γ)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) {k K : ℤ} {a φ : ℝ} (ha : 0 < a)
    (h : HasPushOffLinking γ (turnedField γ fun t => k * (2 * π) * t) K) :
    HasPushOffLinking γ (normalField γ (fun t => a * cos (k * (2 * π) * t + φ))
      fun t => sin (k * (2 * π) * t + φ)) K := by
  set σ := Real.smoothTransition
  set θ : ℝ → ℝ → ℝ := fun u t => k * (2 * π) * t + σ u * φ
  set b : ℝ → ℝ → ℝ := fun u t => (1 - σ u + σ u * a) * cos (θ u t)
  set c : ℝ → ℝ → ℝ := fun u t => sin (θ u t)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := smoothTransition.contDiff.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.1 p.2 :=
    (contDiff_const.mul contDiff_snd).add (hσ.mul contDiff_const)
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2 :=
    ((contDiff_const.sub hσ).add (hσ.mul contDiff_const)).mul hθ.cos
  have hper : ∀ u t, θ u (t + 1) = θ u t + k * (2 * π) := fun u t => by simp only [θ]; ring
  have hpos : ∀ u, 0 < 1 - σ u + σ u * a := fun u => by
    rcases (show σ u ≤ 1 from smoothTransition.le_one u).eq_or_lt with h1 | h1
    · rw [h1]; simpa using ha
    · nlinarith [show 0 ≤ σ u from smoothTransition.nonneg u]
  have hfr : ∀ u, IsFraming γ (normalField γ (b u) (c u)) := fun u => by
    refine hγ.isFraming_normalField
      (ContDiff.comp (g := fun p : ℝ × ℝ => b p.1 p.2) (f := fun t : ℝ => (u, t)) hb
        (contDiff_const.prodMk contDiff_id))
      (ContDiff.comp (g := fun p : ℝ × ℝ => c p.1 p.2) (f := fun t : ℝ => (u, t)) hθ.sin
        (contDiff_const.prodMk contDiff_id))
      (fun t => by simp only [b, hper, cos_add_int_mul_two_pi])
      (fun t => by simp only [c, hper, sin_add_int_mul_two_pi]) fun t => ?_
    by_contra h
    push Not at h
    simp only [b, c, mul_eq_zero, (hpos u).ne', false_or] at h
    simpa [h.1, h.2] using sin_sq_add_cos_sq (θ u t)
  have e0 : normalField γ (b 0) (c 0) = turnedField γ fun t => k * (2 * π) * t := by
    funext t; simp [turnedField, normalField, b, c, θ, σ]
  have e1 : normalField γ (b 1) (c 1) = normalField γ (fun t => a * cos (k * (2 * π) * t + φ))
      fun t => sin (k * (2 * π) * t + φ) := by
    funext t; simp [normalField, b, c, θ, σ]
  rw [← e1]
  exact HasPushOffLinking.of_family (Γ := fun _ => γ) (W := fun u => normalField γ (b u) (c u))
    (hγ.smooth.comp contDiff_snd) (hγ.contDiff_normalField (b := fun p => b p.1 p.2)
      (c := fun p => c p.1 p.2) hb hθ.sin) (fun _ => hγ.periodic) (fun _ => hinj)
    (fun _ t e => by simpa [e] using hγ.sq_pos t) hfr (e0 ▸ h)

/-- The field of the coordinates turned `m` times links the circle `m` times. -/
theorem hasPushOffLinking_circleTubeCoords_one (m : ℤ) :
    HasPushOffLinking HopfPair.horizontalCircle (frameField (circleTubeCoords 1 1 m)) m := by
  set c := HopfPair.horizontalCircle
  have hs : ContDiff ℝ ∞ c :=
    contDiff_euclidean.2 fun j => by fin_cases j <;> simp [c,
        HopfPair.horizontalCircle] <;> fun_prop
  have hF := isFrameMap_circleTubeCoords (a := 1) (b := 1) (m := m) one_pos one_pos
  have hinj : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k := fun s t e => hF.injective_axis s t (by
    simpa only [circleTubeCoords_axis] using e)
  have himm : IsShadowImmersed c := by
    refine ⟨hs, HopfPair.periodic_horizontalCircle, fun t => ?_⟩
    rw [HopfPair.deriv_horizontalCircle]
    simp
    nlinarith [sin_sq_add_cos_sq (2 * π * t), pi_pos, mul_pos pi_pos pi_pos]
  obtain ⟨K, hK⟩ := himm.exists_hasPushOffLinking_turned hinj (t₀ := 0) fun s e0 e1 =>
    hinj 0 s <| by
      ext j; fin_cases j
      exacts [e0.symm, e1.symm, by simp [c, HopfPair.horizontalCircle]]
  have hfield : ∀ k : ℤ, frameField (circleTubeCoords 1 1 k) =
      normalField c (fun t => 1 / (2 * π) * cos (k * (2 * π) * t + π))
        fun t => sin (k * (2 * π) * t + π) := fun k => by
    funext t
    rw [frameField_circleTubeCoords]
    ext j
    fin_cases j <;>
      simp [normalField, blackboardField, c, HopfPair.deriv_horizontalCircle,
        show (k : ℝ) * (2 * π) * t = 2 * π * (k * t) by ring] <;>
      field_simp
  have key : ∀ k : ℤ, HasPushOffLinking c (frameField (circleTubeCoords 1 1 k)) (K + k) :=
    fun k => hfield k ▸ himm.hasPushOffLinking_normalField hinj (by positivity) (hK k)
  have hb : HasPushOffLinking c (frameField (circleTubeCoords 1 1 1)) 1 := by
    rw [frameField_circleTubeCoords_one]
    have h := CircleFraming.plusUnknot.hasPushOffLinking_framingNumber
      (⟨0, Nat.one_pos⟩ : Fin CircleFraming.plusUnknot.numComponents)
    rw [CircleFraming.framingNumber_plusUnknot] at h
    have ec : CircleFraming.plusUnknot.curve ⟨0, Nat.one_pos⟩ = c :=
      CircleFraming.curve_unlink_one _
    rwa [ec] at h
  obtain ⟨ε, e1, e2⟩ := ((key 1).and hb).exists
  have hK0 : K + 1 = 1 := Int.cast_injective (e1.symm.trans e2)
  have := key m
  rwa [show K + m = m by omega] at this

/-- Positive linear coordinates along the strand, the real unit going to its normal. -/
def strandCoords : ℝ → ℂ → E :=
  linFrame strand (fun _ => ey) fun t => !₂[-cos (2 * π * t), 0, sin (2 * π * t)]

lemma contDiff_strandBinormal :
    ContDiff ℝ ∞ fun t : ℝ => (!₂[-cos (2 * π * t), 0, sin (2 * π * t)] : E) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop

lemma strandCoords_axis (x : ℝ) : strandCoords x 0 = strand x := by simp [strandCoords, linFrame]

lemma isFrameMap_strandCoords : IsFrameMap strandCoords := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_circle_strand
  refine isFrameMap_linFrame contDiff_strand contDiff_const contDiff_strandBinormal strand_periodic
    (fun _ => rfl) (fun t => by simp [mul_add]) (fun x x' h => ?_) fun t => ?_
  · rw [← hψ, ← hψ] at h
    exact (isFrameMap_circleTubeCoords (a := 1) (b := 1) (m := 0) one_pos one_pos).injective_axis
      x x' (by simpa only [circleTubeCoords_axis] using ψ.injective_at 1 h)
  · rw [deriv_strand]
    simp [triple_def, ey]
    nlinarith [sin_sq_add_cos_sq (2 * π * t), pi_pos]

lemma frameField_strandCoords : frameField strandCoords = fun _ => ey := funext fun x => by
  rw [frameField, strandCoords, (hasFDerivAt_linFrame contDiff_strand contDiff_const
    contDiff_strandBinormal x).fderiv]
  simp

/-- A full twist in either direction moves the strand by an ambient isotopy. -/
lemma exists_isotopy_strand_fullTwist {m : ℤ} (hm : m = 1 ∨ m = -1) :
    ∃ ψ : AmbientIsotopy, ∀ t, ψ.toFun 1 (strand t) = fullTwist m (strand t) := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_strand_fullTwist
  rcases hm with rfl | rfl
  · exact ⟨ψ, hψ⟩
  have hs : ∀ t, Link.zReflection (strand t) = strand (-t) := fun t => by
    ext j; fin_cases j <;> simp [Link.zReflection, strand]
  exact ⟨ψ.mirror, fun t => by
    rw [fullTwist_neg_one]
    show Link.zReflection (ψ.toFun 1 (Link.zReflection (strand t))) = _
    rw [hs, hψ]⟩

/-- The field of twisted coordinates is the twisted field. -/
lemma frameField_twistTube {k : ℤ} {ρ : ℝ} (hρ : 0 < ρ) {G : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hoff : ∀ x w, ‖w‖ < ρ → G x w ∉ twistWall) :
    frameField (twistTube k ρ G) = fun x => fderiv ℝ (fullTwist k) (G x 0) (frameField G x) :=
  funext fun x => by
    have hev : uncurry (twistTube k ρ G) =ᶠ[𝓝 (x, (0 : ℂ))] fullTwist k ∘ uncurry G := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((x, (0 : ℂ)) : ℝ × ℂ).2‖ < ρ / 2 by simpa using half_pos hρ)] with q hq
      simp [twistTube, uncurry, discCutoff_of_le hρ (show ‖q.2‖ ≤ ρ / 2 from hq.le)]
    have hx : G x 0 ∉ twistWall := hoff x 0 (by simpa using hρ)
    rw [frameField, hev.fderiv_eq, fderiv_comp ((x, (0 : ℂ)) : ℝ × ℂ)
      ((contDiffAt_fullTwist k hx).differentiableAt (by simp))
      (hG.contDiff.differentiable (by simp) (x, (0 : ℂ)))]
    rfl

/-- Exchanges in the circle coordinates turned `k` times are trivial if they are trivial with one
turn more, or one fewer. -/
theorem hasTrivialExchanges_circleTubeCoords_step {m : ℤ} (hm : m = 1 ∨ m = -1) (k : ℤ)
    (h : HasTrivialExchanges (circleTubeCoords 1 1 (m + k))) :
    HasTrivialExchanges (circleTubeCoords 1 1 k) := by
  have hS := isFrameMap_strandCoords
  have hwall : ∀ x, strandCoords x 0 ∉ twistWall := fun x => by
    rw [strandCoords_axis]; exact strand_notMem_twistWall x
  obtain ⟨ρ, δ₀, hρ, hδ₀, hdist⟩ := exists_tube_dist_wall hS hwall
  have hoff : ∀ x w, ‖w‖ < ρ → strandCoords x w ∉ twistWall := fun x w hw hc =>
    (hdist x w hw.le _ hc).not_gt (by simpa using hδ₀)
  have hT : IsFrameMap (twistTube m ρ strandCoords) := hS.twistTube hρ hoff
  have hΦ := isFamilyInvariant_hasTrivialExchanges.turnedCoords k
  have hC : ∀ j, IsFrameMap (circleTubeCoords 1 1 j) := fun j =>
    isFrameMap_circleTubeCoords one_pos one_pos
  obtain ⟨ψc, hψc⟩ := exists_ambientIsotopy_circle_strand
  obtain ⟨ψm, hψm⟩ := exists_isotopy_strand_fullTwist hm
  have hS0 : HasPushOffLinking (fun x => strandCoords x 0) (frameField strandCoords) 0 := by
    rw [funext strandCoords_axis, frameField_strandCoords]
    exact hasPushOffLinking_strand_ey
  have hTax : (fun x => twistTube m ρ strandCoords x 0) = fun x => fullTwist m
      (strand x) := funext fun x => by
    rw [twistTube, discCutoff_of_le hρ (by simpa using (half_pos hρ).le), strandCoords_axis]
  have hTm : HasPushOffLinking (fun x => twistTube m ρ strandCoords x 0)
      (frameField (twistTube m ρ strandCoords)) m := by
    simp only [hTax, frameField_twistTube hρ hS hoff, frameField_strandCoords,
      strandCoords_axis]
    rcases hm with rfl | rfl
    exacts [hasPushOffLinking_fullTwist_strand, hasPushOffLinking_fullTwist_neg_strand]
  have hnum : ∀ j, HasPushOffLinking (fun x => circleTubeCoords 1 1 j x 0)
      (frameField (circleTubeCoords 1 1 j)) j := fun j => by
    rw [funext circleTubeCoords_axis]
    exact hasPushOffLinking_circleTubeCoords_one j
  have h1 := hΦ.iff_of_isotopy hT (hC m) (ψc.trans ψm).symm (fun x => by
    rw [congrFun hTax x, circleTubeCoords_axis, ← hψm, ← hψc]
    exact (ψc.trans ψm).left_inv 1 _) hTm (hnum m)
  have h0 := hΦ.iff_of_isotopy hS (hC 0) ψc.symm (fun x => by
    rw [strandCoords_axis, circleTubeCoords_axis, ← hψc]
    exact ψc.left_inv 1 _) hS0 (hnum 0)
  simp only [turnedCoords_circleTubeCoords, zero_add] at h1 h0
  refine h0.1 (HasTrivialExchanges.of_fullTwist hm (hS.turnedCoords k)
    (fun x => by simpa [turnedCoords] using hwall x) (hT.turnedCoords k) (half_pos hρ)
    (fun x w hw => ?_) (h1.2 h))
  rw [turnedCoords, twistTube, discCutoff_of_le hρ (by simpa [norm_planeSpin] using hw.le)]
  rfl

/-- Exchanges in coordinates turned any number of times about the round circle are trivial. -/
theorem hasTrivialExchanges_circleTubeCoords_one (n : ℤ) :
    HasTrivialExchanges (circleTubeCoords 1 1 n) := by
  have hdown : ∀ j ≤ (1 : ℤ), HasTrivialExchanges (circleTubeCoords 1 1 j) := fun j hj => by
    induction j, hj using Int.leInductionDown with
    | base => exact hasTrivialExchanges_circleTubeCoords (Or.inl rfl)
    | pred i _ ih =>
      exact hasTrivialExchanges_circleTubeCoords_step (Or.inl rfl) _
        (by rwa [add_sub_cancel])
  rcases le_or_gt n 1 with hn | hn
  · exact hdown n hn
  induction n, hn.le using Int.leInduction with
  | base => exact hdown 1 le_rfl
  | succ j hj ih =>
    refine hasTrivialExchanges_circleTubeCoords_step (Or.inr rfl) _ ?_
    rw [show -1 + (j + 1) = j by ring]
    exact (hj.eq_or_lt).elim (fun e => e ▸ hdown 1 le_rfl) ih

/-- In any coordinates whose axis is the round circle exchanges are trivial. -/
theorem hasTrivialExchanges_of_axis_circle {G : ℝ → ℂ → E} (hG : IsFrameMap G)
    (hax : ∀ x, G x 0 = HopfPair.horizontalCircle x) : HasTrivialExchanges G := by
  let F : SpatialFramedLink :=
    { numComponents := 1
      curve := fun _ x => G x 0
      smooth := fun _ => hG.contDiff_axis
      periodic := fun _ => hG.periodic_axis
      deriv_ne_zero := fun _ => hG.deriv_axis_ne_zero
      eq_imp := fun i j s t h => ⟨Subsingleton.elim i j, hG.injective_axis s t h⟩
      framing := fun _ => frameField G
      isFraming := fun _ => hG.isFraming_frameField }
  obtain ⟨n, hn⟩ := F.exists_hasPushOffLinking (i := (0 : Fin 1))
  refine (isFamilyInvariant_hasTrivialExchanges.iff_of_isotopy hG
    (isFrameMap_circleTubeCoords one_pos one_pos) .refl (fun x => ?_) hn ?_).2
    (hasTrivialExchanges_circleTubeCoords_one n)
  · rw [circleTubeCoords_axis]
    exact hax x
  · rw [funext circleTubeCoords_axis]
    exact hasPushOffLinking_circleTubeCoords_one n

end Canon
