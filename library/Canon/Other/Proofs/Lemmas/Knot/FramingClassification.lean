import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Framed knots are classified by the knot and the framing number

A small circle round a knot links it once. So each turn of the blackboard field round the knot
adds one to the linking number with the shifted curve, and a framing is determined up to
homotopy by its framing number.
-/

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff Real

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {γ : ℝ → E}

/-- The field at angle `2πφ` from the blackboard field towards the vertical. -/
private abbrev turned (γ : ℝ → E) (φ : ℝ) : ℝ → E := turnedField γ fun _ => φ * (2 * π)

private lemma turned_apply (φ t : ℝ) :
    turned γ φ t 0 = -(Real.cos (φ * (2 * π)) * deriv γ t 1) ∧
    turned γ φ t 1 = Real.cos (φ * (2 * π)) * deriv γ t 0 ∧
    turned γ φ t 2 = Real.sin (φ * (2 * π)) := by
  simp [turned, turnedField, normalField, blackboardField]

namespace IsShadowImmersed

variable (hγ : IsShadowImmersed γ)
include hγ

/-- The normal line at an isolated point of the shadow meets the shadow nowhere else nearby. -/
private lemma eventually_normal_eq {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a x : ℝ, |x| ≤ ε → γ a 0 = γ t₀ 0 - x * deriv γ t₀ 1 →
      γ a 1 = γ t₀ 1 + x * deriv γ t₀ 0 → x = 0 ∧ ∃ k : ℤ, a = t₀ + k := by
  have hcd := contDiff_euclidean.1 hγ.smooth
  set p := γ t₀ with hp
  set d := deriv γ t₀ with hd
  let P : ℝ → ℝ → Prop := fun x a => γ a 0 = p 0 - x * d 1 → γ a 1 = p 1 + x * d 0 →
    x = 0 ∧ ∃ k : ℤ, a = t₀ + k
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, P x a := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    by_cases ha : ∃ k : ℤ, a = t₀ + k
    · obtain ⟨k, rfl⟩ := ha
      let f : ℝ → ℝ := fun s => γ s 0 * d 0 + γ s 1 * d 1
      have hf : ∀ s, HasDerivAt f (deriv γ s 0 * d 0 + deriv γ s 1 * d 1) s := fun s => by
        have h := (hγ.smooth.differentiable (by simp) s).hasDerivAt
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
          h).mul_const _).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt
          s h).mul_const _)
      have hdc : Continuous fun s => deriv γ s 0 * d 0 + deriv γ s 1 * d 1 := by
        have := hγ.contDiff_deriv.continuous
        fun_prop
      obtain ⟨η, hη, hpos⟩ := Metric.eventually_nhds_iff.1
        (continuousAt_const.eventually_lt hdc.continuousAt
          (show (0 : ℝ) < deriv γ t₀ 0 * d 0 + deriv γ t₀ 1 * d 1 by
            simpa [hd, sq] using hγ.sq_pos t₀))
      have hmono : StrictMonoOn f (Ioo (t₀ - η) (t₀ + η)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (fun s _ => (hf s).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Ioo] at hs
        rw [(hf s).deriv]
        exact hpos (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (Ioo_mem_nhds (a := t₀ + k - η) (b := t₀ + k + η) (by simp; linarith)
          (by simp; linarith))] with ⟨x, a⟩ ha
      intro e0 e1
      simp only at ha e0 e1
      have hper : γ (a - k) = γ a := by simpa using hγ.periodic.sub_int_mul_eq k (x := a)
      have heq : a - k = t₀ := hmono.injOn
        ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith, by linarith⟩ (by
          show γ (a - k) 0 * d 0 + γ (a - k) 1 * d 1 = p 0 * d 0 + p 1 * d 1
          rw [hper, e0, e1]; ring)
      refine ⟨?_, k, by linarith⟩
      rw [← hper, heq, ← hp] at e0 e1
      have : x * (d 0 ^ 2 + d 1 ^ 2) = 0 := by linear_combination d 1 * e0 - d 0 * e1
      exact (mul_eq_zero.1 this).resolve_right (hγ.sq_pos t₀).ne'
    · by_contra hcon
      refine ha ?_
      have hc : Continuous γ := hγ.smooth.continuous
      have hev : ¬ ∀ᶠ z : ℝ × ℝ in 𝓝 (0, a),
          γ z.2 0 ≠ p 0 - z.1 * d 1 ∨ γ z.2 1 ≠ p 1 + z.1 * d 0 := fun h =>
        hcon (h.mono fun z hz e0 e1 => absurd e1 (hz.resolve_left fun h => h e0))
      by_cases e0 : γ a 0 = p 0
      · by_cases e1 : γ a 1 = p 1
        · exact h₀ a e0 e1
        · exact absurd (((by fun_prop : Continuous fun z : ℝ × ℝ =>
            γ z.2 1 - (p 1 + z.1 * d 0)).continuousAt.eventually_ne
              (by simpa [sub_eq_zero] using e1)).mono fun z hz => .inr fun e => hz (sub_eq_zero.2 e)) hev
      · exact absurd (((by fun_prop : Continuous fun z : ℝ × ℝ =>
          γ z.2 0 - (p 0 - z.1 * d 1)).continuousAt.eventually_ne
            (by simpa [sub_eq_zero] using e0)).mono fun z hz => .inl fun e => hz (sub_eq_zero.2 e)) hev
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hall
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε a x hx e0 e1
  have hper : γ (Int.fract a) = γ a := by
    simpa [Int.self_sub_floor] using hγ.periodic.sub_int_mul_eq ⌊a⌋ (x := a)
  obtain ⟨h1, k, hk⟩ := hball (y := x) (by rw [Real.dist_eq, sub_zero]; linarith [hε.2])
    (Int.fract a) ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩ (hper ▸ e0) (hper ▸ e1)
  exact ⟨h1, k + ⌊a⌋, by push_cast; linarith [Int.fract_add_floor a]⟩

/-- A small circle round the curve links it once. -/
private lemma eventually_linkingNumber_meridian {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : AreDisjointLoops γ fun φ => γ t₀ + ε • turned γ φ t₀,
      linkingNumber h = 1 := by
  filter_upwards [hγ.eventually_normal_eq h₀, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) h
  set δ := fun φ => γ t₀ + ε • turned γ φ t₀ with hδ
  set u : ℝ := 3 / 4 with hu
  have hu2 : u * (2 * π) = π / 2 + π := by rw [hu]; ring
  have hδi : ∀ φ, δ φ 0 = γ t₀ 0 - ε * Real.cos (φ * (2 * π)) * deriv γ t₀ 1 ∧
      δ φ 1 = γ t₀ 1 + ε * Real.cos (φ * (2 * π)) * deriv γ t₀ 0 ∧
      δ φ 2 = γ t₀ 2 + ε * Real.sin (φ * (2 * π)) := fun φ => by
    obtain ⟨a0, a1, a2⟩ := turned_apply (γ := γ) φ t₀
    simp only [hδ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a0, a1, a2, and_true]
    exact ⟨by ring, by ring⟩
  have hfind : ∀ a φ, γ a 0 = δ φ 0 → γ a 1 = δ φ 1 →
      Real.cos (φ * (2 * π)) = 0 ∧ ∃ k : ℤ, a = t₀ + k := fun a φ e0 e1 => by
    obtain ⟨hx, hk⟩ := hε a (ε * Real.cos (φ * (2 * π))) (by
      rw [abs_mul, abs_of_pos hε0]
      exact mul_le_of_le_one_right hε0.le (Real.abs_cos_le_one _))
      (by rw [e0, (hδi φ).1]) (by rw [e1, (hδi φ).2.1])
    exact ⟨(mul_eq_zero.1 hx).resolve_left hε0.ne', hk⟩
  have hd : ∀ φ, HasDerivAt δ (ε • ((-(Real.sin (φ * (2 * π)) * (2 * π))) • blackboardField γ t₀ +
      (Real.cos (φ * (2 * π)) * (2 * π)) • (!₂[0, 0, 1] : E))) φ := fun φ => by
    have h1 : HasDerivAt (fun x : ℝ => x * (2 * π)) (2 * π) φ := hasDerivAt_mul_const _
    exact (((h1.cos.congr_deriv (by ring)).smul_const _).add
      (h1.sin.smul_const (!₂[0, 0, 1] : E))).const_smul ε |>.const_add _
  have hcross : 0 < Link.planeCross (deriv γ t₀ 0, deriv γ t₀ 1) (deriv δ u 0, deriv δ u 1) := by
    rw [(hd u).deriv, hu2]
    have := mul_pos (mul_pos hε0 Real.two_pi_pos) (hγ.sq_pos t₀)
    simp [Link.planeCross, blackboardField, Real.cos_add_pi, Real.sin_add_pi]
    nlinarith
  rw [linkingNumber_eq_sum_underSign h (fun _ : Unit => t₀) (fun _ => u)
    (fun _ => by norm_num [hu]) (fun _ _ _ => rfl)
    (fun _ => by simp [(hδi u).1, (hδi u).2.1, hu2, Real.cos_add_pi])
    (fun _ => by simp [(hδi u).2.2, hu2, Real.sin_add_pi, hε0])
    (fun _ a e0 e1 => (hfind a u e0 e1).2) ?_ fun _ => hcross.ne']
  · simp [hcross]
  intro a φ e0 e1 hlt
  obtain ⟨hcos, k, rfl⟩ := hfind a φ e0 e1
  have hper : γ (t₀ + k) = γ t₀ := by simpa using hγ.periodic.int_mul k t₀
  rw [(hδi φ).2.2, hper] at hlt
  have hsin : Real.sin (φ * (2 * π)) = -1 := by
    have h2 := Real.sin_sq_add_cos_sq (φ * (2 * π))
    rw [hcos] at h2
    have hneg : Real.sin (φ * (2 * π)) < 0 := by nlinarith
    nlinarith
  obtain ⟨n, hn⟩ := Real.sin_eq_neg_one_iff.1 hsin
  refine ⟨(), n - 1, ?_⟩
  have : (φ - (u + ((n - 1 : ℤ) : ℝ))) * (2 * π) = 0 := by
    rw [hu]; push_cast; linear_combination -hn
  linarith [(mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne']

/-- Each turn of the blackboard field round the curve adds one to the linking number with the
shifted curve. -/
lemma exists_hasPushOffLinking_turned (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) {t₀ : ℝ}
    (h₀ : ∀ s, γ s 0 = γ t₀ 0 → γ s 1 = γ t₀ 1 → ∃ k : ℤ, s = t₀ + k) :
    ∃ K : ℤ, ∀ k : ℤ,
      HasPushOffLinking γ (turnedField γ fun t => k * (2 * π) * t) (K + k) := by
  have hreg : ∀ t, deriv γ t ≠ 0 := fun t h => by simpa [h] using hγ.sq_pos t
  have hfr : ∀ φ, IsFraming γ (turned γ φ) := fun φ =>
    hγ.isFraming_turnedField contDiff_const (k := 0) (by simp)
  have hWs : ContDiff ℝ ∞ (Function.uncurry fun φ => turned γ φ) :=
    hγ.contDiff_normalField (b := fun p => Real.cos (p.1 * (2 * π)))
      (c := fun p => Real.sin (p.1 * (2 * π))) (contDiff_fst.mul contDiff_const).cos
      (contDiff_fst.mul contDiff_const).sin
  have hWp : ∀ t, Function.Periodic (fun φ => turned γ φ t) 1 := fun t φ => by
    simp only [turned, turnedField, normalField]
    rw [show (φ + 1) * (2 * π) = φ * (2 * π) + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  obtain ⟨K, hK⟩ := eventually_gaussLinkingIntegral_pushOff_eq (Γ := fun _ => γ)
    (W := fun _ => turned γ 0) (hγ.smooth.comp contDiff_snd)
    ((hfr 0).smooth.comp contDiff_snd) (fun _ => hγ.periodic) (fun _ => (hfr 0).periodic)
    (fun _ => hinj) (fun _ => hreg) fun _ => (hfr 0).ne_smul_deriv
  have hdis := eventually_areDisjointLoops_pushOff (Γ := fun _ => γ)
    (W := fun φ => turned γ φ) (hγ.smooth.comp contDiff_snd) hWs (fun _ => hγ.periodic)
    (fun φ => (hfr φ).periodic) (fun _ => hinj) (fun _ => hreg) fun φ => (hfr φ).ne_smul_deriv
  refine ⟨K, fun k => ?_⟩
  filter_upwards [hK, nhdsGT_le_nhdsNE 0 hdis, hγ.eventually_linkingNumber_meridian h₀]
    with ε hKε hε hmer
  set P : ℝ × ℝ → E := fun p => γ p.1 + ε • turned γ p.2 p.1 with hP
  have hPs : ContDiff ℝ ∞ P :=
    (hγ.smooth.comp contDiff_fst).add ((hWs.comp (contDiff_snd.prodMk contDiff_fst)).const_smul ε)
  have hne : ∀ p s, γ s ≠ P p := fun p s => by
    obtain ⟨φ, hφ, e⟩ := (hWp p.1).exists_mem_Ico₀ one_pos p.2
    simp only [hP, e]
    exact (hε φ (Ico_subset_Icc_self hφ)).apply_ne s p.1
  have hγ1 : ContDiff ℝ 1 γ := hγ.smooth.of_le (by simp)
  obtain ⟨A, hA, eA⟩ := WallTube.exists_log ((0 : ℝ), (0 : ℝ))
    (continuous_gaussPhase_comp hγ1 hγ.periodic hPs.continuous hne)
    fun p => gaussPhase_ne_zero γ (P p)
  have hP1 : ∀ p : ℝ × ℝ, P (p.1 + 1, p.2) = P p := fun p => by
    simp [hP, hγ.periodic p.1, (hfr p.2).periodic p.1]
  have hP2 : ∀ p : ℝ × ℝ, P (p.1, p.2 + 1) = P p := fun p => by
    simp only [hP, hWp p.1 p.2]
  obtain ⟨a, ha⟩ := WallTube.exists_period hA (T := fun p => (p.1 + 1, p.2)) (by fun_prop)
    fun p => by rw [eA, eA, hP1]
  obtain ⟨m, hm⟩ := WallTube.exists_period hA (T := fun p => (p.1, p.2 + 1)) (by fun_prop)
    fun p => by rw [eA, eA, hP2]
  have hmk : ∀ (p : ℝ × ℝ) (n : ℤ), A (p.1, p.2 + n) = A p + n * (m * (2 * π * I)) := fun p n => by
    have hper : Function.Periodic (fun x : ℝ => A (p.1, x) - x * (m * (2 * π * I))) 1 :=
      fun x => by
        simp only [hm (p.1, x)]; push_cast; ring
    have := hper.int_mul n p.2
    simp only [mul_one] at this
    push_cast at this ⊢
    linear_combination this
  have hloop : ∀ {h : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ h → ∀ j : ℤ,
      (∀ t, P (h (t + 1)) = P (h t)) →
      (∀ t, A (h (t + 1)) = A (h t) + j * (2 * π * I)) →
      ∃ hd : AreDisjointLoops γ (fun t => P (h t)), linkingNumber hd = j :=
    fun {h} hh j hp hAh => by
      have hd : AreDisjointLoops γ (fun t => P (h t)) :=
        ⟨hγ1, (hPs.comp hh).of_le (by simp), hγ.periodic, hp, fun s t => hne _ s⟩
      exact ⟨hd, linkingNumber_eq_of_hasLogShift hd
        ⟨fun t => A (h t), hA.comp hh.continuous, fun t => eA _, hAh⟩⟩
  obtain ⟨hd0, hl0⟩ := hloop (h := fun t => (t, 0)) (contDiff_id.prodMk contDiff_const) a
    (fun t => hP1 (t, 0)) fun t => ha (t, 0)
  obtain rfl : a = K := by
    rw [← hl0]
    exact linkingNumber_eq_of_eq_intCast hd0 (hKε 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨hd1, hl1⟩ := hloop (h := fun t => (t₀, t)) (contDiff_const.prodMk contDiff_id) m
    (fun t => hP2 (t₀, t)) fun t => hm (t₀, t)
  obtain rfl : m = 1 := hl1.symm.trans (hmer hd1)
  obtain ⟨hdk, hlk⟩ := hloop (h := fun t => (t, k * t))
    (contDiff_id.prodMk (contDiff_const.mul contDiff_id)) (a + k)
    (fun t => by
      have := (hWp t).int_mul k (k * t)
      simp only [mul_one] at this
      simp only [mul_add, mul_one, hP, hγ.periodic t, (hfr _).periodic t, this])
    fun t => by
      have h1 := ha (t, k * t + k)
      have h2 := hmk (t, k * t) k
      simp only [mul_add, mul_one] at h1 h2 ⊢
      rw [h1, h2]
      push_cast
      ring
  rw [← hlk, linkingNumber_cast]
  congr 1
  funext t
  simp only [hP, turned, turnedField, normalField]
  rw [show (k : ℝ) * t * (2 * π) = k * (2 * π) * t by ring]

end IsShadowImmersed

namespace SpatialFramedLink

/-- A framed link with one framing number is isotopic to every blackboard framed link of the same
type all whose components have that framing number, provided every component of the shadow of
the latter has a point that is no double point of it. -/
theorem isIsotopic_blackboard_of_framingNumber_eq {F : SpatialFramedLink} {L : Link} (h : ∀ i t, deriv (L.shadow i) t ≠ 0) (hiso : F.toLink.IsIsotopic L)
    (hs : ∀ i, ∃ t₀, ∀ s, L.shadow i s = L.shadow i t₀ → ∃ k : ℤ, s = t₀ + k)
    (hn : ∀ i j, F.framingNumber i = (L.blackboard h).framingNumber j) :
    F.IsIsotopic (L.blackboard h) := by
  obtain ⟨G, hG, hFG⟩ := F.exists_isIsotopic_toLink_eq hiso
  refine hFG.trans ?_
  obtain ⟨M, v, hv⟩ := G
  subst hG
  obtain ⟨e, he⟩ := hFG.exists_framingNumber_eq
  refine ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => ?_⟩
  simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
    ContinuousLinearMap.id_apply]
  have hγ : IsShadowImmersed (M.curve i) := Link.isShadowImmersed h i
  have hinj : ∀ s t, M.curve i s = M.curve i t → ∃ k : ℤ, t = s + k := fun s t e =>
    (M.eq_imp i i s t e).2
  obtain ⟨t₀, ht₀⟩ := hs i
  obtain ⟨K, hK⟩ := hγ.exists_hasPushOffLinking_turned hinj (t₀ := t₀) fun s e0 e1 =>
    ht₀ s (by simp [Link.shadow, e0, e1])
  obtain ⟨k, hk⟩ := hγ.exists_areFramingsHomotopic_turnedField (hv i)
  have hhom := hk (fun t => k * (2 * π) * t) (contDiff_const.mul contDiff_id) fun t => by ring
  have hbb : turnedField (M.curve i) (fun t => ((0 : ℤ) : ℝ) * (2 * π) * t) =
      blackboardField (M.curve i) := by
    funext t; simp [turnedField, normalField]
  have hbn : (M.blackboard h).framingNumber i = K + 0 :=
    (M.blackboard h).framingNumber_eq_of_hasPushOffLinking i (by
      have h0 := hK 0
      rwa [hbb] at h0)
  have hvn : (⟨M, v, hv⟩ : SpatialFramedLink).framingNumber i = K + k := by
    refine framingNumber_eq_of_hasPushOffLinking _ i ?_
    obtain ⟨W, hWs, hWf, hW0, hW1⟩ := hhom.symm
    have := HasPushOffLinking.of_family (Γ := fun _ => M.curve i) (W := W)
      ((M.smooth i).comp contDiff_snd) hWs (fun _ => M.periodic i) (fun _ => hinj)
      (fun _ => M.deriv_ne_zero i) hWf (hW0 ▸ hK k)
    rwa [hW1] at this
  obtain rfl : k = 0 := by
    obtain ⟨i', rfl⟩ := e.surjective i
    have := hn i' (e i')
    rw [← he i', hvn, hbn] at this
    omega
  rw [hbb] at hhom
  exact hhom

end SpatialFramedLink

end Canon
