/-
Framings of a tangle turned by given angles, and the classification of the framings of a tangle
with closed components.
-/
import Canon.Lemmas.Tangle.CircleFraming

/-!
# Turning the framing of a tangle

* `FramedTangleB.fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq`: two framings of one
  tangle with the same framing numbers of the arcs and the same self-linking numbers of the
  closed components are fixed-end isotopic.
* `FramedTangleB.turn`: the framing of a framed tangle turned about the tangle by given angles.
* `FramedTangleB.framingNumber_turn`, `FramedTangleB.selfLinking_turn`: turning the framing adds
  the number of full turns to the framing number of an arc and to the self-linking number of a
  closed component.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- **Classification of the framings of a tangle.** Two framed tangles with the same underlying
tangle whose corresponding arcs have the same framing numbers and whose corresponding closed
components have the same self-linking numbers are fixed-end isotopic, through framings of that
tangle. -/
theorem fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hfn : ∀ i, T.framingNumber i = T'.framingNumber i)
    (hsl : ∀ j, T.selfLinking j = T'.selfLinking j) : T.FixedEndIsotopic T' := by
  choose G hG hGp hG0 hG1 hGnt using fun j => exists_circleFrame_homotopy h j (hsl j)
  -- first the framings of the closed components are deformed, then those of the arcs
  let F : ℝ → FramedTangleB a c := fun s =>
    { T.toTangleB with
      arcFrame := T.arcFrame
      circleFrame := fun j => G j s
      arcFrame_not_tangent := T.arcFrame_not_tangent
      arcFrame_zero := T.arcFrame_zero
      arcFrame_one := T.arcFrame_one
      arcFrame_contDiff := T.arcFrame_contDiff
      circleFrame_not_tangent := fun j t r => hGnt j s t r
      circleFrame_periodic := fun j t => hGp j s t
      circleFrame_contDiff := fun j => (hG j).comp (contDiff_const.prodMk contDiff_id) }
  have h01 : T.FixedEndIsotopic (F 1) :=
    ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB,
      fun i => (T.arcFrame_contDiff i).comp contDiff_snd, fun j => hG j⟩,
      TangleB.hasFixedEnds_const T.toTangleB,
      isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun j t => hG0 j t), IsReparam.refl _⟩
  exact h01.trans (fixedEndIsotopic_of_framingNumber_eq (T := F 1) h
    (fun j t => (hG1 j t).symm) hfn)

/-! ### Turning the framing -/

/-- The framed tangle obtained from `T` by turning its framing about the tangle, by the angle
`θA i t` at the parameter `t` of the `i`-th arc and by `θC j t` at the parameter `t` of the
`j`-th closed component: the framing vector `ν` is replaced by `cos θ • ν + sin θ • (γ' × ν)`,
where `γ'` is the velocity, so that it turns from `ν` towards `γ' × ν`.  The angles are smooth;
they are integer multiples of `2π` at the two ends of an arc, and along a closed component they
grow by an integer multiple of `2π` over a period. -/
noncomputable def turn (T : FramedTangleB a c) (θA : Fin a → ℝ → ℝ) (θC : Fin c → ℝ → ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ (θA i)) (hC : ∀ j, ContDiff ℝ ∞ (θC j))
    (hA0 : ∀ i, ∃ k : ℤ, θA i 0 = k * (2 * Real.pi))
    (hA1 : ∀ i, ∃ k : ℤ, θA i 1 = k * (2 * Real.pi))
    (hCp : ∀ j, ∃ k : ℤ, ∀ t, θC j (t + 1) = θC j t + k * (2 * Real.pi)) : FramedTangleB a c :=
  { T.toTangleB with
    arcFrame := fun i t => Real.cos (θA i t) • T.arcFrame i t +
      Real.sin (θA i t) • TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t)
    circleFrame := fun j t => Real.cos (θC j t) • T.circleFrame j t +
      Real.sin (θC j t) • TangleB.cross (deriv (T.circle j) t) (T.circleFrame j t)
    arcFrame_not_tangent := fun i t ht r => by
      have hD := (TangleB.Curve.det3_cross_pos ((T.isFramedArc i).indep t ht)).ne'
      have hcs : Real.cos (θA i t) ≠ 0 ∨ Real.sin (θA i t) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have := Real.sin_sq_add_cos_sq (θA i t)
        rw [hcon.1, hcon.2] at this
        norm_num at this
      have := TangleB.Curve.combo_ne_smul hD hcs 0 r
      simpa using this
    arcFrame_zero := fun i => by
      obtain ⟨k, hk⟩ := hA0 i
      have hs : Real.sin (θA i 0) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨2 * k, by rw [hk]; push_cast; ring⟩
      rw [hs, hk, Real.cos_int_mul_two_pi, one_smul, zero_smul, add_zero, T.arcFrame_zero i]
    arcFrame_one := fun i => by
      obtain ⟨k, hk⟩ := hA1 i
      have hs : Real.sin (θA i 1) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨2 * k, by rw [hk]; push_cast; ring⟩
      rw [hs, hk, Real.cos_int_mul_two_pi, one_smul, zero_smul, add_zero, T.arcFrame_one i]
    arcFrame_contDiff := fun i => by
      have hτ : ContDiff ℝ ∞ (deriv (T.arc i)) := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
      exact ((Real.contDiff_cos.comp (hA i)).smul (T.arcFrame_contDiff i)).add
        ((Real.contDiff_sin.comp (hA i)).smul
          (TangleB.Curve.contDiff_cross_comp hτ (T.arcFrame_contDiff i)))
    circleFrame_not_tangent := fun j t r => by
      have hD := (TangleB.Curve.det3_cross_pos ((LinearIndependent.pair_iff'
        (T.circle_deriv_ne_zero j t)).2 fun r hr => T.circleFrame_not_tangent j t r hr.symm)).ne'
      have hcs : Real.cos (θC j t) ≠ 0 ∨ Real.sin (θC j t) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have := Real.sin_sq_add_cos_sq (θC j t)
        rw [hcon.1, hcon.2] at this
        norm_num at this
      have := TangleB.Curve.combo_ne_smul hD hcs 0 r
      simpa using this
    circleFrame_periodic := fun j t => by
      obtain ⟨k, hk⟩ := hCp j
      show Real.cos (θC j (t + 1)) • T.circleFrame j (t + 1) + Real.sin (θC j (t + 1)) •
        TangleB.cross (deriv (T.circle j) (t + 1)) (T.circleFrame j (t + 1)) = _
      rw [hk t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        T.circleFrame_periodic j t, T.toTangleB.deriv_circle_periodic j t]
    circleFrame_contDiff := fun j => by
      have hτ : ContDiff ℝ ∞ (deriv (T.circle j)) :=
        (contDiff_infty_iff_deriv.1 (T.circle_contDiff j)).2
      exact ((Real.contDiff_cos.comp (hC j)).smul (T.circleFrame_contDiff j)).add
        ((Real.contDiff_sin.comp (hC j)).smul
          (TangleB.Curve.contDiff_cross_comp hτ (T.circleFrame_contDiff j))) }

section Turn

variable (T : FramedTangleB a c) {θA θA' : Fin a → ℝ → ℝ} {θC θC' : Fin c → ℝ → ℝ}
  (hA : ∀ i, ContDiff ℝ ∞ (θA i)) (hC : ∀ j, ContDiff ℝ ∞ (θC j))
  (hA0 : ∀ i, ∃ k : ℤ, θA i 0 = k * (2 * Real.pi))
  (hA1 : ∀ i, ∃ k : ℤ, θA i 1 = k * (2 * Real.pi))
  (hCp : ∀ j, ∃ k : ℤ, ∀ t, θC j (t + 1) = θC j t + k * (2 * Real.pi))
  (hA' : ∀ i, ContDiff ℝ ∞ (θA' i)) (hC' : ∀ j, ContDiff ℝ ∞ (θC' j))
  (hA0' : ∀ i, ∃ k : ℤ, θA' i 0 = k * (2 * Real.pi))
  (hA1' : ∀ i, ∃ k : ℤ, θA' i 1 = k * (2 * Real.pi))
  (hCp' : ∀ j, ∃ k : ℤ, ∀ t, θC' j (t + 1) = θC' j t + k * (2 * Real.pi))

/-- Turning the framing does not change the underlying tangle. -/
theorem turn_toTangle : (T.turn θA θC hA hC hA0 hA1 hCp).toTangleB = T.toTangleB := rfl

/-- The framing of the arcs of a framed tangle with the framing turned. -/
theorem turn_arcFrame (i : Fin a) (t : ℝ) :
    (T.turn θA θC hA hC hA0 hA1 hCp).arcFrame i t = Real.cos (θA i t) • T.arcFrame i t +
      Real.sin (θA i t) • TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t) := rfl

/-- The framing of the closed components of a framed tangle with the framing turned. -/
theorem turn_circleFrame (j : Fin c) (t : ℝ) :
    (T.turn θA θC hA hC hA0 hA1 hCp).circleFrame j t = Real.cos (θC j t) • T.circleFrame j t +
      Real.sin (θC j t) • TangleB.cross (deriv (T.circle j) t) (T.circleFrame j t) := rfl

/-- **Turning by angles with the same total.** If two systems of angles grow by the same amount
along every arc and over a period of every closed component, the two turned framings are the ends
of a smooth family of framings of the same tangle: the angles are deformed along a segment. -/
theorem exists_isSmoothFamily_turn (hΔA : ∀ i, θA i 1 - θA i 0 = θA' i 1 - θA' i 0)
    (hΔC : ∀ j, θC j 1 - θC j 0 = θC' j 1 - θC' j 0) :
    ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧ (∀ s, (F s).toTangleB = T.toTangleB) ∧
      (∀ i t, (F 0).arcFrame i t = (T.turn θA θC hA hC hA0 hA1 hCp).arcFrame i t) ∧
      (∀ j t, (F 0).circleFrame j t = (T.turn θA θC hA hC hA0 hA1 hCp).circleFrame j t) ∧
      (∀ i t, (F 1).arcFrame i t = (T.turn θA' θC' hA' hC' hA0' hA1' hCp').arcFrame i t) ∧
      ∀ j t, (F 1).circleFrame j t = (T.turn θA' θC' hA' hC' hA0' hA1' hCp').circleFrame j t := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hθA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.1) * (θA i p.2 - θA i 0) + p.1 * (θA' i p.2 - θA' i 0) := fun i =>
    ((contDiff_const.sub contDiff_fst).mul (((hA i).comp contDiff_snd).sub contDiff_const)).add
      (contDiff_fst.mul (((hA' i).comp contDiff_snd).sub contDiff_const))
  have hθC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * θC j p.2 + p.1 * θC' j p.2 := fun j =>
    ((contDiff_const.sub contDiff_fst).mul ((hC j).comp contDiff_snd)).add
      (contDiff_fst.mul ((hC' j).comp contDiff_snd))
  let F : ℝ → FramedTangleB a c := fun s =>
    T.turn (fun i t => (1 - s) * (θA i t - θA i 0) + s * (θA' i t - θA' i 0))
      (fun j t => (1 - s) * θC j t + s * θC' j t)
      (fun i => (hθA i).comp (contDiff_const.prodMk contDiff_id))
      (fun j => (hθC j).comp (contDiff_const.prodMk contDiff_id))
      (fun i => ⟨0, by simp⟩)
      (fun i => by
        obtain ⟨k₀, h₀⟩ := hA0 i
        obtain ⟨k₁, h₁⟩ := hA1 i
        refine ⟨k₁ - k₀, ?_⟩
        have e : (1 - s) * (θA i 1 - θA i 0) + s * (θA' i 1 - θA' i 0) = θA i 1 - θA i 0 := by
          rw [← hΔA i]
          ring
        rw [e, h₁, h₀]
        push_cast
        ring)
      (fun j => by
        obtain ⟨k, hk⟩ := hCp j
        obtain ⟨k', hk'⟩ := hCp' j
        have hkk : (k : ℝ) = k' := by
          have h1 := hk 0
          have h2 := hk' 0
          rw [zero_add] at h1 h2
          have h3 := hΔC j
          rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left] at h3
          exact mul_right_cancel₀ hpi h3
        refine ⟨k, fun t => ?_⟩
        rw [hk t, hk' t, ← hkk]
        ring)
  have hτA : ∀ i, ContDiff ℝ ∞ (deriv (T.arc i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
  have hτC : ∀ j, ContDiff ℝ ∞ (deriv (T.circle j)) := fun j =>
    (contDiff_infty_iff_deriv.1 (T.circle_contDiff j)).2
  refine ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => ?_, fun j => ?_⟩, fun _ => rfl,
    fun i t => ?_, fun j t => ?_, fun i t => ?_, fun j t => ?_⟩
  · exact ((Real.contDiff_cos.comp (hθA i)).smul ((T.arcFrame_contDiff i).comp contDiff_snd)).add
      ((Real.contDiff_sin.comp (hθA i)).smul
        ((TangleB.Curve.contDiff_cross_comp (hτA i) (T.arcFrame_contDiff i)).comp contDiff_snd))
  · exact ((Real.contDiff_cos.comp (hθC j)).smul
      ((T.circleFrame_contDiff j).comp contDiff_snd)).add
        ((Real.contDiff_sin.comp (hθC j)).smul
          ((TangleB.Curve.contDiff_cross_comp (hτC j) (T.circleFrame_contDiff j)).comp
            contDiff_snd))
  · obtain ⟨k₀, h₀⟩ := hA0 i
    have e : (1 - 0) * (θA i t - θA i 0) + 0 * (θA' i t - θA' i 0) =
        θA i t - k₀ * (2 * Real.pi) := by
      rw [h₀]
      ring
    show Real.cos ((1 - 0) * (θA i t - θA i 0) + 0 * (θA' i t - θA' i 0)) • _ +
      Real.sin ((1 - 0) * (θA i t - θA i 0) + 0 * (θA' i t - θA' i 0)) • _ = _
    rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rfl
  · have e : (1 - 0) * θC j t + 0 * θC' j t = θC j t := by ring
    show Real.cos ((1 - 0) * θC j t + 0 * θC' j t) • _ +
      Real.sin ((1 - 0) * θC j t + 0 * θC' j t) • _ = _
    rw [e]
    rfl
  · obtain ⟨k₀, h₀⟩ := hA0' i
    have e : (1 - 1) * (θA i t - θA i 0) + 1 * (θA' i t - θA' i 0) =
        θA' i t - k₀ * (2 * Real.pi) := by
      rw [h₀]
      ring
    show Real.cos ((1 - 1) * (θA i t - θA i 0) + 1 * (θA' i t - θA' i 0)) • _ +
      Real.sin ((1 - 1) * (θA i t - θA i 0) + 1 * (θA' i t - θA' i 0)) • _ = _
    rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    rfl
  · have e : (1 - 1) * θC j t + 1 * θC' j t = θC' j t := by ring
    show Real.cos ((1 - 1) * θC j t + 1 * θC' j t) • _ +
      Real.sin ((1 - 1) * θC j t + 1 * θC' j t) • _ = _
    rw [e]
    rfl

/-- **Turned framings with the same total angles are isotopic.** If two systems of angles grow
by the same amount along every arc and over a period of every closed component, the two turned
framed tangles are fixed-end isotopic, through framings of the same tangle. -/
theorem fixedEndIsotopic_turn (hΔA : ∀ i, θA i 1 - θA i 0 = θA' i 1 - θA' i 0)
    (hΔC : ∀ j, θC j 1 - θC j 0 = θC' j 1 - θC' j 0) :
    (T.turn θA θC hA hC hA0 hA1 hCp).FixedEndIsotopic
      (T.turn θA' θC' hA' hC' hA0' hA1' hCp') := by
  obtain ⟨F, hF, hFT, h0A, h0C, h1A, h1C⟩ :=
    T.exists_isSmoothFamily_turn hA hC hA0 hA1 hCp hA' hC' hA0' hA1' hCp' hΔA hΔC
  have hconst : (fun s => (F s).toTangleB) = fun _ => T.toTangleB := funext hFT
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hconst]
    exact TangleB.hasFixedEnds_const T.toTangleB
  · exact isReparam_of_eqOn (congrArg TangleB.width (hFT 0).symm)
      (congrArg TangleB.height (hFT 0).symm)
      (fun i t _ => congrArg (fun S : TangleB a c => S.arc i t) (hFT 0))
      (fun j t => congrArg (fun S : TangleB a c => S.circle j t) (hFT 0))
      (fun i t _ => h0A i t) (fun j t => h0C j t)
  · exact isReparam_of_eqOn (congrArg TangleB.width (hFT 1))
      (congrArg TangleB.height (hFT 1))
      (fun i t _ => congrArg (fun S : TangleB a c => S.arc i t) (hFT 1).symm)
      (fun j t => congrArg (fun S : TangleB a c => S.circle j t) (hFT 1).symm)
      (fun i t _ => (h1A i t).symm) (fun j t => (h1C j t).symm)

/-- **Turning the framing of an arc raises its framing number by the number of turns.** -/
theorem framingNumber_turn (i : Fin a) :
    (T.turn θA θC hA hC hA0 hA1 hCp).framingNumber i =
      T.framingNumber i + (θA i 1 - θA i 0) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  choose k₀ h₀ using fun i => hA0 i
  choose k₁ h₁ using fun i => hA1 i
  -- the same number of turns at constant speed
  have hiso := T.fixedEndIsotopic_turn hA hC hA0 hA1 hCp
    (θA' := fun i t => 2 * Real.pi * (k₁ i - k₀ i : ℤ) * t) (θC' := θC)
    (fun i => contDiff_const.mul contDiff_id) hC (fun i => ⟨0, by simp⟩)
    (fun i => ⟨k₁ i - k₀ i, by ring⟩) hCp
    (fun i => by
      rw [h₁ i, h₀ i]
      push_cast
      ring) (fun _ => rfl)
  have e1 := hiso.framingNumber_eq rfl i
  have e2 := T.framingNumber_twistArcs (fun i => k₁ i - k₀ i) i
  have e3 : (T.turn (fun i t => 2 * Real.pi * (k₁ i - k₀ i : ℤ) * t) θC
      (fun i => contDiff_const.mul contDiff_id) hC (fun i => ⟨0, by simp⟩)
      (fun i => ⟨k₁ i - k₀ i, by ring⟩) hCp).framingNumber i =
      (T.twistArcs fun i => k₁ i - k₀ i).framingNumber i := rfl
  rw [e1, e3, e2, h₁ i, h₀ i]
  push_cast
  field_simp

/-- **Turning the framing of a closed component raises its self-linking number by the number of
turns.** -/
theorem selfLinking_turn (j : Fin c) :
    (T.turn θA θC hA hC hA0 hA1 hCp).selfLinking j =
      T.selfLinking j + (θC j 1 - θC j 0) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  choose k hk using fun j => hCp j
  have hk1 : ∀ j, θC j 1 - θC j 0 = k j * (2 * Real.pi) := fun j => by
    have := hk j 0
    rw [zero_add] at this
    rw [this, add_sub_cancel_left]
  -- the same number of turns at constant speed
  obtain ⟨F, hF, hFT, -, h0C, -, h1C⟩ := T.exists_isSmoothFamily_turn hA hC hA0 hA1
    hCp (θA' := θA) (θC' := fun j t => 2 * Real.pi * (k j : ℤ) * t) hA
    (fun j => contDiff_const.mul contDiff_id) hA0 hA1 (fun j => ⟨k j, fun t => by ring⟩)
    (fun _ => rfl) (fun j => by
      rw [hk1 j]
      ring)
  have e0 : (T.turn θA θC hA hC hA0 hA1 hCp).selfLinking j = (F 0).selfLinking j :=
    selfLinking_eq_of_circle_comp (ψ := fun t => t) contDiff_id (fun _ => rfl)
      (fun t => (congrArg (fun S : TangleB a c => S.circle j t) (hFT 0)).symm)
      (fun t => (h0C j t).symm)
  rw [e0, hF.selfLinking_eq j 0 1]
  -- the self-linking number of the framing turned at constant speed
  set γ : ℝ → ℝ × ℝ × ℝ := T.circle j with hγdef
  set v : ℝ → ℝ × ℝ × ℝ := T.circleFrame j with hvdef
  set M : ℝ → ℝ × ℝ × ℝ := fun t => TangleB.cross (deriv γ t) (v t) with hMdef
  have hγ : ContDiff ℝ ∞ γ := T.circle_contDiff j
  have hτ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hv : ContDiff ℝ ∞ v := T.circleFrame_contDiff j
  have hM : ContDiff ℝ ∞ M := TangleB.Curve.contDiff_cross_comp hτ hv
  have hγp : Function.Periodic γ 1 := T.circle_periodic j
  have hτp : Function.Periodic (deriv γ) 1 := T.toTangleB.deriv_circle_periodic j
  have hvp : Function.Periodic v 1 := T.circleFrame_periodic j
  have hMp : Function.Periodic M 1 := fun t => by simp only [hMdef, hτp t, hvp t]
  have hD : ∀ t, 0 < det3 (deriv γ t) (v t) (M t) := fun t =>
    TangleB.Curve.det3_cross_pos ((LinearIndependent.pair_iff' (T.circle_deriv_ne_zero j t)).2
      fun r hr => T.circleFrame_not_tangent j t r hr.symm)
  have hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' - t = n := fun t t' e => by
    obtain ⟨n, hn⟩ := (T.circle_eq_imp e).2
    exact ⟨-n, by push_cast; linarith⟩
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_forall_gaussLinking_turns (contDiff_infty.1 hγ 2)
    (contDiff_infty.1 hv 2) (contDiff_infty.1 hM 2) hγp hvp hMp hinj hD (k j)
  obtain ⟨ε, hT, hF1, hε⟩ := ((T.eventually_pushOffLinking_eq j).and
    (((F 1).eventually_pushOffLinking_eq j).and (Ioc_mem_nhdsGT hε₂))).exists
  have a1 : (F 1).pushOffLinking j ε = gaussLinking 1 γ (fun t => γ t + ε •
      (Real.cos (2 * Real.pi * k j * t) • v t + Real.sin (2 * Real.pi * k j * t) • M t)) /
        (4 * Real.pi) := by
    have ec : (F 1).circle j = γ := funext fun t =>
      congrArg (fun S : TangleB a c => S.circle j t) (hFT 1)
    have ef : (F 1).circleFrame j = fun t =>
        Real.cos (2 * Real.pi * k j * t) • v t + Real.sin (2 * Real.pi * k j * t) • M t :=
      funext fun t => h1C j t
    show gaussLinking 1 ((F 1).circle j) (fun t => (F 1).circle j t + ε • (F 1).circleFrame j t) /
      (4 * Real.pi) = _
    rw [ec, ef]
  have a2 : T.pushOffLinking j ε = gaussLinking 1 γ (fun t => γ t + ε • v t) / (4 * Real.pi) :=
    rfl
  rw [← hF1, ← hT, a1, a2, h2 ε hε, hk1 j]
  field_simp

end Turn

end FramedTangleB
