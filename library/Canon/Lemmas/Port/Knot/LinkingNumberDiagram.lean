import Canon.Lemmas.Port.Notions.Knot.Diagram.Drawing
import Canon.Lemmas.Port.Knot.FramingNumber
import Canon.Lemmas.Port.Knot.ProjectionComponents
import Canon.Lemmas.Port.Knot.Erasure
import Canon.Lemmas.Port.Notions.Knot.Virtual.GaussDiagram
import Canon.Lemmas.Port.Knot.Slots
import Canon.Lemmas.Port.Knot.StateCircles
import Mathlib.Data.Rat.Defs
import Canon.Lemmas.Port.Knot.Linking.VerticalPole

/-!
# The linking number read from a diagram

The Gauss integral of two disjoint loops counts the crossings at which the second passes under
the first, each with its local writhe. So the total linking number of a link is the one read from
any of its diagrams.

The primitive seen from the lower vertical pole jumps only where the second loop passes under the
first; the jump is read off from the primitive seen from the upper pole, the two differing by the
angle that the shadow of the first loop sweeps out.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ComplexConjugate

namespace Port

/-- Euclidean three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit vector. -/
private abbrev ez : V := EuclideanSpace.single 2 1

/-- The shadow of a point of space, as a complex number. -/
private def planePart (v : V) : ℂ := ⟨v 0, v 1⟩

/-- The shadow of a point of space as a pair, as in `Link.shadow`. -/
private def pairPart (v : V) : ℝ × ℝ := (v 0, v 1)

variable {γ δ : ℝ → V}

private lemma planePart_eq_iff (v w : V) : planePart v = planePart w ↔ v 0 = w 0 ∧ v 1 = w 1 := by
  simp [planePart, Complex.ext_iff]

private lemma hasDerivAt_planePart (hγ : ContDiff ℝ 1 γ) (t : ℝ) :
    HasDerivAt (fun s => planePart (γ s)) (planePart (deriv γ t)) t := by
  have hcoord : ∀ i, HasDerivAt (fun u => γ u i) (deriv γ t i) t := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt)
  have h : ∀ v : V, planePart v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := fun v => by
    simp [planePart, Complex.ext_iff]
  simp only [h]
  exact ((hcoord 0).ofReal_comp).add ((hcoord 1).ofReal_comp.mul_const _)

private lemma contDiff_planePart (hγ : ContDiff ℝ 1 γ) : ContDiff ℝ 1 fun s => planePart (γ s) := by
  have hd : deriv (fun s => planePart (γ s)) = fun s => planePart (deriv γ s) :=
    funext fun s => (hasDerivAt_planePart hγ s).deriv
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_planePart hγ s).differentiableAt, hd ▸ ?_⟩
  have hγ' := hγ.continuous_deriv le_rfl
  have h : ∀ v : V, planePart v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := fun v => by
    simp [planePart, Complex.ext_iff]
  simp only [h]
  fun_prop

/-- The local writhe where the loop `δ` passes under `γ`. -/
private def underSign (γ δ : ℝ → V) (s u : ℝ) : ℤ :=
  if 0 < Link.planeCross (pairPart (deriv γ s)) (pairPart (deriv δ u)) then 1 else -1

/-- Where `δ` passes under `γ` the primitive seen from the lower pole jumps. -/
private lemma primitive_ez_jump (h : AreDisjointLoops γ δ) {s₀ u : ℝ}
    (hx : planePart (γ s₀) = planePart (δ u))
    (honly : ∀ s, planePart (γ s) = planePart (δ u) → ∃ k : ℤ, s = s₀ + k)
    (hlow : δ u 2 < γ s₀ 2)
    (htr : Link.planeCross (pairPart (deriv γ s₀)) (pairPart (deriv δ u)) ≠ 0) :
    Tendsto (fun x => GaussIntegral.primitive γ δ ez (u + x) -
        GaussIntegral.primitive γ δ ez (u - x))
      (𝓝[>] 0) (𝓝 (-4 * Real.pi * underSign γ δ s₀ u)) := by
  set g := fun s => planePart (γ s)
  set d := fun t => planePart (δ t)
  have hgper : Function.Periodic g 1 := fun s => congrArg planePart (h.periodic_left s)
  have him : (conj (deriv g s₀) * planePart (deriv δ u)).im =
      Link.planeCross (pairPart (deriv γ s₀)) (pairPart (deriv δ u)) := by
    rw [(hasDerivAt_planePart h.contDiff_left s₀).deriv]
    simp [planePart, pairPart, Link.planeCross]
    ring
  have hd : HasDerivAt d (planePart (deriv δ u)) u := hasDerivAt_planePart h.contDiff_right u
  obtain ⟨hoff, hlim⟩ :
      (∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ s, g s ≠ d (u + x) ∧ g s ≠ d (u - x)) ∧
        Tendsto (fun x => sweptAngle g (d (u + x)) - sweptAngle g (d (u - x))) (𝓝[>] 0)
          (𝓝 (2 * Real.pi * underSign γ δ s₀ u)) := by
    rcases htr.lt_or_gt with hneg | hpos
    · -- run the second loop backwards
      have hd' : HasDerivAt (fun t => d (-t)) (-planePart (deriv δ u)) (-u) := by
        simpa [Function.comp_def] using
          HasDerivAt.scomp (-u) (by simpa using hd) (hasDerivAt_neg (-u))
      obtain ⟨h1, h2⟩ := sweptAngle_jump (contDiff_planePart h.contDiff_left) hgper hd'
        (by simpa [g, d] using hx) (by simpa [g, d] using honly) (by
          rw [mul_neg, Complex.neg_im, him]; linarith)
      simp only [neg_add_rev, neg_neg, neg_sub] at h1 h2
      have hsub : ∀ x : ℝ, x - -u = u + x := fun x => by ring
      have hadd : ∀ x : ℝ, -x + u = u - x := fun x => by ring
      simp only [hsub, hadd] at h1 h2
      refine ⟨h1.mono fun x hx s => ⟨(hx s).2, (hx s).1⟩, ?_⟩
      simpa [underSign, hneg.not_gt] using h2.neg
    · obtain ⟨h1, h2⟩ := sweptAngle_jump (contDiff_planePart h.contDiff_left) hgper hd hx honly
        (him ▸ hpos)
      exact ⟨h1, by simpa [underSign, hpos] using h2⟩
  have hm : GaussIntegral.IsPole γ δ (-ez) u := GaussIntegral.isPole_neg_ez fun s e e' => by
    obtain ⟨k, rfl⟩ := honly s ((planePart_eq_iff _ _).2 ⟨e, e'⟩)
    have hk : γ (s₀ + k) = γ s₀ := by simpa using h.periodic_left.int_mul k s₀
    rwa [hk]
  have hcont : ContinuousAt (GaussIntegral.primitive γ δ (-ez)) u :=
    (GaussIntegral.hasDerivAt_primitive h.contDiff_left h.contDiff_right h.periodic_left
      h.apply_ne (by simp) hm).continuousAt
  have h0 : Tendsto (fun x => GaussIntegral.primitive γ δ (-ez) (u + x) -
      GaussIntegral.primitive γ δ (-ez) (u - x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := (hcont.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero u)).sub
      (hcont.comp_of_eq (continuousAt_const.sub continuousAt_id) (sub_zero u))
    simpa [Function.comp_def, Pi.sub_def] using this.tendsto
  have := h0.add (hlim.const_mul (-2 : ℝ))
  rw [show -4 * Real.pi * (underSign γ δ s₀ u : ℝ) =
    0 + -2 * (2 * Real.pi * underSign γ δ s₀ u) by ring]
  refine this.congr' (hoff.mono fun x hx => ?_)
  have h1 := GaussIntegral.primitive_ez_sub (δ := δ) (t := u + x) h.contDiff_left
    fun s e => (hx s).1 ((planePart_eq_iff _ _).2 e)
  have h2 := GaussIntegral.primitive_ez_sub (δ := δ) (t := u - x) h.contDiff_left
    fun s e => (hx s).2 ((planePart_eq_iff _ _).2 e)
  simp only [g, d, planePart] at h1 h2 ⊢
  linarith

/-- The Gauss integral of two disjoint loops whose shadows meet transversally is the sum of the
local writhes at the points where the second passes under the first. -/
theorem linkingNumber_eq_sum_underSign (h : AreDisjointLoops γ δ) {ι : Type*} [Fintype ι]
    (s u : ι → ℝ) (hu : ∀ c, u c ∈ Ico (0 : ℝ) 1) (hinj : Function.Injective u)
    (hx : ∀ c, γ (s c) 0 = δ (u c) 0 ∧ γ (s c) 1 = δ (u c) 1)
    (hlow : ∀ c, δ (u c) 2 < γ (s c) 2)
    (honly : ∀ c a, γ a 0 = δ (u c) 0 → γ a 1 = δ (u c) 1 → ∃ k : ℤ, a = s c + k)
    (hall : ∀ a b, γ a 0 = δ b 0 → γ a 1 = δ b 1 → δ b 2 < γ a 2 → ∃ c, ∃ k : ℤ, b = u c + k)
    (htr : ∀ c, Link.planeCross (deriv γ (s c) 0, deriv γ (s c) 1)
      (deriv δ (u c) 0, deriv δ (u c) 1) ≠ 0) :
    linkingNumber h = ∑ c,
      if 0 < Link.planeCross (deriv γ (s c) 0, deriv γ (s c) 1)
        (deriv δ (u c) 0, deriv δ (u c) 1) then (1 : ℤ) else -1 := by
  classical
  set J := fun t => ∫ x in (0 : ℝ)..1, GaussIntegral.density γ δ x t
  set P := GaussIntegral.primitive γ δ ez
  set K := fun t => ∫ x in (0 : ℝ)..t, J x
  set j := fun c => -4 * Real.pi * (underSign γ δ (s c) (u c) : ℝ)
  have hJ : Continuous J :=
    GaussIntegral.continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
  have hK : ∀ t, HasDerivAt K (J t) t := fun t => (hJ.integral_hasStrictDerivAt 0 t).hasDerivAt
  set Φ := fun t => P t - K t - ∑ c, j c * ⌊t - u c⌋
  -- away from the passages `P - K` has derivative zero
  have hP : ∀ t, (∀ c, ∀ k : ℤ, t ≠ u c + k) → HasDerivAt (fun x => P x - K x) 0 t := by
    intro t ht
    have hp : GaussIntegral.IsPole γ δ ez t := GaussIntegral.isPole_ez fun a e0 e1 => by
      rcases lt_trichotomy (γ a 2) (δ t 2) with hlt | heq | hgt
      · exact hlt
      · refine absurd ?_ (h.apply_ne a t)
        ext i; fin_cases i <;> assumption
      · obtain ⟨c, k, hk⟩ := hall a t e0 e1 hgt
        exact absurd hk (ht c k)
    exact ((GaussIntegral.hasDerivAt_primitive h.contDiff_left h.contDiff_right h.periodic_left
      h.apply_ne (by simp) hp).sub (hK t)).congr_deriv (sub_self _)
  have hconst : ∀ a b, (∀ t ∈ Ioo a b, ∀ c, ∀ k : ℤ, t ≠ u c + k) →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, P x - K x = P y - K y := fun a b hab x hx y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hP t (hab t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hP t (hab t ht)).deriv) hx hy
  have huu : ∀ c c', (∃ k : ℤ, u c - u c' = k) → c = c' := fun c c' ⟨k, hk⟩ => by
    obtain ⟨h1, h2⟩ := hu c
    obtain ⟨h3, h4⟩ := hu c'
    have : k = 0 := by
      have l1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have l2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    exact hinj (by rw [this, Int.cast_zero] at hk; linarith)
  -- `Φ` is constant near every point, that point left out
  have hloc : ∀ t, ∃ C, ∀ᶠ x in 𝓝[≠] t, Φ x = C := by
    intro t
    obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ x ∈ Ioo (t - ρ) (t + ρ), ∀ c,
        (¬ ∃ k : ℤ, t = u c + k) →
          ⌊x - u c⌋ = ⌊t - u c⌋ ∧ ∀ k : ℤ, x ≠ u c + k := by
      have hev : ∀ᶠ x in 𝓝 t, ∀ c, (¬ ∃ k : ℤ, t = u c + k) →
          ⌊x - u c⌋ = ⌊t - u c⌋ ∧ ∀ k : ℤ, x ≠ u c + k := by
        refine eventually_all.2 fun c => ?_
        by_cases hc : ∃ k : ℤ, t = u c + k
        · exact Eventually.of_forall fun _ hn => absurd hc hn
        have hlt : (⌊t - u c⌋ : ℝ) < t - u c := lt_of_le_of_ne (Int.floor_le _) fun e =>
          hc ⟨⌊t - u c⌋, by linarith⟩
        have hlt' := Int.lt_floor_add_one (t - u c)
        filter_upwards [Ioo_mem_nhds (show u c + ⌊t - u c⌋ < t by linarith)
          (show t < u c + ⌊t - u c⌋ + 1 by linarith)] with x hx _
        have hfl : ⌊x - u c⌋ = ⌊t - u c⌋ :=
          Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine ⟨hfl, fun k hk => ?_⟩
        have : ⌊x - u c⌋ = k := by rw [hk]; simp
        rw [hfl] at this
        rw [this] at hx
        linarith [hx.1]
      obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      exact ⟨ρ, hρ, fun x hx => hb x (by rwa [Real.ball_eq_Ioo])⟩
    by_cases hc : ∃ c, ∃ k : ℤ, t = u c + k
    · obtain ⟨c₀, k₀, ht⟩ := hc
      have hother : ∀ c, c ≠ c₀ → ¬ ∃ k : ℤ, t = u c + k := fun c hc ⟨k, hk⟩ =>
        hc (huu c c₀ ⟨k₀ - k, by push_cast; linarith⟩)
      set r := min ρ 1
      have hr : 0 < r := lt_min hρ one_pos
      have hin : ∀ x ∈ Ioo (t - r) (t + r), x ∈ Ioo (t - ρ) (t + ρ) := fun x hx =>
        ⟨by linarith [hx.1, min_le_left ρ 1], by linarith [hx.2, min_le_left ρ 1]⟩
      have hfree : ∀ x ∈ Ioo (t - r) (t + r), x ≠ t → ∀ c, ∀ k : ℤ, x ≠ u c + k := by
        intro x hx hxt c k hk
        by_cases hcc : c = c₀
        · subst hcc
          have l1 : ((k₀ - 1 : ℤ) : ℝ) < k := by
            push_cast; linarith [hx.1, min_le_right ρ 1]
          have l2 : (k : ℝ) < ((k₀ + 1 : ℤ) : ℝ) := by
            push_cast; linarith [hx.2, min_le_right ρ 1]
          have := Int.cast_lt.1 l1
          have := Int.cast_lt.1 l2
          obtain rfl : k = k₀ := by omega
          exact hxt (hk.trans ht.symm)
        · exact (hρ' x (hin x hx) c (hother c hcc)).2 k hk
      have hR := hconst t (t + r) fun x hx => hfree x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'
      have hL := hconst (t - r) t fun x hx => hfree x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne
      set a := t + r / 2
      set b := t - r / 2
      have ha : a ∈ Ioo t (t + r) := ⟨by simp [a, hr], by simp [a]; linarith⟩
      have hb : b ∈ Ioo (t - r) t := ⟨by simp [b]; linarith, by simp [b, hr]⟩
      have hjump : (P a - K a) - (P b - K b) = j c₀ := by
        have hperP : Function.Periodic P 1 := fun x => by
          simp only [P, GaussIntegral.primitive, h.periodic_right x]
        have hlim := primitive_ez_jump h ((planePart_eq_iff _ _).2 (hx c₀))
          (fun y hy => honly c₀ y ((planePart_eq_iff _ _).1 hy).1 ((planePart_eq_iff _ _).1 hy).2)
          (hlow c₀) (htr c₀)
        have hK0 : Tendsto (fun x => K (t + x) - K (t - x)) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          have := ((hK t).continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id)
            (add_zero t)).sub ((hK t).continuousAt.comp_of_eq
              (continuousAt_const.sub continuousAt_id) (sub_zero t))
          simpa [Function.comp_def, Pi.sub_def] using this.tendsto
        have hl := hlim.sub hK0
        rw [sub_zero] at hl
        refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
        filter_upwards [Ioo_mem_nhdsGT hr] with x hx
        have e1 := hR a ha (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have e2 := hL b hb (t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have p1 : P (t + x) = P (u c₀ + x) := by
          rw [ht, show u c₀ + k₀ + x = u c₀ + x + k₀ by ring]
          simpa using hperP.int_mul k₀ (u c₀ + x)
        have p2 : P (t - x) = P (u c₀ - x) := by
          rw [ht, show u c₀ + k₀ - x = u c₀ - x + k₀ by ring]
          simpa using hperP.int_mul k₀ (u c₀ - x)
        simp only [P] at e1 e2 p1 p2 ⊢
        linarith
      refine ⟨Φ a, ?_⟩
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Ioo_mem_nhds (show t - r < t by linarith) (show t < t + r by linarith)),
        self_mem_nhdsWithin] with x hx (hxt : x ≠ t)
      have hsum : ∀ y ∈ Ioo (t - r) (t + r), ∑ c, j c * (⌊y - u c⌋ : ℝ) =
          j c₀ * ⌊y - u c₀⌋ + ∑ c ∈ (Finset.univ : Finset ι).erase c₀,
            j c * (⌊t - u c⌋ : ℝ) := fun y hy => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
        congr 1
        exact Finset.sum_congr rfl fun c hc => by
          rw [(hρ' y (hin y hy) c (hother c (Finset.ne_of_mem_erase hc))).1]
      have hfa : ⌊a - u c₀⌋ = k₀ := Int.floor_eq_iff.2
        ⟨by linarith [ha.1], by linarith [ha.2, min_le_right ρ 1]⟩
      simp only [Φ]
      rw [hsum x hx, hsum a ⟨by linarith [ha.1], ha.2⟩, hfa]
      rcases hxt.lt_or_gt with hlt | hgt
      · have hfx : ⌊x - u c₀⌋ = k₀ - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hx.1, min_le_right ρ 1], by push_cast; linarith⟩
        rw [hfx, hL x ⟨hx.1, hlt⟩ b hb]
        push_cast
        linarith
      · have hfx : ⌊x - u c₀⌋ = k₀ := Int.floor_eq_iff.2
          ⟨by linarith, by linarith [hx.2, min_le_right ρ 1]⟩
        rw [hfx, hR x ⟨hgt, hx.2⟩ a ha]
    · push Not at hc
      have hn : ∀ c, ¬ ∃ k : ℤ, t = u c + k := fun c ⟨k, hk⟩ => hc c k hk
      refine ⟨Φ t, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      filter_upwards [Ioo_mem_nhds (show t - ρ < t by linarith) (show t < t + ρ by linarith)]
        with x hx
      simp only [Φ]
      rw [hconst _ _ (fun y hy c => (hρ' y hy c (hn c)).2) x hx t ⟨by linarith, by linarith⟩]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [(hρ' x hx c (hn c)).1]
  choose C hC using hloc
  have hCc : IsLocallyConstant C := (IsLocallyConstant.iff_eventually_eq C).2 fun t => by
    filter_upwards [(eventually_nhdsWithin_iff.1 (hC t)).eventually_nhds] with y hy
    rcases eq_or_ne y t with rfl | hyt
    · rfl
    · have h1 : ∀ᶠ x in 𝓝[≠] y, x ≠ t :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hyt)
      obtain ⟨x, hx1, hx2, hx3⟩ :=
        ((hC y).and ((eventually_nhdsWithin_of_eventually_nhds hy).and h1)).exists
      exact hx1.symm.trans (hx2 hx3)
  have hshift : Tendsto (fun x : ℝ => x + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_add_const (1 : ℝ)).tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  obtain ⟨t, h0, h1⟩ := ((hC 0).and (hshift.eventually (hC 1))).exists
  rw [← hCc.apply_eq_of_preconnectedSpace 0 1, ← h0] at h1
  have hJper : Function.Periodic J 1 := fun x => by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [GaussIntegral.density, GaussIntegral.periodic_deriv h.periodic_right x,
      h.periodic_right x]
  have hK1 : K (t + 1) = K t + K 1 := by
    have h2 := hJper.intervalIntegral_add_eq t 0
    rw [zero_add] at h2
    simp only [K]
    rw [← h2, intervalIntegral.integral_add_adjacent_intervals (hJ.intervalIntegrable _ _)
      (hJ.intervalIntegrable _ _)]
  have hfl : ∀ c, (⌊t + 1 - u c⌋ : ℝ) = ⌊t - u c⌋ + 1 := fun c => by
    rw [show t + 1 - u c = t - u c + 1 by ring, Int.floor_add_one]; push_cast; rfl
  have hP1 : P (t + 1) = P t := by
    simp only [P, GaussIntegral.primitive, h.periodic_right t]
  simp only [Φ, hK1, hP1, hfl, mul_add, mul_one, Finset.sum_add_distrib] at h1
  refine linkingNumber_eq_of_eq_intCast h ?_
  rw [gaussLinkingIntegral_eq_density, show (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    GaussIntegral.density γ δ y x) = K 1 from rfl, show K 1 = -∑ c, j c by linarith]
  simp only [j, underSign, pairPart, ← Finset.mul_sum, Int.cast_sum]
  field_simp
  congr!

end Port
