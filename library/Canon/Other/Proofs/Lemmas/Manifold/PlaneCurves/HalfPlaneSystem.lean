import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Semicircle
import Mathlib.Logic.Relation

/-!
# Disjoint arcs in the half plane deformed to semicircles

The ends of disjoint arcs in the closed half plane are not linked. A shift that keeps all heights
makes the arcs follow circles near their feet, a motion then carries them onto semicircles, and
interpolating the parameters finishes a deformation, through such systems with the same ends, to
the semicircles on the ends.

## Main declarations

* `Canon.PlaneCurves.IsArcSystem`: disjoint arcs in the half plane.
* `Canon.PlaneCurves.ArcFamily`: a family of such systems with fixed ends joins two of them.
* `Canon.PlaneCurves.IsArcSystem.mem_uIoo_iff`: the ends are not linked.
* `Canon.PlaneCurves.IsArcSystem.reflTransGen_semicircleArc`: the deformation to semicircles.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

variable {ι : Type*}

/-- Disjoint smooth embedded arcs in the closed half plane that meet the axis only at their
ends, transversally. -/
structure IsArcSystem (u : ι → ℝ → ℂ) : Prop where
  arc : ∀ i, IsHalfPlaneArc (u i)
  disjoint : Pairwise (Disjoint on fun i => u i '' Icc 0 1)

/-- A smooth family of systems of arcs with fixed ends leads from `u` to `v`. -/
def ArcFamily (u v : ι → ℝ → ℂ) : Prop :=
  ∃ F : ℝ → ι → ℝ → ℂ,
    (∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F q.1 i q.2) (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsArcSystem (F s)) ∧ (∀ s i, F s i 0 = u i 0 ∧ F s i 1 = u i 1) ∧
    (∀ i, EqOn (F 0 i) (u i) (Icc 0 1)) ∧ F 1 = v

/-- A family keeps the ends. -/
lemma ArcFamily.ends {u v : ι → ℝ → ℂ} (h : ArcFamily u v) (i : ι) :
    v i 0 = u i 0 ∧ v i 1 = u i 1 := by
  obtain ⟨F, -, -, he, -, rfl⟩ := h
  exact he 1 i

/-- A shift of the plane: a diffeomorphism that keeps all heights and fixes the axis. -/
structure IsShift (H : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ H
  exists_inverse : ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ LeftInverse G H ∧ RightInverse G H
  im_eq : ∀ z, (H z).im = z.im
  eq_self : ∀ z : ℂ, z.im = 0 → H z = z

namespace IsShift

variable {H : ℂ → ℂ}

lemma id : IsShift (fun z : ℂ => z) :=
  ⟨contDiff_id, ⟨fun z => z, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

lemma comp {H' : ℂ → ℂ} (h' : IsShift H') (h : IsShift H) : IsShift (H' ∘ H) := by
  obtain ⟨G, hG, hl, hr⟩ := h.exists_inverse
  obtain ⟨G', hG', hl', hr'⟩ := h'.exists_inverse
  exact ⟨h'.contDiff.comp h.contDiff, ⟨G ∘ G', hG.comp hG', hl'.comp hl, hr'.comp hr⟩,
    fun z => (h'.im_eq _).trans (h.im_eq z),
    fun z hz => by rw [comp_apply, h.eq_self z hz, h'.eq_self z hz]⟩

lemma injective (h : IsShift H) : Injective H :=
  let ⟨_, _, hl, _⟩ := h.exists_inverse
  hl.injective

lemma arc (h : IsShift H) {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) : IsHalfPlaneArc (H ∘ u) := by
  obtain ⟨G, hG, hl, -⟩ := h.exists_inverse
  exact hu.map h.contDiff hG hl (fun z hz => by rwa [h.im_eq]) fun z _ => .of_forall h.im_eq

lemma system (h : IsShift H) {u : ι → ℝ → ℂ} (hu : IsArcSystem u) :
    IsArcSystem fun i => H ∘ u i :=
  ⟨fun i => h.arc (hu.arc i), fun a b hab => by
    simp only [Function.onFun, image_comp]
    exact (hu.disjoint hab).image h.injective.injOn (subset_univ _) (subset_univ _)⟩

/-- Along every horizontal line a shift is increasing. -/
lemma re_lt (h : IsShift H) {x x' : ℝ} (hx : x < x') (y : ℝ) :
    (H ⟨x, y⟩).re < (H ⟨x', y⟩).re := by
  have hne : ∀ η : ℝ, (H ⟨x, η⟩).re ≠ (H ⟨x', η⟩).re := fun η e => by
    have := h.injective (Complex.ext e (by rw [h.im_eq, h.im_eq]))
    exact hx.ne (congrArg Complex.re this)
  have hc : ∀ a : ℝ, Continuous fun η : ℝ => (H ⟨a, η⟩).re := fun a =>
    continuous_re.comp (h.contDiff.continuous.comp (by
      rw [show Complex.mk a = fun η : ℝ => (a : ℂ) + η * I from
        funext fun η => mk_eq_add_mul_I a η]
      fun_prop))
  refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) (hne y)
  have h0 : (H ⟨x, 0⟩).re < (H ⟨x', 0⟩).re := by
    rw [h.eq_self _ rfl, h.eq_self _ rfl]; exact hx
  obtain ⟨η, -, he⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (0 : ℝ)) (mem_univ y)
    (hc x).continuousOn (hc x').continuousOn h0.le hlt.le
  exact hne η he

/-- A partial shift towards the identity carries systems of arcs to systems of arcs. -/
lemma system_interpolate (h : IsShift H) {u : ι → ℝ → ℂ} (hu : IsArcSystem u) {w : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) : IsArcSystem fun i t => (1 - w) • u i t + w • H (u i t) := by
  set K : ℂ → ℂ := fun z => (1 - w) • z + w • H z with hK
  have hKs : ContDiff ℝ ∞ K := (contDiff_id.const_smul _).add (h.contDiff.const_smul _)
  have him : ∀ z, (K z).im = z.im := fun z => by
    simp [hK, h.im_eq]; ring
  have hinj : Injective K := fun z z' e => by
    have e' : z.im = z'.im := by rw [← him z, e, him z']
    refine Complex.ext ?_ e'
    by_contra hne
    have key : ∀ x x' y : ℝ, x < x' → (K ⟨x, y⟩).re < (K ⟨x', y⟩).re := fun x x' y hx => by
      have := h.re_lt hx y
      simp only [hK, add_re, smul_re, smul_eq_mul]
      rcases hw.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [mul_lt_mul_of_pos_left this h0,
          mul_nonneg (sub_nonneg.2 hw.2) (sub_nonneg.2 hx.le)]
    have ez : K z = K ⟨z.re, z.im⟩ := rfl
    have ez' : K z' = K ⟨z'.re, z.im⟩ := by rw [e']
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := key _ _ z.im hlt
      rw [← ez, ← ez', e] at this
      exact lt_irrefl _ this
    · have := key _ _ z.im hlt
      rw [← ez, ← ez', e] at this
      exact lt_irrefl _ this
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · obtain ⟨U, hU, hsub, hus⟩ := (hu.arc i).smooth
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (K ∘ u i)
        ((1 - w) • deriv (u i) t + w • fderiv ℝ H (u i t) (deriv (u i) t)) t := fun t ht =>
      (((hu.arc i).hasDerivAt ht).const_smul (1 - w)).add
        (((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((hu.arc i).hasDerivAt ht)).const_smul w)
    have himd : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (K ∘ u i) t).im = (deriv (u i) t).im := fun t ht => by
      refine (imCLM.hasFDerivAt.comp_hasDerivAt t ((hd t ht).differentiableAt.hasDerivAt)).unique ?_
      have e : imCLM ∘ K ∘ u i = imCLM ∘ u i := funext fun s => him _
      rw [e]
      exact imCLM.hasFDerivAt.comp_hasDerivAt t ((hu.arc i).hasDerivAt ht)
    refine ⟨⟨U, hU, hsub, hKs.comp_contDiffOn hus⟩, fun t ht e => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hy : (deriv (u i) t).im = 0 := by rw [← himd t ht]; exact e ▸ Complex.zero_im
      have hx : (deriv (u i) t).re ≠ 0 := fun hx =>
        (hu.arc i).deriv_ne t ht (Complex.ext hx hy)
      have hv : deriv (u i) t = (deriv (u i) t).re • (1 : ℂ) :=
        Complex.ext (by simp) (by simp [hy])
      have e1 : deriv (K ∘ u i) t =
          (deriv (u i) t).re • ((1 - w) • (1 : ℂ) + w • fderiv ℝ H (u i t) 1) := by
        rw [(hd t ht).deriv]
        conv_lhs => rw [hv, map_smul]
        rw [smul_add, smul_comm (1 - w), smul_comm w]
      have hpos : 0 < ((1 - w) • (1 : ℂ) + w • fderiv ℝ H (u i t) 1).re := by
        set z := u i t
        have hline : HasDerivAt (fun r : ℝ => (H ⟨r, z.im⟩).re) (fderiv ℝ H z 1).re z.re := by
          have e : (fun r : ℝ => (⟨r, z.im⟩ : ℂ)) = fun r : ℝ => (r : ℂ) + (z.im : ℂ) * I :=
            funext fun r => mk_eq_add_mul_I _ _
          have hl : HasDerivAt (fun r : ℝ => (⟨r, z.im⟩ : ℂ)) 1 z.re := by
            rw [e]; exact ((hasDerivAt_id' z.re).ofReal_comp).add_const _
          exact reCLM.hasFDerivAt.comp_hasDerivAt z.re
            ((h.contDiff.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.re hl)
        have hmono : StrictMono fun r : ℝ => (H ⟨r, z.im⟩).re := fun a b hab => h.re_lt hab _
        have hnn : 0 ≤ (fderiv ℝ H z 1).re := hline.deriv ▸ hmono.monotone.deriv_nonneg
        have hne : (fderiv ℝ H z 1).re ≠ 0 := by
          intro h0
          obtain ⟨G, hG, hl, -⟩ := h.exists_inverse
          have h1 : fderiv ℝ H z 1 = 0 := by
            refine Complex.ext h0 ?_
            have := (imCLM.hasFDerivAt.comp z (h.contDiff.differentiable (by simp) z).hasFDerivAt)
            rw [show imCLM ∘ H = imCLM from funext h.im_eq] at this
            simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (this.unique imCLM.hasFDerivAt)
          have h2 := ((hG.differentiable (by simp) (H z)).hasFDerivAt.comp z
            (h.contDiff.differentiable (by simp) z).hasFDerivAt)
          rw [show G ∘ H = _root_.id from funext hl] at h2
          have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (h2.unique (hasFDerivAt_id z))
          simp [h1] at this
        simp only [add_re, smul_re, one_re, smul_eq_mul, mul_one]
        rcases hw.1.eq_or_lt with h0 | h0
        · simp [← h0]
        · nlinarith [mul_pos h0 (lt_of_le_of_ne hnn (Ne.symm hne)), hw.2]
      change deriv (K ∘ u i) t = 0 at e
      rw [e1, smul_eq_zero] at e
      rcases e with e | e
      · exact hx e
      · rw [e] at hpos; simp at hpos
    · exact fun s hs t ht e => (hu.arc i).injOn hs ht (hinj e)
    · exact fun t ht => (him _).symm ▸ (hu.arc i).im_pos t ht
    · exact (him _).trans (hu.arc i).im_zero
    · exact (him _).trans (hu.arc i).im_one
    · exact (himd 0 (left_mem_Icc.2 zero_le_one)).symm ▸ (hu.arc i).transverse_zero
    · exact (himd 1 (right_mem_Icc.2 zero_le_one)).symm ▸ (hu.arc i).transverse_one
  · simp only [Function.onFun]
    rw [show (fun t => K (u a t)) = K ∘ u a from rfl, show (fun t => K (u b t)) = K ∘ u b from rfl,
      image_comp, image_comp]
    exact (hu.disjoint hab).image hinj.injOn (subset_univ _) (subset_univ _)

end IsShift

namespace IsArcSystem

variable {u : ι → ℝ → ℂ}

/-- A shifted system is joined to the system by a family. -/
lemma arcFamily_shift (hu : IsArcSystem u) {H : ℂ → ℂ} (hH : IsShift H) :
    ArcFamily u fun i => H ∘ u i := by
  let β := Real.smoothTransition
  refine ⟨fun s i t => (1 - β s) • u i t + β s • H (u i t), fun i => ?_,
    fun s => hH.system_interpolate hu
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun s i => ?_, fun i t _ => ?_, funext fun i => funext fun t => ?_⟩
  · obtain ⟨U, -, hsub, hus⟩ := (hu.arc i).smooth
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => u i q.2) (univ ×ˢ Icc 0 1) :=
      hus.comp contDiff_snd.contDiffOn fun q hq => hsub hq.2
    have hβ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => β q.1) (univ ×ˢ Icc 0 1) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    exact ((contDiffOn_const.sub hβ).smul h2).add (hβ.smul (hH.contDiff.comp_contDiffOn h2))
  · simp only [hH.eq_self _ (hu.arc i).im_zero, hH.eq_self _ (hu.arc i).im_one, ← add_smul,
      sub_add_cancel, one_smul, and_self]
  · simp [β]
  · simp [β]

/-- The end of an arc as a real number. -/
lemma ofReal_re_end (hu : IsArcSystem u) (i : ι) :
    ((u i 0).re : ℂ) = u i 0 ∧ ((u i 1).re : ℂ) = u i 1 :=
  ⟨Complex.ext (by simp) (by simp [(hu.arc i).im_zero]),
    Complex.ext (by simp) (by simp [(hu.arc i).im_one])⟩

lemma re_zero_ne_re_one (hu : IsArcSystem u) (i : ι) : (u i 0).re ≠ (u i 1).re := fun e =>
  zero_ne_one ((hu.arc i).injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by rw [← (hu.ofReal_re_end i).1, e, (hu.ofReal_re_end i).2]))

/-- The places of the ends are different. -/
lemma re_end_injective (hu : IsArcSystem u) :
    Injective fun p : ι × Bool => (u p.1 (cond p.2 1 0)).re := by
  intro p q e
  have hI : ∀ b : Bool, cond b (1 : ℝ) 0 ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
  have hr : ∀ p : ι × Bool, ((u p.1 (cond p.2 1 0)).re : ℂ) = u p.1 (cond p.2 1 0) := fun p => by
    cases p.2
    exacts [(hu.ofReal_re_end _).1, (hu.ofReal_re_end _).2]
  have e' : u p.1 (cond p.2 1 0) = u q.1 (cond q.2 1 0) := by
    rw [← hr p, ← hr q]; exact congrArg Complex.ofReal e
  have hi : p.1 = q.1 := by
    by_contra hne
    exact disjoint_left.1 (hu.disjoint hne) (mem_image_of_mem _ (hI p.2))
      (e' ▸ mem_image_of_mem _ (hI q.2))
  rw [hi] at e'
  have := (hu.arc q.1).injOn (hI _) (hI _) e'
  refine Prod.ext hi ?_
  cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq] at this ⊢

/-- Near its feet every arc of a shifted copy follows the circle on its ends. -/
lemma exists_shift_feet [Finite ι] (hu : IsArcSystem u) :
    ∃ H, IsShift H ∧ ∀ i, ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∀ᶠ t in 𝓝 t₀,
      ‖H (u i t) - ((((u i 0).re + (u i 1).re) / 2 : ℝ) : ℂ)‖ = |(u i 0).re - (u i 1).re| / 2 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set m : ι → ℝ := fun i => ((u i 0).re + (u i 1).re) / 2
  set x : ι × Bool → ℝ := fun p => (u p.1 (cond p.2 1 0)).re
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ p q : ι × Bool, p ≠ q → 2 * ε ≤ |x p - x q| := by
    set P := (Finset.univ : Finset ((ι × Bool) × (ι × Bool))).filter fun r => r.1 ≠ r.2
    rcases P.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun p q hpq => ?_⟩
      have hmem : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ (p, q), hpq⟩
      simp [h] at hmem
    · obtain ⟨r, hr, hmin⟩ := P.exists_min_image (fun r => |x r.1 - x r.2|) h
      refine ⟨|x r.1 - x r.2| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 fun e =>
        (Finset.mem_filter.1 hr).2 (hu.re_end_injective e))), fun p q hpq => ?_⟩
      have := hmin (p, q) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq⟩)
      linarith
  suffices h : ∀ A : Finset (ι × Bool), ∃ H, IsShift H ∧ ∀ p ∈ A,
      ∀ᶠ t in 𝓝 (cond p.2 1 0 : ℝ), ‖H (u p.1 t) - m p.1‖ = |x p - m p.1| by
    obtain ⟨H, hH, hp⟩ := h Finset.univ
    refine ⟨H, hH, fun i t₀ ht₀ => ?_⟩
    rcases ht₀ with rfl | rfl
    · refine (hp (i, false) (Finset.mem_univ _)).mono fun t ht => ht.trans ?_
      simp only [x, m, cond_false]
      rw [show (u i 0).re - ((u i 0).re + (u i 1).re) / 2 = ((u i 0).re - (u i 1).re) / 2 by ring,
        abs_div, abs_two]
    · refine (hp (i, true) (Finset.mem_univ _)).mono fun t ht => ht.trans ?_
      simp only [x, m, cond_true]
      rw [show (u i 1).re - ((u i 0).re + (u i 1).re) / 2 = -(((u i 0).re - (u i 1).re) / 2) by ring,
        abs_neg, abs_div, abs_two]
  intro A
  induction A using Finset.induction with
  | empty => exact ⟨_, IsShift.id, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert p A hpA ih =>
    obtain ⟨H, hH, hA⟩ := ih
    have hI : ∀ b : Bool, cond b (1 : ℝ) 0 ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
    have hfix : ∀ q : ι × Bool, H (u q.1 (cond q.2 1 0)) = u q.1 (cond q.2 1 0) := fun q =>
      hH.eq_self _ (by cases q.2; exacts [(hu.arc _).im_zero, (hu.arc _).im_one])
    have hm : (H (u p.1 (cond p.2 1 0))).re ≠ m p.1 := by
      rw [hfix]
      intro e
      refine hu.re_zero_ne_re_one p.1 ?_
      cases hb : p.2 <;> simp [hb, m] at e <;> linarith
    obtain ⟨H', G', hH', hG', hl, hr, him, hax, hfar, hg⟩ := exists_diffeomorph_foot
      (hH.arc (hu.arc p.1)) (t₀ := cond p.2 1 0) (by cases p.2 <;> simp) (m := m p.1) hm hε
    simp only [comp_apply, hfix] at hfar hg
    refine ⟨H' ∘ H, IsShift.comp ⟨hH', ⟨G', hG', hl, hr⟩, him, hax⟩ hH, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hg
    · have hne : q ≠ p := fun e => hpA (e ▸ hq)
      have hc : ContinuousAt (fun t => |(H (u q.1 t)).re - x p|) (cond q.2 1 0) :=
        ((continuous_re.continuousAt.comp (hH.contDiff.continuous.continuousAt.comp
          ((hu.arc q.1).contDiffAt (hI _)).continuousAt)).sub continuousAt_const).abs
      have hfar' : ε < |(H (u q.1 (cond q.2 1 0))).re - x p| := by
        rw [hfix]
        exact lt_of_lt_of_le (by linarith) (hsep q p hne)
      filter_upwards [hA q hq, hc.eventually (lt_mem_nhds hfar')] with t ht ht'
      rw [comp_apply, hfar _ ht'.le]
      exact ht

/-- An arc with feet on the circle on its ends is carried onto the semicircle by a motion. -/
lemma exists_motion_semicircle_image (hu : IsArcSystem u) (i : ι)
    (hfeet : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∀ᶠ t in 𝓝 t₀,
      ‖u i t - ((((u i 0).re + (u i 1).re) / 2 : ℝ) : ℂ)‖ = |(u i 0).re - (u i 1).re| / 2) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ upperHalfSet ∧
      (∀ τ, ∀ z ∉ K, T.toFun τ z = z) ∧ T.toFun 1 '' (u i '' Icc 0 1) =
        semicircle (((u i 0).re + (u i 1).re) / 2) (|(u i 0).re - (u i 1).re| / 2) := by
  obtain ⟨e0, e1⟩ := hu.ofReal_re_end i
  refine (hu.arc i).exists_motion_semicircle' (half_pos (abs_pos.2
    (sub_ne_zero.2 (hu.re_zero_ne_re_one i)))) ?_ ((hfeet 0 (.inl rfl)).filter_mono
      nhdsWithin_le_nhds) ((hfeet 1 (.inr rfl)).filter_mono nhdsWithin_le_nhds)
  rcases le_total (u i 0).re (u i 1).re with h | h
  · refine .inl ⟨?_, ?_⟩ <;> rw [abs_of_nonpos (sub_nonpos.2 h)]
    · conv_lhs => rw [← e0]
      exact congrArg _ (by ring)
    · conv_lhs => rw [← e1]
      exact congrArg _ (by ring)
  · refine .inr ⟨?_, ?_⟩ <;> rw [abs_of_nonneg (sub_nonneg.2 h)]
    · conv_lhs => rw [← e0]
      exact congrArg _ (by ring)
    · conv_lhs => rw [← e1]
      exact congrArg _ (by ring)

/-- A motion with compact support in the open half plane carries systems to systems. -/
lemma map_motion (hu : IsArcSystem u) {T : LinkMotion 𝓘(ℝ, ℂ) ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ upperHalfSet) (hfix : ∀ τ, ∀ z ∉ K, T.toFun τ z = z) (τ : ℝ) :
    IsArcSystem fun i => T.toFun τ ∘ u i :=
  ⟨fun i => (hu.arc i).map_motion hK hKH hfix τ, fun a b hab => by
    simp only [Function.onFun, image_comp]
    exact (hu.disjoint hab).image (LeftInverse.injective (T.left_inv τ)).injOn (subset_univ _)
      (subset_univ _)⟩

/-- The ends of two arcs of a system are not linked. -/
theorem mem_uIoo_iff [Finite ι] (hu : IsArcSystem u) {i j : ι} (hij : i ≠ j) :
    (u j 0).re ∈ uIoo (u i 0).re (u i 1).re ↔ (u j 1).re ∈ uIoo (u i 0).re (u i 1).re := by
  obtain ⟨H, hH, hfeet⟩ := hu.exists_shift_feet
  have h0 : ∀ k, H (u k 0) = u k 0 ∧ H (u k 1) = u k 1 := fun k =>
    ⟨hH.eq_self _ (hu.arc k).im_zero, hH.eq_self _ (hu.arc k).im_one⟩
  obtain ⟨T, K, hK, hKH, hfix, himg⟩ := (hH.system hu).exists_motion_semicircle_image i
    fun t₀ ht₀ => by simpa [h0] using hfeet i t₀ ht₀
  simp only [comp_apply, (h0 i).1, (h0 i).2] at himg
  have hw := (hH.system hu).map_motion hK hKH hfix 1
  set a := (u i 0).re
  set b := (u i 1).re
  set w := T.toFun 1 ∘ H ∘ u j
  have hwarc : IsHalfPlaneArc w := hw.arc j
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t - (((a + b) / 2 : ℝ) : ℂ)‖ ≠ |a - b| / 2 := fun t ht e => by
    refine disjoint_left.1 (hw.disjoint hij.symm) (mem_image_of_mem _ ht) ?_
    show w t ∈ (T.toFun 1 ∘ H ∘ u i) '' Icc 0 1
    rw [show (T.toFun 1 ∘ H ∘ u i) '' Icc 0 1 = T.toFun 1 '' ((fun t => H (u i t)) '' Icc 0 1) from
      image_comp _ _ _, himg]
    refine ⟨?_, e⟩
    rcases ht.1.eq_or_lt with r | r
    · rw [← r]; exact hwarc.im_zero.ge
    rcases ht.2.eq_or_lt with r' | r'
    · rw [r']; exact hwarc.im_one.ge
    · exact (hwarc.im_pos t ⟨r, r'⟩).le
  have key : ∀ t : ℝ, t = 0 ∨ t = 1 →
      ((u j t).re ∈ uIoo a b ↔ ‖w t - (((a + b) / 2 : ℝ) : ℂ)‖ < |a - b| / 2) := fun t ht => by
    have him : (u j t).im = 0 := by rcases ht with rfl | rfl; exacts
      [(hu.arc j).im_zero, (hu.arc j).im_one]
    have hwt : w t = u j t := by
      show T.toFun 1 (H (u j t)) = _
      rw [hH.eq_self _ him]
      exact hfix 1 _ fun h => absurd (hKH h) (not_lt.2 him.le)
    rw [hwt, ← re_add_im (u j t), him, ofReal_zero, zero_mul, add_zero, ← ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ofReal_re, abs_lt]
    simp only [uIoo, mem_Ioo]
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [key 0 (.inl rfl), key 1 (.inr rfl)]
  exact hwarc.norm_lt_iff hne (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- An arc of a system with no other end between its own is pushed into the axis with fixed ends,
away from the other arcs. -/
theorem exists_homotopy_axis [Finite ι] (hu : IsArcSystem u) (i : ι)
    (hin : ∀ j, j ≠ i → (u j 0).re ∉ uIoo (u i 0).re (u i 1).re) :
    ∃ Z : ℝ × ℝ → ℂ, ContinuousOn Z (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Z (0, t) = u i t ∧ (Z (1, t)).im = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Z (s, 0) = u i 0 ∧ Z (s, 1) = u i 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ (Z q).im ∧
        ((Z q).im = 0 → (Z q).re ∈ uIcc (u i 0).re (u i 1).re) ∧
        ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, Z q ≠ u j t := by
  obtain ⟨H, hH, hfeet⟩ := hu.exists_shift_feet
  have h0 : ∀ k, H (u k 0) = u k 0 ∧ H (u k 1) = u k 1 := fun k =>
    ⟨hH.eq_self _ (hu.arc k).im_zero, hH.eq_self _ (hu.arc k).im_one⟩
  obtain ⟨T, K, hK, hKH, hfix, himg⟩ := (hH.system hu).exists_motion_semicircle_image i
    fun t₀ ht₀ => by simpa [h0] using hfeet i t₀ ht₀
  simp only [comp_apply, (h0 i).1, (h0 i).2] at himg
  have hw := (hH.system hu).map_motion hK hKH hfix 1
  obtain ⟨G, hG, hGl, hGr⟩ := hH.exists_inverse
  set a := (u i 0).re
  set b := (u i 1).re
  set Φ := T.toFun 1 ∘ H
  set Ψ := G ∘ T.invFun 1
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z => by simp [Ψ, Φ, T.left_inv 1, hGl z]
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z => by simp [Ψ, Φ, T.right_inv 1, hGr _]
  have hlow : ∀ z : ℂ, z.im ≤ 0 → (Φ z).im = z.im ∧ (z.im = 0 → Φ z = z) := fun z hz => by
    have h : Φ z = H z := hfix 1 _ fun h => absurd (hKH h) (not_lt.2 ((hH.im_eq z).trans_le hz))
    exact ⟨by rw [h, hH.im_eq], fun hz0 => by rw [h, hH.eq_self z hz0]⟩
  have hΨreal : ∀ z : ℂ, z.im = 0 → Ψ z = z := fun z hz => by
    conv_lhs => rw [← (hlow z hz.le).2 hz]
    exact hΨΦ z
  have hΨpos : ∀ z : ℂ, 0 < z.im → 0 < (Ψ z).im := fun z hz => by
    by_contra hle
    have h := (hlow _ (not_lt.1 hle)).1
    rw [hΦΨ] at h
    exact hle (h ▸ hz)
  set w : ℝ → ℂ := fun t => Φ (u i t)
  have hwm : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ semicircle ((a + b) / 2) (|a - b| / 2) := fun t ht =>
    himg ▸ mem_image_of_mem _ (mem_image_of_mem _ ht)
  have hwe : w 0 = u i 0 ∧ w 1 = u i 1 :=
    ⟨(hlow _ (hu.arc i).im_zero.le).2 (hu.arc i).im_zero,
      (hlow _ (hu.arc i).im_one.le).2 (hu.arc i).im_one⟩
  set Y : ℝ × ℝ → ℂ := fun q => ((w q.2).re : ℂ) + (((1 - q.1) * (w q.2).im : ℝ) : ℂ) * I
  have hYim : ∀ q, (Y q).im = (1 - q.1) * (w q.2).im := fun q => by simp [Y]
  have hYre : ∀ q, (Y q).re = (w q.2).re := fun q => by simp [Y]
  have hYm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (Y q).im ∧ ‖Y q - (((a + b) / 2 : ℝ) : ℂ)‖ ≤ |a - b| / 2 := by
    rintro q ⟨hs, ht⟩
    obtain ⟨h1, h2⟩ := hwm q.2 ht
    refine ⟨by rw [hYim]; exact mul_nonneg (sub_nonneg.2 hs.2) h1, h2 ▸ ?_⟩
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, hYre, hYim]
    nlinarith [mul_le_of_le_one_left h1 (show 1 - q.1 ≤ 1 by linarith [hs.1]),
      mul_nonneg (sub_nonneg.2 hs.2) h1]
  have hΨc : Continuous Ψ := hG.continuous.comp (T.contMDiff_invFun_apply 1).continuous
  have hwc : ContinuousOn w (Icc 0 1) :=
    ((T.contMDiff_toFun_apply 1).continuous.comp hH.contDiff.continuous).comp_continuousOn
      (hu.arc i).continuousOn
  refine ⟨fun q => Ψ (Y q), hΨc.comp_continuousOn ?_, fun t ht => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩,
    fun q hq => ?_⟩ <;> (try dsimp only)
  · have hw2 : ContinuousOn (fun q : ℝ × ℝ => w q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hwc.comp continuous_snd.continuousOn fun q hq => hq.2
    exact (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hw2)).add
      ((continuous_ofReal.comp_continuousOn ((continuousOn_const.sub
        continuous_fst.continuousOn).mul (continuous_im.comp_continuousOn hw2))).mul
          continuousOn_const)
  · rw [show Y (0, t) = w t from Complex.ext (by simp [hYre]) (by simp [hYim])]
    exact hΨΦ _
  · rw [hΨreal _ (by simp [hYim])]
    simp [hYim]
  · rw [show Y (s, 0) = u i 0 from Complex.ext (by simp [hYre, hwe.1])
      (by simp [hYim, hwe.1, (hu.arc i).im_zero]), hΨreal _ (hu.arc i).im_zero]
  · rw [show Y (s, 1) = u i 1 from Complex.ext (by simp [hYre, hwe.2])
      (by simp [hYim, hwe.2, (hu.arc i).im_one]), hΨreal _ (hu.arc i).im_one]
  obtain ⟨hY0, hY1⟩ := hYm q hq
  refine ⟨?_, fun h => ?_, fun j hj t ht e => ?_⟩
  · rcases hY0.eq_or_lt with h | h
    · rw [hΨreal _ h.symm]; exact hY0
    · exact (hΨpos _ h).le
  · have hY : (Y q).im = 0 := hY0.eq_or_lt.elim Eq.symm fun h' => absurd h (hΨpos _ h').ne'
    rw [hΨreal _ hY]
    have h' := (abs_re_le_norm (Y q - (((a + b) / 2 : ℝ) : ℂ))).trans hY1
    rw [sub_re, ofReal_re, abs_le] at h'
    rw [mem_uIcc]
    rcases le_total a b with hle | hle
    · left; rw [abs_of_nonpos (sub_nonpos.2 hle)] at h'; constructor <;> linarith
    · right; rw [abs_of_nonneg (sub_nonneg.2 hle)] at h'; constructor <;> linarith
  · have hne : ∀ r ∈ Icc (0 : ℝ) 1, ‖Φ (u j r) - (((a + b) / 2 : ℝ) : ℂ)‖ ≠ |a - b| / 2 :=
      fun r hr e' => by
      have hmem : T.toFun 1 (H (u j r)) ∈ semicircle ((a + b) / 2) (|a - b| / 2) := by
        refine ⟨?_, e'⟩
        rcases hr.1.eq_or_lt with r' | r'
        · rw [← r']; exact (hw.arc j).im_zero.ge
        rcases hr.2.eq_or_lt with r'' | r''
        · rw [r'']; exact (hw.arc j).im_one.ge
        · exact ((hw.arc j).im_pos r ⟨r', r''⟩).le
      rw [← himg] at hmem
      obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := hmem
      exact disjoint_left.1 (hw.disjoint hj.symm) (mem_image_of_mem _ hv) ⟨r, hr, hv'.symm⟩
    have hlt : ‖Φ (u j t) - (((a + b) / 2 : ℝ) : ℂ)‖ < |a - b| / 2 := by
      refine lt_of_le_of_ne ?_ (hne t ht)
      rw [← e, hΦΨ]
      exact hY1
    have hlt0 := ((hw.arc j).norm_lt_iff hne ht (left_mem_Icc.2 zero_le_one)).1 hlt
    change ‖Φ (u j 0) - (((a + b) / 2 : ℝ) : ℂ)‖ < |a - b| / 2 at hlt0
    rw [(hlow _ (hu.arc j).im_zero.le).2 (hu.arc j).im_zero] at hlt0
    have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hlt0)
    simp only [sub_re, ofReal_re] at h1
    refine hin j hj ?_
    simp only [uIoo, mem_Ioo]
    rcases le_total a b with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 hle)] at h1
      rw [min_eq_left hle, max_eq_right hle]
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1
      rw [min_eq_right hle, max_eq_left hle]
      constructor <;> linarith

/-- Semicircles on points in the order of the ends of a system form a system. -/
lemma semicircles_of_order [Finite ι] (hu : IsArcSystem u) {x : ι × Bool → ℝ}
    (hx : ∀ p q, (u p.1 (cond p.2 1 0)).re < (u q.1 (cond q.2 1 0)).re → x p < x q) :
    IsArcSystem fun i => semicircleArc (x (i, false)) (x (i, true)) := by
  set y : ι × Bool → ℝ := fun p => (u p.1 (cond p.2 1 0)).re
  have hne : ∀ p q, p ≠ q → x p ≠ x q := fun p q hpq e => by
    rcases lt_or_gt_of_ne (hu.re_end_injective.ne hpq) with h | h
    exacts [(hx p q h).ne e, (hx q p h).ne' e]
  have hlt : ∀ p q, x p < x q ↔ y p < y q := fun p q => by
    refine ⟨fun h => ?_, hx p q⟩
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · exact h.ne (by rw [hu.re_end_injective e])
    · exact lt_asymm h (hx q p e)
  have hmem : ∀ p q r, x p ∈ uIoo (x q) (x r) ↔ y p ∈ uIoo (y q) (y r) := fun p q r => by
    simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff, hlt]
  refine ⟨fun i => isHalfPlaneArc_semicircleArc (hne _ _ (by simp)), fun i j hij => ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  refine semicircleArc_ne (hne _ _ ?_) (hne _ _ ?_) (hne _ _ ?_) (hne _ _ ?_) ?_ hs ht e.symm
  all_goals first
    | exact fun h => hij (congrArg Prod.fst h).symm
    | rw [hmem, hmem]; exact hu.mem_uIoo_iff hij

/-- The semicircles on the ends of a system form a system. -/
lemma semicircles [Finite ι] (hu : IsArcSystem u) :
    IsArcSystem fun i => semicircleArc (u i 0).re (u i 1).re :=
  hu.semicircles_of_order (x := fun p => (u p.1 (cond p.2 1 0)).re) fun _ _ h => h

end IsArcSystem

/-- An arc that runs on the semicircle on its ends passes through its points with positive
speed. -/
lemma IsHalfPlaneArc.param_spec {w : ℝ → ℂ} (hw : IsHalfPlaneArc w) {a b : ℝ} (hab : a ≠ b)
    (h0 : w 0 = a) (h1 : w 1 = b)
    (hmem : MapsTo w (Icc 0 1) (semicircle ((a + b) / 2) (|a - b| / 2))) :
    ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ (semicircleParam a b ∘ w) U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (semicircleParam a b ∘ w) t := by
  obtain ⟨U₁, hU₁, hsub, hwU⟩ := hw.smooth
  obtain ⟨V, hV, hsV, hVs⟩ := exists_contDiffOn_semicircleParam hab
  have hθ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (semicircleParam a b ∘ w) t := fun t ht =>
    (hVs.contDiffAt (hV.mem_nhds (hsV (hmem ht)))).comp t (hw.contDiffAt ht)
  set θ := semicircleParam a b ∘ w with hθdef
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, semicircleArc a b (θ t) = w t := fun t ht =>
    (semicircleArc_param hab (hmem ht)).2
  have hinj : InjOn θ (Icc 0 1) := fun s hs t ht e =>
    hw.injOn hs ht (by rw [← hback s hs, e, hback t ht])
  have e0 : θ 0 = 0 := by
    rw [hθdef, comp_apply, h0, ← semicircleArc_zero (a := a) (b := b),
      semicircleParam_arc hab (left_mem_Icc.2 zero_le_one)]
  have e1 : θ 1 = 1 := by
    rw [hθdef, comp_apply, h1, ← semicircleArc_one (a := a) (b := b),
      semicircleParam_arc hab (right_mem_Icc.2 zero_le_one)]
  have hmono : StrictMonoOn θ (Icc 0 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [e0, e1]; exact zero_le_one)
      (fun t ht => (hθ t ht).continuousAt.continuousWithinAt) hinj
  refine ⟨U₁ ∩ w ⁻¹' V, hwU.continuousOn.isOpen_inter_preimage hU₁ hV,
    fun t ht => ⟨hsub ht, hsV (hmem ht)⟩,
    hVs.comp (hwU.mono inter_subset_left) fun _ ht => ht.2, fun t ht => ?_⟩
  have hd : HasDerivWithinAt θ (deriv θ t) (Icc 0 1) t :=
    ((hθ t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
  have hnn : 0 ≤ deriv θ t :=
    hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht) ▸ hmono.monotoneOn.derivWithin_nonneg
  refine lt_of_le_of_ne hnn fun e => hw.deriv_ne t ht ?_
  rw [← e] at hd
  have h := ((hasDerivAt_semicircleArc (a := a) (b := b) (θ t)).scomp_hasDerivWithinAt t hd)
  rw [zero_smul] at h
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (hw.hasDerivAt ht).hasDerivWithinAt
    (h.congr (fun s hs => (hback s hs).symm) (hback t ht).symm)

namespace IsArcSystem

variable {u : ι → ℝ → ℂ}

/-- A system that runs on the semicircles on its ends is joined to them by a family. -/
lemma arcFamily_param [Finite ι] (hu : IsArcSystem u) (hmem : ∀ i, MapsTo (u i) (Icc 0 1)
      (semicircle (((u i 0).re + (u i 1).re) / 2) (|(u i 0).re - (u i 1).re| / 2))) :
    ArcFamily u fun i => semicircleArc (u i 0).re (u i 1).re := by
  have hab := hu.re_zero_ne_re_one
  set a := fun i => (u i 0).re
  set b := fun i => (u i 1).re
  choose U hU hsub hθs hθd using fun i =>
    (hu.arc i).param_spec (hab i) (hu.ofReal_re_end i).1.symm (hu.ofReal_re_end i).2.symm (hmem i)
  set θ := fun i => semicircleParam (a i) (b i) ∘ u i
  let β := Real.smoothTransition
  set κ : ℝ → ι → ℝ → ℝ := fun s i t => (1 - β s) * θ i t + β s * t with hκ
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθI : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, θ i t ∈ Icc (0 : ℝ) 1 := fun i t ht =>
    (semicircleArc_param (hab i) (hmem i ht)).1
  have hθ0 : ∀ i, θ i 0 = 0 ∧ θ i 1 = 1 := fun i => by
    simp only [θ, comp_apply]
    rw [← (hu.ofReal_re_end i).1, ← (hu.ofReal_re_end i).2]
    exact ⟨semicircleArc_zero (b := b i) ▸ semicircleParam_arc (hab i) hI0,
      semicircleArc_one (a := a i) ▸ semicircleParam_arc (hab i) hI1⟩
  have hκI : ∀ s i, MapsTo (κ s i) (Icc 0 1) (Icc 0 1) := fun s i t ht =>
    convex_Icc (0 : ℝ) 1 (hθI i t ht) ht (sub_nonneg.2 (hβ s).2) (hβ s).1 (sub_add_cancel 1 (β s))
  have hκe : ∀ s i, κ s i 0 = 0 ∧ κ s i 1 = 1 := fun s i => by
    constructor
    · simp [hκ, (hθ0 i).1]
    · simp [hκ, (hθ0 i).2]
  have hκd : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (κ s i) ((1 - β s) * deriv (θ i) t + β s * 1) t := fun s i t ht =>
    ((((hθs i).contDiffAt ((hU i).mem_nhds (hsub i ht))).differentiableAt
      (by simp)).hasDerivAt.const_mul _).add ((hasDerivAt_id' t).const_mul _)
  have hκp : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - β s) * deriv (θ i) t + β s * 1 :=
    fun s i t ht => by
      rcases (hβ s).1.eq_or_lt with h | h
      · rw [← h]; linarith [hθd i t ht]
      · nlinarith [mul_nonneg (sub_nonneg.2 (hβ s).2) (hθd i t ht).le]
  have hκm : ∀ s i, StrictMonoOn (κ s i) (Icc 0 1) := fun s i =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht => (hκd s i t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hκd s i t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => hκp s i t (interior_subset ht)
  refine ⟨fun s i => semicircleArc (a i) (b i) ∘ κ s i, fun i => ?_, fun s => ⟨fun i => ?_, ?_⟩,
    fun s i => ?_, fun i t ht => ?_, funext fun i => funext fun t => ?_⟩
  · have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ i q.2) (univ ×ˢ Icc 0 1) :=
      (hθs i).comp contDiff_snd.contDiffOn fun q hq => hsub i hq.2
    have hβs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => β q.1) (univ ×ˢ Icc 0 1) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    exact contDiff_semicircleArc.comp_contDiffOn
      (((contDiffOn_const.sub hβs).mul h2).add (hβs.mul contDiff_snd.contDiffOn))
  · have harc := isHalfPlaneArc_semicircleArc (hab i)
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv (semicircleArc (a i) (b i) ∘ κ s i) t =
        ((1 - β s) * deriv (θ i) t + β s * 1) • deriv (semicircleArc (a i) (b i)) (κ s i t) :=
      fun t ht => (((hasDerivAt_semicircleArc _).differentiableAt.hasDerivAt).scomp t
        (hκd s i t ht)).deriv
    refine ⟨⟨U i, hU i, hsub i, contDiff_semicircleArc.comp_contDiffOn
      ((contDiffOn_const.mul (hθs i)).add (contDiffOn_const.mul contDiffOn_id))⟩,
      fun t ht e => ?_, harc.injOn.comp (hκm s i).injOn (hκI s i), fun t ht => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd t ht, smul_eq_zero] at e
      exact e.elim (hκp s i t ht).ne' (harc.deriv_ne _ (hκI s i ht))
    · refine harc.im_pos _ ⟨?_, ?_⟩
      · exact (hκe s i).1 ▸ hκm s i hI0 (Ioo_subset_Icc_self ht) ht.1
      · exact (hκe s i).2 ▸ hκm s i (Ioo_subset_Icc_self ht) hI1 ht.2
    · simp [(hκe s i).1]
    · simp [(hκe s i).2]
    · rw [hd 0 hI0, (hκe s i).1, smul_im]
      exact smul_ne_zero (hκp s i 0 hI0).ne' harc.transverse_zero
    · rw [hd 1 hI1, (hκe s i).2, smul_im]
      exact smul_ne_zero (hκp s i 1 hI1).ne' harc.transverse_one
  · exact fun i j hij => (hu.semicircles.disjoint hij).mono
      (by simp only [image_comp]; exact image_mono (hκI s i).image_subset)
      (by simp only [image_comp]; exact image_mono (hκI s j).image_subset)
  · simp [(hκe s i).1, (hκe s i).2, a, b, (hu.ofReal_re_end i).1, (hu.ofReal_re_end i).2]
  · simp only [comp_apply, hκ, β, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    exact (semicircleArc_param (hab i) (hmem i ht)).2
  · simp [hκ, β, a, b]

/-- Disjoint arcs in the half plane are deformed, with fixed ends and through such arcs, to the
semicircles on their ends. -/
theorem reflTransGen_semicircleArc {n : ℕ} {u : Fin n → ℝ → ℂ} (hu : IsArcSystem u) :
    Relation.ReflTransGen ArcFamily u fun i => semicircleArc (u i 0).re (u i 1).re := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨H, hH, hfeet⟩ := hu.exists_shift_feet
  set v := fun i => H ∘ u i
  have hv : IsArcSystem v := hH.system hu
  have hve : ∀ i, v i 0 = u i 0 ∧ v i 1 = u i 1 := fun i =>
    ⟨hH.eq_self _ (hu.arc i).im_zero, hH.eq_self _ (hu.arc i).im_one⟩
  set a := fun i => (u i 0).re
  set b := fun i => (u i 1).re
  have hsc := hu.semicircles
  -- near their ends the semicircles consist of points of the shifted arcs
  have hcover : ∀ i, (∀ᶠ t in 𝓝[≥] (0 : ℝ), semicircleArc (a i) (b i) t ∈ v i '' Icc 0 1) ∧
      ∀ᶠ t in 𝓝[≤] (1 : ℝ), semicircleArc (a i) (b i) t ∈ v i '' Icc 0 1 := fun i => by
    have hab := hu.re_zero_ne_re_one i
    set w := v i
    have hw : IsHalfPlaneArc w := hv.arc i
    have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (w t).im := fun t ht => by
      rcases ht.1.eq_or_lt with r | r
      · rw [← r, hw.im_zero]
      rcases ht.2.eq_or_lt with r' | r'
      · rw [r', hw.im_one]
      · exact (hw.im_pos t ⟨r, r'⟩).le
    have key : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| ≤ δ →
        semicircleArc (a i) (b i) (semicircleParam (a i) (b i) (w t)) = w t ∧
        semicircleParam (a i) (b i) (w t) ∈ Icc (0 : ℝ) 1 ∧
        ContinuousWithinAt (fun t => semicircleParam (a i) (b i) (w t)) (Icc 0 1) t := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfeet i t₀ ht₀)
      refine ⟨δ / 2, half_pos hδ, fun t ht hd => ?_⟩
      have hm : w t ∈ semicircle ((a i + b i) / 2) (|a i - b i| / 2) :=
        ⟨him t ht, hball (show dist t t₀ < δ by rw [Real.dist_eq]; linarith)⟩
      obtain ⟨V, hV, hsV, hVs⟩ := exists_contDiffOn_semicircleParam hab
      exact ⟨(semicircleArc_param hab hm).2, (semicircleArc_param hab hm).1,
        (hVs.continuousOn.continuousAt (hV.mem_nhds (hsV hm))).comp_continuousWithinAt
          (hw.continuousOn t ht)⟩
    have h0 : w 0 = a i := ((hve i).1).trans (hu.ofReal_re_end i).1.symm
    have h1 : w 1 = b i := ((hve i).2).trans (hu.ofReal_re_end i).2.symm
    constructor
    · obtain ⟨δ, hδ, hk⟩ := key 0 (.inl rfl)
      set τ := min δ 1
      have hτ : 0 < τ := lt_min hδ one_pos
      have hsub : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (min_le_right _ _)
      have hd : ∀ t ∈ Icc 0 τ, |t - 0| ≤ δ := fun t ht => by
        rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans (min_le_left _ _)
      set f := fun t => semicircleParam (a i) (b i) (w t)
      have hfc : ContinuousOn f (Icc 0 τ) := fun t ht =>
        ((hk t (hsub ht) (hd t ht)).2.2).mono hsub
      have hf0 : f 0 = 0 := by
        simp only [f, h0]
        rw [← semicircleArc_zero (a := a i) (b := b i), semicircleParam_arc hab hI0]
      obtain ⟨e, hfI, -⟩ := hk τ (hsub (right_mem_Icc.2 hτ.le)) (hd τ (right_mem_Icc.2 hτ.le))
      have hfτ : 0 < f τ := hfI.1.lt_of_ne fun h => hτ.ne' <| by
        refine hw.injOn (hsub (right_mem_Icc.2 hτ.le)) hI0 ?_
        rw [← e, ← h, semicircleArc_zero, h0]
      filter_upwards [Icc_mem_nhdsGE hfτ] with t ht
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hτ.le hfc (by rwa [hf0])
      exact ⟨s, hsub hs, by rw [← hst]; exact ((hk s (hsub hs) (hd s hs)).1).symm⟩
    · obtain ⟨δ, hδ, hk⟩ := key 1 (.inr rfl)
      set τ := 1 - min δ 1
      have hτ : τ < 1 := by linarith [lt_min hδ one_pos]
      have hsub : Icc τ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith [min_le_right δ 1])
      have hd : ∀ t ∈ Icc τ 1, |t - 1| ≤ δ := fun t ht => by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, min_le_left δ 1]
      set f := fun t => semicircleParam (a i) (b i) (w t)
      have hfc : ContinuousOn f (Icc τ 1) := fun t ht =>
        ((hk t (hsub ht) (hd t ht)).2.2).mono hsub
      have hf1 : f 1 = 1 := by
        simp only [f, h1]
        rw [← semicircleArc_one (a := a i) (b := b i), semicircleParam_arc hab hI1]
      obtain ⟨e, hfI, -⟩ := hk τ (hsub (left_mem_Icc.2 hτ.le)) (hd τ (left_mem_Icc.2 hτ.le))
      have hfτ : f τ < 1 := hfI.2.lt_of_ne fun h => hτ.ne <| by
        refine hw.injOn (hsub (left_mem_Icc.2 hτ.le)) hI1 ?_
        rw [← e, show semicircleParam (a i) (b i) (w τ) = 1 from h, semicircleArc_one, h1]
      filter_upwards [Icc_mem_nhdsLE hfτ] with t ht
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hτ.le hfc (by rwa [hf1])
      exact ⟨s, hsub hs, by rw [← hst]; exact ((hk s (hsub hs) (hd s hs)).1).symm⟩
  obtain ⟨T, K, hK, hKH, hfix, himg⟩ := exists_motion_halfPlaneArcs n v
    (fun i => semicircleArc (a i) (b i)) hv.arc hsc.arc hv.disjoint hsc.disjoint
    (fun i => by rw [semicircleArc_zero, (hve i).1]; exact (hu.ofReal_re_end i).1)
    (fun i => by rw [semicircleArc_one, (hve i).2]; exact (hu.ofReal_re_end i).2)
    (fun i => (hcover i).1) fun i => (hcover i).2
  set w := fun i => T.toFun 1 ∘ v i
  have hTe : ∀ τ i, T.toFun τ (v i 0) = u i 0 ∧ T.toFun τ (v i 1) = u i 1 := fun τ i => by
    rw [(hve i).1, (hve i).2]
    exact ⟨hfix τ _ fun h => absurd (hKH h) (not_lt.2 (hu.arc i).im_zero.le),
      hfix τ _ fun h => absurd (hKH h) (not_lt.2 (hu.arc i).im_one.le)⟩
  have hstep : ArcFamily v w := by
    refine ⟨fun s i => T.toFun s ∘ v i, fun i => ?_, fun s => hv.map_motion hK hKH hfix s,
      fun s i => ⟨(hTe s i).1.trans (hve i).1.symm, (hTe s i).2.trans (hve i).2.symm⟩,
      fun i t _ => T.zero _, rfl⟩
    obtain ⟨U, -, hsub, hus⟩ := (hv.arc i).smooth
    have hT : ContDiff ℝ ∞ fun q : ℝ × ℂ => T.toFun q.1 q.2 := by
      have h := T.contMDiff_toFun
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h.contDiff
    exact hT.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      (hus.comp contDiff_snd.contDiffOn fun q hq => hsub hq.2))
  refine ((Relation.ReflTransGen.single (hu.arcFamily_shift hH)).tail hstep).tail ?_
  have hw : IsArcSystem w := hv.map_motion hK hKH hfix 1
  have hwe : ∀ i, w i 0 = u i 0 ∧ w i 1 = u i 1 := hTe 1
  have h := hw.arcFamily_param fun i t ht => by
    simp only [(hwe i).1, (hwe i).2, ← image_semicircleArc (hu.re_zero_ne_re_one i)]
    show T.toFun 1 (v i t) ∈ semicircleArc (a i) (b i) '' Icc 0 1
    rw [← himg i]
    exact mem_image_of_mem _ (mem_image_of_mem _ ht)
  simpa only [(fun i => (hwe i).1 : ∀ i, w i 0 = u i 0),
    (fun i => (hwe i).2 : ∀ i, w i 1 = u i 1)] using h

end IsArcSystem

end Canon.PlaneCurves
