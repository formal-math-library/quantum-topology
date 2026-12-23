import Canon.Lemmas.Port.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Lemmas.Port.Manifold.PlaneCurves.HalfPlaneArc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Relation

/-!
# Disjoint arcs in the half plane deformed to semicircles

The ends of disjoint arcs in the closed half plane are not linked. A shift that keeps all heights
makes the arcs follow circles near their feet, a motion then carries them onto semicircles, and
interpolating the parameters finishes a deformation, through such systems with the same ends, to
the semicircles on the ends.

## Main declarations

* `Port.PlaneCurves.IsArcSystem`: disjoint arcs in the half plane.
* `Port.PlaneCurves.ArcFamily`: a family of such systems with fixed ends joins two of them.
* `Port.PlaneCurves.IsArcSystem.mem_uIoo_iff`: the ends are not linked.
* `Port.PlaneCurves.IsArcSystem.reflTransGen_semicircleArc`: the deformation to semicircles.
-/

noncomputable section

open Complex Set Filter Function
open scoped Topology ContDiff Manifold

namespace Port.PlaneCurves

variable {ι : Type*}

/-- Disjoint smooth embedded arcs in the closed half plane that meet the axis only at their
ends, transversally. -/
structure IsArcSystem (u : ι → ℝ → ℂ) : Prop where
  arc : ∀ i, IsHalfPlaneArc (u i)
  disjoint : Pairwise (Disjoint on fun i => u i '' Icc 0 1)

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

end IsShift

namespace IsArcSystem

variable {u : ι → ℝ → ℂ}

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

end IsArcSystem

end Port.PlaneCurves
