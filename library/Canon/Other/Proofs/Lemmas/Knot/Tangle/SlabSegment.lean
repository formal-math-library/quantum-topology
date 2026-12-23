import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Segments between slab bands

Two slab bands with the same numbering of the ends are homotopic when the convex combinations of
their curves are injective and those of their fields stay off the tangent lines: all other
conditions on a slab band are convex. Fields that turn in the planes normal to the first
coordinate are homotopic to the line of sight when this coordinate moves along the curves.

## Main results

* `Canon.SlabHomotopic.of_segment`
* `Canon.SlabHomotopic.of_angles`
-/

noncomputable section

open scoped ContDiff Real
open Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W γ' W' : Fin a ⊕ Fin l → ℝ → E}

private lemma combo_lt {r x y x' y' : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (h : x < y) (h' : x' < y') :
    (1 - r) * x + r * x' < (1 - r) * y + r * y' := by
  rcases h1.eq_or_lt with rfl | h1
  · simpa using h'
  · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 h1), mul_le_mul_of_nonneg_left h'.le h0]

/-- Slab bands joined by segments of injective curves and of fields off the tangent lines are
homotopic. -/
theorem SlabHomotopic.of_segment (h : IsSlabBand e γ W) (h' : IsSlabBand e γ' W')
    (hinj : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ c d, ∀ s ∈ slabTimes c, ∀ t ∈ slabTimes d,
      (1 - r) • γ c s + r • γ' c s = (1 - r) • γ d t + r • γ' d t →
        c = d ∧ (s = t ∨ (∃ i, c = .inr i) ∧ ∃ j : ℤ, t = s + j))
    (hne : ∀ c, ∀ t ∈ slabTimes c, ∀ r ∈ Ioo (0 : ℝ) 1,
      LinearIndependent ℝ ![(1 - r) • derivWithin (γ c) (slabTimes c) t +
        r • derivWithin (γ' c) (slabTimes c) t, (1 - r) • W c t + r • W' c t]) :
    SlabHomotopic e (γ, W) (γ', W') := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hsnd : ∀ c : Fin a ⊕ Fin l,
      MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ slabTimes c) (slabTimes c) := fun c _ hp => hp.2
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hder : ∀ c, ∀ t ∈ slabTimes c, ∀ r : ℝ,
      derivWithin (fun t => (1 - r) • γ c t + r • γ' c t) (slabTimes c) t =
        (1 - r) • derivWithin (γ c) (slabTimes c) t + r • derivWithin (γ' c) (slabTimes c) t :=
    fun c t ht r => (((((h.smooth c).differentiableOn (by simp)) t ht).hasDerivWithinAt
      |>.const_smul (1 - r)).add ((((h'.smooth c).differentiableOn (by simp)) t ht).hasDerivWithinAt
        |>.const_smul r)).derivWithin (uniqueDiffOn_slabTimes c t ht)
  refine ⟨fun c p => (1 - σ p.1) • γ c p.2 + σ p.1 • γ' c p.2,
    fun c p => (1 - σ p.1) • W c p.2 + σ p.1 • W' c p.2,
    ⟨fun c => ?_, fun c => ?_, fun u => ?_⟩, fun c t _ => ?_⟩
  · exact ((contDiff_const.sub hσ).contDiffOn.smul
        ((h.smooth c).comp contDiff_snd.contDiffOn (hsnd c))).add
      (hσ.contDiffOn.smul ((h'.smooth c).comp contDiff_snd.contDiffOn (hsnd c)))
  · exact ((contDiff_const.sub hσ).contDiffOn.smul
        ((h.smooth_field c).comp contDiff_snd.contDiffOn (hsnd c))).add
      (hσ.contDiffOn.smul ((h'.smooth_field c).comp contDiff_snd.contDiffOn (hsnd c)))
  · have h0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
    have h1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    show IsSlabBand e (fun c t => (1 - σ u) • γ c t + σ u • γ' c t)
      fun c t => (1 - σ u) • W c t + σ u • W' c t
    generalize σ u = r at h0 h1 ⊢
    rcases h0.eq_or_lt with rfl | hr0
    · simpa using h
    rcases h1.eq_or_lt with rfl | hr1
    · simpa using h'
    have hco : ∀ {x x' : ℝ}, x ∈ Ioo (0 : ℝ) 1 → x' ∈ Ioo (0 : ℝ) 1 →
        (1 - r) * x + r * x' ∈ Ioo (0 : ℝ) 1 := fun {x x'} hx hx' =>
      ⟨by simpa using combo_lt h0 h1 hx.1 hx'.1, by simpa using combo_lt h0 h1 hx.2 hx'.2⟩
    exact
    { smooth := fun c => ((h.smooth c).const_smul (1 - r)).add ((h'.smooth c).const_smul r)
      smooth_field := fun c =>
        ((h.smooth_field c).const_smul (1 - r)).add ((h'.smooth_field c).const_smul r)
      periodic := fun i t => by
        show (1 - r) • γ (.inr i) (t + 1) + r • γ' (.inr i) (t + 1) = _
        rw [h.periodic i t, h'.periodic i t]
      periodic_field := fun i t => by
        show (1 - r) • W (.inr i) (t + 1) + r • W' (.inr i) (t + 1) = _
        rw [h.periodic_field i t, h'.periodic_field i t]
      independent := fun c t ht => by
        rw [hder c t ht r]
        exact hne c t ht r ⟨hr0, hr1⟩
      eq_imp := hinj r ⟨hr0, hr1⟩
      arc_mem_slab := fun i t ht => by
        simpa using hco (h.arc_mem_slab i t ht) (h'.arc_mem_slab i t ht)
      circle_mem_slab := fun i t => by
        simpa using hco (h.circle_mem_slab i t) (h'.circle_mem_slab i t)
      end_height := fun i b => by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h.end_height i b,
          h'.end_height i b]
        ring
      bottom_strictMono := fun j k hjk => by
        simpa using combo_lt h0 h1 (h.bottom_strictMono hjk) (h'.bottom_strictMono hjk)
      top_strictMono := fun j k hjk => by
        simpa using combo_lt h0 h1 (h.top_strictMono hjk) (h'.top_strictMono hjk)
      transverse := fun i b => by
        have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
        have e : derivWithin (fun t => (1 - r) • γ (.inl i) t + r • γ' (.inl i) t)
            (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) = _ := hder (.inl i) _ hb r
        rw [e]
        have key := combo_lt h0 h1 (h.transverse i b) (h'.transverse i b)
        simp only [mul_zero, add_zero] at key
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, slabTimes, Sum.elim_inl]
        nlinarith [key]
      end_field := fun i b => by
        obtain ⟨hz, hlt⟩ := h.end_field i b
        obtain ⟨hz', hlt'⟩ := h'.end_field i b
        exact ⟨by simp [hz, hz'], by simpa using combo_lt h0 h1 hlt hlt'⟩ }
  · simp [σ, show Real.smoothTransition 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl,
      show Real.smoothTransition 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]

/-- On curves along which the first coordinate moves, a field turning in the planes normal to it
that agrees with the line of sight at the ends is homotopic to the line of sight. -/
theorem SlabHomotopic.of_angles (h : IsSlabBand e γ W) (Φ : Fin a ⊕ Fin l → ℝ → ℝ)
    (hΦ : ∀ c, ContDiffOn ℝ ∞ (Φ c) (slabTimes c))
    (hper : ∀ i, Periodic (Φ (.inr i)) 1)
    (hend : ∀ i (b : Fin 2), Φ (.inl i) ((b : ℕ) : ℝ) = π)
    (hW : ∀ c, ∀ t ∈ slabTimes c, W c t = !₂[0, Real.cos (Φ c t), Real.sin (Φ c t)])
    (hmove : ∀ c, ∀ t ∈ slabTimes c, derivWithin (γ c) (slabTimes c) t 0 ≠ 0) :
    SlabHomotopic e (γ, W) (γ, fun _ _ => !₂[0, -1, 0]) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hsnd : ∀ c : Fin a ⊕ Fin l,
      MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ slabTimes c) (slabTimes c) := fun c _ hp => hp.2
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  let θ : Fin a ⊕ Fin l → ℝ × ℝ → ℝ := fun c p => (1 - σ p.1) * Φ c p.2 + σ p.1 * π
  let G : Fin a ⊕ Fin l → ℝ × ℝ → E := fun c p => !₂[0, Real.cos (θ c p), Real.sin (θ c p)]
  have hθ : ∀ c, ContDiffOn ℝ ∞ (θ c) (univ ×ˢ slabTimes c) := fun c =>
    ((contDiff_const.sub hσ).contDiffOn.mul
      ((hΦ c).comp contDiff_snd.contDiffOn (hsnd c))).add (hσ.contDiffOn.mul contDiffOn_const)
  have hG : ∀ c, ContDiffOn ℝ ∞ (G c) (univ ×ˢ slabTimes c) := fun c => by
    refine (contDiffOn_piLp 2).2 fun j => ?_
    fin_cases j
    exacts [contDiffOn_const, Real.contDiff_cos.comp_contDiffOn (hθ c),
      Real.contDiff_sin.comp_contDiffOn (hθ c)]
  refine ⟨fun c p => γ c p.2, G, ⟨fun c => (h.smooth c).comp contDiff_snd.contDiffOn (hsnd c),
    hG, fun u => ?_⟩, fun c t ht => ⟨⟨rfl, ?_⟩, rfl, ?_⟩⟩
  · exact
    { h with
      smooth_field := fun c => (hG c).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun t ht => ⟨mem_univ _, ht⟩
      periodic_field := fun i t => by
        simp only [G, θ]
        rw [hper i t]
      independent := fun c t ht => by
        refine LinearIndependent.pair_iff.2 fun r s he => ?_
        have e0 := congrArg (fun x : E => x 0) he
        have e1 := congrArg (fun x : E => x 1) he
        have e2 := congrArg (fun x : E => x 2) he
        simp [G] at e0 e1 e2
        obtain rfl : r = 0 := e0.resolve_right (hmove c t ht)
        simp only [zero_mul, zero_add] at e1 e2
        refine ⟨rfl, ?_⟩
        have := Real.sin_sq_add_cos_sq (θ c (u, t))
        linear_combination Real.cos (θ c (u, t)) * e1 + Real.sin (θ c (u, t)) * e2 - s * this
      end_field := fun i b => by
        have e : θ (.inl i) (u, ((b : ℕ) : ℝ)) = π := by simp only [θ, hend]; ring
        simp [G, e] }
  · simp [G, θ, σ, hW c t ht,
      show Real.smoothTransition 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl]
  · simp [G, θ, σ,
      show Real.smoothTransition 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]

end Canon
