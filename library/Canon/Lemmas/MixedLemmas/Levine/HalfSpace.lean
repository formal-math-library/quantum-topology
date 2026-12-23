/-
Closed curves of a surface with a flat cap move off the cap.
-/
import Canon.Lemmas.Knot.HalfSolvable.LinkingMove
import Canon.Lemmas.Knot.SeifertMatrixDisc

/-!
# Curves on one side of a plane

A set of `ℝ³` which on one side of the plane `x = -δ`, or of its mirror image, is the flat unit
disc contracts there to a point: each closed curve of it is homotopic to one on the other side
of the plane `x = 0`.  Two curves on different sides of this plane are not linked.

## Main results

* `MixedLemmas.Levine.exists_homotopic_of_flat`
* `MixedLemmas.Levine.curveLinkingNumber_eq_zero_of_sides`
-/

open Set Knot
open scoped ContDiff unitInterval

namespace MixedLemmas.Levine

/-- **Curves move off a flat cap.**  Let `G` agree with the flat unit disc where `s x > -δ`, for
a sign `s`.  Then each smooth closed curve of `G` is homotopic in `G` to a smooth one with
`s x < 0`. -/
theorem exists_homotopic_of_flat {G : Set (EuclideanSpace ℝ (Fin 3))} {s δ : ℝ} (hs : s * s = 1)
    (hδ : 0 < δ) (hG : ∀ p : EuclideanSpace ℝ (Fin 3), -δ < s * p 0 → (p ∈ G ↔ p ∈ planeDisc))
    (a : C(Circle, G))
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∃ c : C(Circle, G), a.Homotopic c ∧
      (ContDiff ℝ ∞ fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ z, s * (c z : EuclideanSpace ℝ (Fin 3)) 0 < 0 := by
  set r : ℝ := min δ 1 / 2 with hr
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hr0 : 0 < r := half_pos hmin
  have hrδ : r < δ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hr1 : r < 1 := (half_lt_self hmin).trans_le (min_le_right _ _)
  -- the point to which the cap contracts
  set q : EuclideanSpace ℝ (Fin 3) := !₂[-(s * r), 0, 0] with hq
  have hq0 : s * q 0 = -r := by
    show s * (-(s * r)) = -r
    linear_combination -r * hs
  have hqD : q ∈ planeDisc ∩ {p | -δ < s * p 0} := by
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · show (-(s * r)) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      have e : (-(s * r)) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hs
      rw [e]
      nlinarith
    · show -δ < s * q 0
      rw [hq0]
      linarith
  have hconv : Convex ℝ (planeDisc ∩ {p : EuclideanSpace ℝ (Fin 3) | -δ < s * p 0}) :=
    convex_planeDisc.inter (convex_halfSpace_gt
      (s • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).toLinearMap.isLinear (-δ))
  let τ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => Real.smoothTransition (s * p 0 / r + 1)
  have hτs : ContDiff ℝ ∞ τ := by
    refine Real.smoothTransition.contDiff.comp
      (ContDiff.add (ContDiff.div_const ?_ _) contDiff_const)
    exact contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hτ0 : ∀ p : EuclideanSpace ℝ (Fin 3), s * p 0 ≤ -r → τ p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (by
      have : s * p 0 / r ≤ -1 := by rw [div_le_iff₀ hr0]; linarith
      linarith)
  have hτ1 : ∀ p : EuclideanSpace ℝ (Fin 3), 0 ≤ s * p 0 → τ p = 1 := fun p hp =>
    Real.smoothTransition.one_of_one_le (by
      have : 0 ≤ s * p 0 / r := div_nonneg hp hr0.le
      linarith)
  -- the contraction stays in the set
  have hmem : ∀ (u : I) (p : G), (p : EuclideanSpace ℝ (Fin 3)) + (u * τ p) • (q - p) ∈ G := by
    rintro u ⟨p, hp⟩
    by_cases h : s * p 0 ≤ -r
    · simpa [hτ0 p h] using hp
    · have hp' : -δ < s * p 0 := by linarith [not_le.1 h]
      have h1 := hconv.add_smul_sub_mem ⟨(hG p hp').1 hp, hp'⟩ hqD (t := u * τ p)
        ⟨mul_nonneg u.2.1 (Real.smoothTransition.nonneg _),
          mul_le_one₀ u.2.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
      exact (hG _ h1.2).2 h1.1
  let H : C(I × Circle, G) :=
    ⟨fun x => ⟨(a x.2 : EuclideanSpace ℝ (Fin 3)) + (x.1 * τ (a x.2)) • (q - a x.2),
      hmem x.1 (a x.2)⟩, by
      have := hτs.continuous
      fun_prop⟩
  let c : C(Circle, G) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  have hc : ∀ z, (c z : EuclideanSpace ℝ (Fin 3)) = a z + τ (a z) • (q - a z) := fun z => by
    show (a z : EuclideanSpace ℝ (Fin 3)) + (((1 : I) : ℝ) * τ (a z)) • (q - a z) = _
    rw [Set.Icc.coe_one, one_mul]
  refine ⟨c, ⟨⟨H, fun z => Subtype.ext ?_, fun z => rfl⟩⟩, ?_, fun z => ?_⟩
  · show (a z : EuclideanSpace ℝ (Fin 3)) + (((0 : I) : ℝ) * τ (a z)) • (q - a z) = a z
    rw [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
  · simp only [hc]
    exact ha.add ((hτs.comp ha).smul (contDiff_const.sub ha))
  · rw [hc]
    set p : EuclideanSpace ℝ (Fin 3) := (a z).1
    have e : s * (p + τ p • (q - p)) 0 = (1 - τ p) * (s * p 0) + τ p * (-r) := by
      rw [← hq0]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [e]
    have hl := Real.smoothTransition.nonneg (s * p 0 / r + 1)
    have hu := Real.smoothTransition.le_one (s * p 0 / r + 1)
    rcases lt_or_ge (s * p 0) 0 with h | h
    · rcases hl.eq_or_lt with h0 | h0
      · have h0' : τ p = 0 := h0.symm
        rw [h0']
        linarith
      · have h1 : (1 - τ p) * (s * p 0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu) h.le
        have h2 : 0 < τ p * r := mul_pos h0 hr0
        linarith
    · rw [hτ1 p h]
      linarith

/-- **Curves on different sides of a plane are not linked.** -/
theorem curveLinkingNumber_eq_zero_of_sides {z γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hz : ContDiff ℝ 1 z) (hzp : Function.Periodic z (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (hℓ : ∀ t, ℓ (Circle.exp t) = γ t)
    (h₁ : ∀ t, s * z t 0 < 0) (h₂ : ∀ t, 0 < s * γ t 0) : curveLinkingNumber z γ = 0 := by
  have hℓ' : ∀ w, 0 < s * ℓ w 0 := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hℓ]
    exact h₂ t
  let H : C(I × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => (1 - (x.1 : ℝ)) • ℓ x.2 + (x.1 : ℝ) • ℓ 1, by fun_prop⟩
  rw [HalfSolvable.curveLinkingNumber_eq_of_homotopy (γ₁ := fun _ => ℓ 1) hz hzp hγ contDiff_const H
    ?_ (fun t => ?_) fun t => ?_]
  · rw [curveLinkingNumber, linkingIntegral_const_right, zero_div, round_zero]
  · rintro ⟨u, w⟩ ⟨t, ht⟩
    have h := h₁ t
    rw [ht] at h
    have e : s * H (u, w) 0 = (1 - (u : ℝ)) * (s * ℓ w 0) + u * (s * ℓ 1 0) := by
      show s * ((1 - (u : ℝ)) • ℓ w + (u : ℝ) • ℓ 1) 0 = _
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e] at h
    have h3 := mul_nonneg (sub_nonneg.2 u.2.2) (hℓ' w).le
    have h4 := mul_nonneg u.2.1 (hℓ' 1).le
    linarith
  · show (1 - ((0 : I) : ℝ)) • ℓ (Circle.exp t) + ((0 : I) : ℝ) • ℓ 1 = γ t
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hℓ]
  · show (1 - ((1 : I) : ℝ)) • ℓ (Circle.exp t) + ((1 : I) : ℝ) • ℓ 1 = ℓ 1
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

end MixedLemmas.Levine
