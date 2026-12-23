import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand

/-!
# Changing the field of a slab band

Two fields along the curves of a slab band are homotopic when the segments between them stay off
the tangent lines. The front projection turns the line of sight not at all, and a field rotated in
the normal planes by an angle as often as the angle does.

## Main results

* `Canon.SlabHomotopic.of_fields`
* `Canon.Tangle.hasTurns_of_angle`
-/

noncomputable section

open scoped ContDiff Real
open Set Function Complex

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W W' : Fin a ⊕ Fin l → ℝ → E}

/-- Fields whose segments stay off the tangent lines give homotopic bands. -/
theorem SlabHomotopic.of_fields (h : IsSlabBand e γ W) (h' : IsSlabBand e γ W')
    (hne : ∀ c, ∀ t ∈ slabTimes c, ∀ r ∈ Ioo (0 : ℝ) 1,
      LinearIndependent ℝ ![derivWithin (γ c) (slabTimes c) t, (1 - r) • W c t + r • W' c t]) :
    SlabHomotopic e (γ, W) (γ, W') := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hsnd : ∀ c : Fin a ⊕ Fin l,
      MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ slabTimes c) (slabTimes c) := fun c _ hp => hp.2
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun c p => γ c p.2, fun c p => (1 - σ p.1) • W c p.2 + σ p.1 • W' c p.2,
    ⟨fun c => (h.smooth c).comp contDiff_snd.contDiffOn (hsnd c), fun c =>
      ((contDiff_const.sub hσ).contDiffOn.smul
          ((h.smooth_field c).comp contDiff_snd.contDiffOn (hsnd c))).add
        (hσ.contDiffOn.smul ((h'.smooth_field c).comp contDiff_snd.contDiffOn (hsnd c))),
      fun u => ?_⟩, fun c t _ => ?_⟩
  · have h0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
    have h1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    exact
    { h with
      smooth_field := fun c => ((contDiff_const (c := 1 - σ u)).contDiffOn.smul
        (h.smooth_field c)).add ((contDiff_const (c := σ u)).contDiffOn.smul (h'.smooth_field c))
      periodic_field := fun i t => by
        show (1 - σ u) • W (.inr i) (t + 1) + σ u • W' (.inr i) (t + 1) = _
        rw [h.periodic_field i t, h'.periodic_field i t]
      independent := fun c t ht => by
        rcases h0.eq_or_lt with e0 | e0
        · simpa [← e0] using h.independent c t ht
        rcases h1.eq_or_lt with e1 | e1
        · simpa [e1] using h'.independent c t ht
        exact hne c t ht _ ⟨e0, e1⟩
      end_field := fun i b => by
        obtain ⟨hz, hlt⟩ := h.end_field i b
        obtain ⟨hz', hlt'⟩ := h'.end_field i b
        refine ⟨by simp [hz, hz'], ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases h0.eq_or_lt with e0 | e0
        · simpa [← e0] using hlt
        · nlinarith [mul_lt_mul_of_pos_left hlt' e0,
            mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 h1)] }
  · simp [σ, show Real.smoothTransition 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl,
      show Real.smoothTransition 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]

namespace Tangle

/-- The horizontal normal of a velocity in the front plane. -/
def frontNormal (v : E) : E := !₂[-v 2, 0, v 0]

/-- The coordinate of a normal vector at an angle is the point of the circle at this angle. -/
lemma frontNormalCoord_angle {v : E} (hv : frontProjection v ≠ 0) (φ r : ℝ) :
    frontNormalCoord v (Real.cos φ • frontNormal v + Real.sin φ • sightVector + r • v) =
      exp (φ * I) := by
  have hp : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    by_contra hc
    refine hv (Prod.ext ?_ ?_) <;> simp [frontProjection_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  rw [frontNormalCoord, div_eq_iff (ofReal_ne_zero.2 hp.ne')]
  apply Complex.ext <;>
    simp [frontNormal, sightVector, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, -ofReal_pow] <;> ring

variable {T : Tangle n m} {γ : T.Component → ℝ → E} {W : T.Component → ℝ → E}

/-- Fields whose normal coordinates have continuous logarithms turn as often as the logarithms. -/
theorem hasTurns_of_log (hc : IsEmpty (Fin T.numCircles)) (L : Fin T.numArcs → ℝ → ℂ)
    (k : Fin T.numArcs → ℤ) (hL : ∀ i, ContinuousOn (L i) (Icc 0 1))
    (hL0 : ∀ i, L i 0 = (π / 2 : ℝ) * I) (hL1 : ∀ i, L i 1 = (π / 2 + k i * (2 * π) : ℝ) * I)
    (hW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      exp (L i t) = frontNormalCoord (deriv (γ (.inl i)) t) (W (.inl i) t)) :
    HasTurns γ W (∑ i, k i) := by
  refine ⟨Sum.elim k fun i => hc.elim i, ?_, by simp⟩
  rintro (i | i)
  swap
  · exact hc.elim i
  set ψ : ℝ → ℂ := fun s => L i (min (2 * s) 1) - k i * (2 * π * I) * s
  have hψ : ContinuousOn ψ (Icc 0 1) :=
    ((hL i).comp (by fun_prop) fun s hs => ⟨le_min (by linarith [hs.1]) zero_le_one,
      min_le_right _ _⟩).sub (by fun_prop)
  have hψ01 : ψ 0 = ψ 1 := by simp [ψ, hL0, hL1]; ring
  refine ⟨fun t => ψ (Int.fract t) + k i * (2 * π * I) * t, ?_, fun t => ?_, fun t => ?_⟩
  · exact (hψ.comp_fract'' hψ01).add (by fun_prop)
  · have hs0 := Int.fract_nonneg t
    have hs1 := Int.fract_lt_one t
    have hper : exp (ψ (Int.fract t) + k i * (2 * π * I) * t) =
        exp (L i (min (2 * Int.fract t) 1)) :=
      exp_eq_exp_iff_exists_int.2 ⟨k i * ⌊t⌋, by
        have ht : (t : ℂ) = Int.fract t + (⌊t⌋ : ℤ) := by
          exact_mod_cast (Int.fract_add_floor t).symm
        simp only [ψ]
        rw [ht]
        push_cast
        ring⟩
    rw [hper]
    by_cases h : Int.fract t ≤ 1 / 2
    · have hm : 2 * Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      simp only [turnLoop, h, if_true, min_eq_left hm.2, hW i _ hm]
    · have he : exp (L i 1) = exp ((π / 2 : ℝ) * I) :=
        exp_eq_exp_iff_exists_int.2 ⟨k i, by rw [hL1]; push_cast; ring⟩
      simp only [turnLoop, h, if_false]
      rw [min_eq_right (by linarith), he]
      push_cast
      exact exp_pi_div_two_mul_I
  · simp only [Int.fract_add_one, Sum.elim_inl]
    push_cast
    ring

/-- Fields at continuous angles in the normal planes turn as often as the angles. -/
theorem hasTurns_of_angle (hc : IsEmpty (Fin T.numCircles)) (φ : Fin T.numArcs → ℝ → ℝ)
    (k : Fin T.numArcs → ℤ) (hφ : ∀ i, ContinuousOn (φ i) (Icc 0 1))
    (hφ0 : ∀ i, φ i 0 = π / 2) (hφ1 : ∀ i, φ i 1 = π / 2 + k i * (2 * π))
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (deriv (γ (.inl i)) t) ≠ 0)
    (hW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, W (.inl i) t =
      Real.cos (φ i t) • frontNormal (deriv (γ (.inl i)) t) + Real.sin (φ i t) • sightVector +
        r • deriv (γ (.inl i)) t) :
    HasTurns γ W (∑ i, k i) :=
  hasTurns_of_log hc (fun i t => (φ i t : ℂ) * I) k
    (fun i => (continuous_ofReal.comp_continuousOn (hφ i)).mul continuousOn_const)
    (fun i => by simp [hφ0]) (fun i => by simp [hφ1]) fun i t ht => by
      obtain ⟨r, hr⟩ := hW i t ht
      rw [hr, frontNormalCoord_angle (himm i t ht)]

end Tangle

end Canon
