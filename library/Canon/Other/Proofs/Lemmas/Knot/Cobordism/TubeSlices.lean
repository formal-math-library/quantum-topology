import Canon.Other.Proofs.Lemmas.Knot.CircleArcs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tubes
import Canon.Other.Proofs.Lemmas.Knot.FlatLink

/-!
# Slices of the two turning tubes

At each time the two tubes are cut in two horizontal unit circles, whose centres are three units
apart. They are a link, which moves continuously with time.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Tubes

/-- The displacement of the circle `i` at time `τ`. -/
def shift (θ τ : ℝ) (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  !₂[centreX θ (2 * (i : ℝ) - 1) τ - 3 * (i : ℝ), centreY θ (2 * (i : ℝ) - 1) τ, 0]

/-- The two circles cut at time `τ`, the one starting about `(3i, 0, 0)` having the number `i`. -/
def sliceLink (θ τ : ℝ) : Link where
  numComponents := 2
  curve i s := (Link.unlink 2).curve i s + shift θ τ i
  smooth i := ((Link.unlink 2).smooth i).add contDiff_const
  periodic i s := congrArg (· + shift θ τ i) ((Link.unlink 2).periodic i s)
  deriv_ne_zero i s := by
    rw [deriv_add_const]
    exact (Link.unlink 2).deriv_ne_zero i s
  eq_imp i j s t hst := by
    change Fin 2 at i j
    rcases eq_or_ne i j with rfl | hne
    · exact (Link.unlink 2).eq_imp i i s t (add_right_cancel hst)
    · exfalso
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst
      have hc := Real.cos_sq_add_sin_sq (θ * τ)
      fin_cases i <;> fin_cases j <;> first
        | exact hne rfl
        | (simp [Link.unlink, Link.unitCircleAt, shift, centreX, centreY] at h0 h1
           have e0 : (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) ^ 2 =
               (3 * Real.cos (θ * τ)) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 (by
                 first | (left; linarith) | (right; linarith))
           have e1 : (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) ^ 2 =
               (3 * Real.sin (θ * τ)) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 (by
                 first | (left; linarith) | (right; linarith))
           nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * s),
             Real.cos_sq_add_sin_sq (2 * Real.pi * t),
             sq_nonneg (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * t)),
             sq_nonneg (Real.sin (2 * Real.pi * s) + Real.sin (2 * Real.pi * t))])

theorem sliceLink_curve (θ τ : ℝ) (i : Fin 2) (s : ℝ) :
    (sliceLink θ τ).curve i s =
      !₂[centreX θ (2 * (i : ℝ) - 1) τ + Real.cos (2 * Real.pi * s),
        centreY θ (2 * (i : ℝ) - 1) τ + Real.sin (2 * Real.pi * s), 0] := by
  ext k
  fin_cases k <;> simp [sliceLink, Link.unlink, Link.unitCircleAt, shift] <;> ring

theorem sliceLink_flat (θ τ : ℝ) (i : Fin (sliceLink θ τ).numComponents) (s : ℝ) :
    (sliceLink θ τ).curve i s 2 = 0 := by
  simp [sliceLink, Link.unlink, Link.unitCircleAt, shift]

theorem unlink_two_curve (i : Fin 2) (s : ℝ) : (Link.unlink 2).curve i s =
    !₂[3 * (i : ℝ) + Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0] :=
  rfl

/-- The circles begin over the two circles of the standard unlink. -/
theorem sliceLink_zero (θ : ℝ) (i : Fin 2) (s : ℝ) :
    (sliceLink θ 0).curve i s = (Link.unlink 2).curve i s := by
  rw [sliceLink_curve, unlink_two_curve]
  fin_cases i <;> ext k <;> fin_cases k <;> norm_num [centreX, centreY]

/-- After a half turn the two circles have changed places. -/
theorem sliceLink_pi_one (i : Fin 2) (s : ℝ) :
    (sliceLink Real.pi 1).curve i s = (Link.unlink 2).curve (Equiv.swap 0 1 i : Fin 2) s := by
  rw [sliceLink_curve, unlink_two_curve]
  fin_cases i <;> ext k <;> fin_cases k <;> norm_num [centreX, centreY]

/-- The two circles are the slice of the two tubes. -/
theorem slice_eq_sliceLink (θ : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    {x | (x, τ) ∈ carrier θ} = (sliceLink θ τ).image := by
  ext x
  simp only [Link.image, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, -, he⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, sgn θ (x, τ) = 2 * (i : ℝ) - 1 := by
      rcases sgn_eq_one_or θ (x, τ) with h | h <;> rw [h]
      exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
    rw [hi] at he
    obtain ⟨j, s, hs⟩ : ∃ (j : Fin 1) (s : ℝ), (Link.unlink 1).curve j s =
        !₂[x 0 - centreX θ (2 * (i : ℝ) - 1) τ, x 1 - centreY θ (2 * (i : ℝ) - 1) τ, 0] := by
      have h : (!₂[x 0 - centreX θ (2 * (i : ℝ) - 1) τ, x 1 - centreY θ (2 * (i : ℝ) - 1) τ, 0] :
          EuclideanSpace ℝ (Fin 3)) ∈ (Link.unlink 1).image := by
        rw [FlatDisc.image_unlink_one]
        simpa [offsetX, offsetY] using he
      simp only [Link.image, mem_iUnion, mem_range] at h
      exact h
    refine ⟨i, s, ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hs
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hs
    simp [Link.unlink, Link.unitCircleAt] at h0 h1
    rw [sliceLink_curve]
    ext k
    fin_cases k <;> simp [h0, h1]
    exact hz.symm
  · rintro ⟨i, s, rfl⟩
    change Fin 2 at i
    have hε : 2 * (i : ℝ) - 1 = 1 ∨ 2 * (i : ℝ) - 1 = -1 := by fin_cases i <;> norm_num
    refine mem_carrier_of hε ?_ hτ ?_ <;> simp [sliceLink_curve, offsetX, offsetY]

/-- The circles run positively round the tubes: a vector that rises with the centre, followed by
the velocity, is a positive frame. -/
theorem exists_rising_sliceLink (θ : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin 2) (s : ℝ) :
    ∃ w : SpaceTime, 0 < w.2 ∧ ((sliceLink θ τ).curve i s, τ) ∈ carrier θ ∧
      w ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier θ) ((sliceLink θ τ).curve i s, τ)) ∧
      (deriv ((sliceLink θ τ).curve i) s, 0) ∈
        Submodule.span ℝ (tangentConeAt ℝ (carrier θ) ((sliceLink θ τ).curve i s, τ)) ∧
      0 < form θ ((sliceLink θ τ).curve i s, τ) w (deriv ((sliceLink θ τ).curve i) s, 0) := by
  have hε : 2 * (i : ℝ) - 1 = 1 ∨ 2 * (i : ℝ) - 1 = -1 := by fin_cases i <;> norm_num
  set ε := 2 * (i : ℝ) - 1 with hεi
  have hmem : ∀ u, ((sliceLink θ τ).curve i u, τ) ∈ carrier θ := fun u =>
    mem_carrier_of hε (sliceLink_flat θ τ i u) hτ
      (by simp [sliceLink_curve, offsetX, offsetY, ← hεi])
  have hoff : offsetX θ ε ((sliceLink θ τ).curve i s, τ) = Real.cos (2 * Real.pi * s) ∧
      offsetY θ ε ((sliceLink θ τ).curve i s, τ) = Real.sin (2 * Real.pi * s) := by
    constructor <;> simp [sliceLink_curve, offsetX, offsetY, ← hεi]
  have hsg : sgn θ ((sliceLink θ τ).curve i s, τ) = ε := sgn_eq hε
    (one_half_pos.trans_le (half_le_side hε (by rw [hoff.1, hoff.2, Real.cos_sq_add_sin_sq])))
  have hd : deriv ((sliceLink θ τ).curve i) s = deriv (Link.unitCircleAt (i : ℝ)) s :=
    deriv_add_const _
  refine ⟨rising θ ε τ, one_pos, hmem s, ?_, ?_, ?_⟩
  · let γ : ℝ → SpaceTime := fun u => (!₂[centreX θ ε u + Real.cos (2 * Real.pi * s),
      centreY θ ε u + Real.sin (2 * Real.pi * s), 0], u)
    have hγ0 : γ τ = ((sliceLink θ τ).curve i s, τ) := by simp [γ, sliceLink_curve, ← hεi]
    have hγ : HasDerivAt γ (rising θ ε τ) τ := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_id τ)
      have hpi : HasDerivAt (fun u => (![centreX θ ε u + Real.cos (2 * Real.pi * s),
          centreY θ ε u + Real.sin (2 * Real.pi * s), 0] : Fin 3 → ℝ))
          ![deriv (centreX θ ε) τ, deriv (centreY θ ε) τ, 0] τ := by
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · exact ((contDiff_centreX θ ε).differentiable (by simp) τ).hasDerivAt.add_const _
        · exact ((contDiff_centreY θ ε).differentiable (by simp) τ).hasDerivAt.add_const _
        · simpa using hasDerivAt_const τ (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt τ hpi
    rw [← hγ0]
    exact mem_tangentSpan_of_hasDerivWithinAt (S := carrier θ) (A := Icc 0 1)
      hγ.hasDerivWithinAt ((uniqueDiffOn_Icc one_pos τ hτ).accPt) fun u hu =>
        mem_carrier_of hε (by simp [γ]) hu (by simp [γ, offsetX, offsetY])
  · exact mem_tangentSpan_of_eventually (γ := fun u => ((sliceLink θ τ).curve i u, τ)) (a := s)
      ((((sliceLink θ τ).smooth i).differentiable (by simp) s).hasDerivAt.prodMk
        (hasDerivAt_const s τ)) (Filter.Eventually.of_forall hmem)
  · rw [form_apply, hsg, hoff.1, hoff.2, hd, (unitCircleAt_eq _ s).2]
    simp [rising]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s), Real.pi_pos,
      mul_nonneg Real.pi_pos.le (sq_nonneg (Real.cos (2 * Real.pi * s) * deriv (centreX θ ε) τ +
        Real.sin (2 * Real.pi * s) * deriv (centreY θ ε) τ))]

end Canon.Tubes
