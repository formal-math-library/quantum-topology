import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples

/-!
# Circles above each other

The flat circle of a minimum under a maximum, moved up by whole pairs of layers, and the framed
links made of such circles, each framed parallel to the plane.
-/

noncomputable section

open Set Real Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.RibbonGraphExamples

/-- A maximum is the upper half of the circle. -/
lemma cap_eq (u : ℝ) : capCurve 1 1 u = circleCurve (u / 2) := by
  rw [capCurve, circleCurve]
  ring_nf

lemma cup_eq (u : ℝ) : cupCurve 0 1 (1 - u) = circleCurve ((1 + u) / 2) := by
  have h : swell (1 + u) = swell (1 - u) := by
    rw [swell, swell, show π * (1 + u) = π * (1 - u) + 2 * π * u by ring]
    rw [show π * (1 - u) + 2 * π * u = -(π * (1 - u)) + 2 * π by ring, cos_add_two_pi, cos_neg]
  rw [cupCurve, circleCurve, show 2 * ((1 + u) / 2) = 1 + u by ring, h,
    show 2 * π * ((1 + u) / 2) = π * u + π by ring, sin_add_pi,
    show π * (1 - u) = π - π * u by ring, sin_pi_sub]
  ring_nf

lemma directionOf_smul {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 3)) :
    directionOf (c • v) = directionOf v := by
  rw [directionOf, directionOf, norm_smul, smul_smul, Real.norm_of_nonneg hc.le]
  congr 1
  field_simp

lemma direction_reparam {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ} (u : ℝ)
    (h : ∀ u, γ u = circleCurve ((a + u) / 2)) :
    directionOf (deriv γ u) = directionOf (deriv circleCurve ((a + u) / 2)) := by
  have hh : HasDerivAt γ ((1 / 2 : ℝ) • deriv circleCurve ((a + u) / 2)) u := by
    rw [funext h]
    exact ((contDiff_circleCurve.differentiable (by simp) _).hasDerivAt).scomp u
      (((hasDerivAt_id u).const_add a).div_const 2)
  rw [hh.deriv, directionOf_smul (by norm_num)]

/-- The flat circle moved up by `2 * m`. -/
def stackedCurve (m : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circleCurve t + !₂[0, 0, 2 * (m : ℝ)]

lemma deriv_stackedCurve (m : ℕ) (t : ℝ) : deriv (stackedCurve m) t = deriv circleCurve t :=
  deriv_add_const _

lemma stackedCurve_two (m : ℕ) (t : ℝ) :
    stackedCurve m t 2 ∈ Icc (2 * (m : ℝ) + 3 / 4) (2 * m + 5 / 4) := by
  simp [stackedCurve, circleCurve]
  constructor <;> linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

lemma stackedCurve_injective {l m : ℕ} {s t : ℝ} (h : stackedCurve l s = stackedCurve m t) :
    l = m ∧ ∃ k : ℤ, t = s + k := by
  have hl := stackedCurve_two l s
  have hm := stackedCurve_two m t
  rw [h] at hl
  have e : l = m := by
    have h1 : (l : ℝ) < m + 1 ∧ (m : ℝ) < l + 1 := ⟨by linarith [hl.1, hm.2], by linarith [hl.2, hm.1]⟩
    have h2 : l < m + 1 ∧ m < l + 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  subst e
  exact ⟨rfl, circleCurve_injective (add_right_cancel h)⟩

/-- The link of `n` circles above each other, the first one lowest. -/
def stackedLink (n : ℕ) : SpatialFramedLink where
  numComponents := n
  curve i := stackedCurve i
  smooth i := contDiff_circleCurve.add contDiff_const
  periodic i t := by simp [stackedCurve, periodic_circleCurve t]
  deriv_ne_zero i t := by rw [deriv_stackedCurve]; exact deriv_circleCurve_ne_zero t
  eq_imp i j s t h := ⟨Fin.ext (stackedCurve_injective h).1, (stackedCurve_injective h).2⟩
  framing _ t := planeFraming (deriv circleCurve t)
  isFraming i :=
    { smooth := contDiff_circleFraming
      periodic := fun t => congrArg (fun v => v.2) (isFramedLinkBand_circle.periodic (0 : Fin 1) t)
      ne_smul_deriv := fun t a h => by
        rw [deriv_stackedCurve] at h
        have := LinearIndependent.pair_iff.1 (linearIndependent_planeFraming
          (deriv_circleCurve_one t) (deriv_circleCurve_ne_zero t)) a (-1) (by
            rw [h, neg_one_smul, add_neg_cancel])
        norm_num at this }

/-- The pieces of a pair of a minimum and a maximum cover the circle at that height. -/
theorem pairPieces_eq_range {κ : Type*} (c : κ) (m : ℕ) :
    {q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        ∃ u ∈ Icc (0 : ℝ) 1,
          q = (c, cupCurve (2 * m : ℝ) 1 (1 - u),
            directionOf (deriv (fun v => cupCurve (2 * m : ℝ) 1 (1 - v)) u)) ∨
          q = (c, capCurve (2 * m + 1 : ℝ) 1 u,
            directionOf (deriv (capCurve (2 * m + 1 : ℝ) 1) u))} =
      range fun t => (c, stackedCurve m t, directionOf (deriv circleCurve t)) := by
  have hcup : ∀ v, cupCurve (2 * m : ℝ) 1 (1 - v) = stackedCurve m ((1 + v) / 2) := fun v => by
    rw [stackedCurve, ← cup_eq]
    ext i
    fin_cases i <;> simp [cupCurve] <;> ring
  have hcap : ∀ v, capCurve (2 * m + 1 : ℝ) 1 v = stackedCurve m ((0 + v) / 2) := fun v => by
    rw [zero_add, stackedCurve, ← cap_eq]
    ext i
    fin_cases i <;> simp [capCurve] <;> ring
  have hdir : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ} (u : ℝ),
      (∀ v, γ v = stackedCurve m ((a + v) / 2)) →
        directionOf (deriv γ u) = directionOf (deriv circleCurve ((a + u) / 2)) := fun {γ a} u h => by
    have h' : deriv γ u = deriv (fun v => circleCurve ((a + v) / 2)) u := by
      rw [funext h]
      exact deriv_add_const _
    rw [h']
    exact direction_reparam u fun v => rfl
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨u, -, rfl | rfl⟩
    · exact ⟨(1 + u) / 2, by rw [hdir u hcup, hcup]⟩
    · exact ⟨(0 + u) / 2, by rw [hdir u hcap, hcap]⟩
  · rintro ⟨t, rfl⟩
    have hd : deriv circleCurve (Int.fract t) = deriv circleCurve t := by
      have hp : Function.Periodic (deriv circleCurve) 1 := fun u => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f u) (funext periodic_circleCurve)
      have := hp.sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at this
    have hc : stackedCurve m (Int.fract t) = stackedCurve m t := by
      have := periodic_circleCurve.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one, Int.self_sub_floor] at this
      rw [stackedCurve, this, stackedCurve]
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    rcases le_total (Int.fract t) (1 / 2) with h | h
    · refine ⟨2 * Int.fract t, ⟨by linarith, by linarith⟩, Or.inr ?_⟩
      simp only
      rw [hdir _ hcap, hcap, ← hc, ← hd, show (0 + 2 * Int.fract t) / 2 = Int.fract t by ring]
    · refine ⟨2 * Int.fract t - 1, ⟨by linarith, by linarith⟩, Or.inl ?_⟩
      simp only
      rw [hdir _ hcup, hcup, ← hc, ← hd,
        show (1 + (2 * Int.fract t - 1)) / 2 = Int.fract t by ring]

end Canon.RibbonGraphExamples

end
