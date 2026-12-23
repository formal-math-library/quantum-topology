/-
An annulus of the torus as a framed link of the torus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Skein.FramedLink
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The band around a curve of the torus

The annulus of the points `(w, exp (i θ))`, `-1 ≤ θ ≤ 1`, of the torus `S¹ × S¹` is a framed link
of the torus, a surface.

## Main results

* `Skein.exists_framedLink_torus_annulus`: the annulus is a framed link of the torus.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The band of the torus around the curve of slope `(1, 0)`: the point of parameter `(s, t)` is
`(exp (2π i s), exp (i t))`. -/
def torusAnnulusBand (p : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * p.1), Circle.exp p.2)

/-- The band around the curve of slope `(1, 0)` is a band family of the torus. -/
theorem isBandFamily_torusAnnulusBand :
    IsBandFamily ((𝓡 1).prod (𝓡 1)) fun _ : Fin 1 => torusAnnulusBand := by
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      (Prod.map (fun s : ℝ => Circle.exp (2 * π * s)) Circle.exp) :=
    IsLocalDiffeomorph.prodMap (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity))
      Manifold.isLocalDiffeomorph_circleExp
  have hfun : torusAnnulusBand = Prod.map (fun s : ℝ => Circle.exp (2 * π * s)) Circle.exp :=
    rfl
  refine ⟨fun _ => ?_, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, hfun]
    exact hloc.contMDiff
  · show (Circle.exp (2 * π * (s + 1)), Circle.exp t) = (Circle.exp (2 * π * s), Circle.exp t)
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, hfun]
    exact ((hloc (s, t)).mfderivToContinuousLinearEquiv (by simp)).injective
  · have h1 : Circle.exp (2 * π * s) = Circle.exp (2 * π * s') := congrArg Prod.fst h
    have h2 : Circle.exp t = Circle.exp t' := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
    have hπ := Real.pi_gt_three
    have hk0 : k = 0 := by
      obtain ⟨a1, a2⟩ := abs_le.1 ht
      obtain ⟨b1, b2⟩ := abs_le.1 ht'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    refine ⟨Subsingleton.elim i j, ?_, -m, ?_⟩
    · rw [hk, hk0]
      simp
    · have hpos : (0 : ℝ) < 2 * π := by positivity
      have : 2 * π * (s - s' - m) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hpos.ne'
      · rw [Int.cast_neg]
        linear_combination -h0

/-- The band around the curve of slope `(1, 0)` sweeps out the annulus of the points
`(w, exp (i θ))`, `-1 ≤ θ ≤ 1`. -/
theorem bandSet_torusAnnulusBand :
    bandSet (fun _ : Fin 1 => torusAnnulusBand) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2) := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨i, s, t, ht, hst⟩
    exact ⟨(Circle.exp (2 * π * s), ⟨t, abs_le.1 ht⟩), hst⟩
  · rintro ⟨⟨w', θ⟩, hw⟩
    have h1 : w' = w := congrArg Prod.fst hw
    have h2 : Circle.exp θ = z := congrArg Prod.snd hw
    refine ⟨0, Complex.arg (w : ℂ) / (2 * π), θ, abs_le.2 θ.2, ?_⟩
    have hpos : (2 * π : ℝ) ≠ 0 := by positivity
    show (Circle.exp (2 * π * (Complex.arg (w : ℂ) / (2 * π))), Circle.exp (θ : ℝ)) = (w, z)
    rw [mul_div_cancel₀ _ hpos, Circle.exp_arg, h2]

/-- The annulus of the points `(w, exp (i θ))`, `-1 ≤ θ ≤ 1`, of the torus, a neighbourhood of
the curve of slope `(1, 0)`, is the underlying set of a framed link of the torus. -/
theorem exists_framedLink_torus_annulus :
    ∃ Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      (Φ : Set (Circle × Circle)) =
        range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2) :=
  ⟨⟨_, 1, _, isBandFamily_torusAnnulusBand, rfl⟩, bandSet_torusAnnulusBand⟩

end Skein
