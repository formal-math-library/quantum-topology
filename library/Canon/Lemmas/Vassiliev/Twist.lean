/-
Twists of Euclidean 3-space about the vertical axis, and the isotopies they give.
-/
import Canon.Lemmas.Knot.Rotation

/-!
# Twisting a link about the vertical axis

A twist of `ℝ³` rotates each horizontal plane about the vertical axis by an angle that depends
smoothly on the height of the plane.  It is a diffeomorphism of `ℝ³`, and the twists by the
angle functions `φ θ`, `0 ≤ φ ≤ 1`, join the identity to the twist by `θ`.  Hence a link is
isotopic to each of its twisted copies.

## Main definitions and results

* `Vassiliev.twist θ`: the twist of `ℝ³` by the angle function `θ`.
* `Vassiliev.isotopic_twist`: a link in `ℝ³` is isotopic to its image under a twist.
-/

open scoped Manifold ContDiff

namespace Vassiliev

/-- The twist of `ℝ³` about the vertical axis by the angle function `θ`: the horizontal plane at
height `z` is rotated by the angle `θ z`. -/
noncomputable def twist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Knot.rotZ (θ (p 2)) p

/-- A twist preserves the height. -/
theorem twist_apply_two (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : twist θ p 2 = p 2 := rfl

/-- The twist by the zero angle function is the identity. -/
theorem twist_zero (p : EuclideanSpace ℝ (Fin 3)) : twist (fun _ => 0) p = p :=
  Knot.rotZ_zero p

/-- The twist by the opposite angle function undoes a twist. -/
theorem twist_neg_twist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twist (fun z => -θ z) (twist θ p) = p := by
  unfold twist
  rw [Knot.rotZ_apply_two]
  exact Knot.rotZ_neg_rotZ _ _

/-- A twist is injective. -/
theorem twist_injective (θ : ℝ → ℝ) : Function.Injective (twist θ) :=
  Function.LeftInverse.injective (twist_neg_twist θ)

/-- A smoothly moving point, twisted by an angle function that varies smoothly with it, moves
smoothly. -/
theorem contDiff_twist_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {θ : X → ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ fun p : X × ℝ => θ p.1 p.2) {g : X → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => twist (θ x) (g x) := by
  have h : ContDiff ℝ ∞ fun x : X => (x, g x 2) :=
    contDiff_id.prodMk (contDiff_euclidean.1 hg 2)
  exact Knot.contDiff_rotZ_comp (hθ.comp h) hg

/-- A twist by a smooth angle function is a smooth map. -/
theorem contDiff_twist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (twist θ) :=
  contDiff_twist_comp (θ := fun (_ : EuclideanSpace ℝ (Fin 3)) z => θ z) (hθ.comp contDiff_snd)
    contDiff_id

/-- If a differentiable map `T` of a normed space has a differentiable left inverse, then it
carries curves with nonzero velocity to curves with nonzero velocity. -/
theorem deriv_comp_ne_zero_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T S : E → E} (hT : Differentiable ℝ T) (hS : Differentiable ℝ S) (hST : ∀ p, S (T p) = p)
    {γ : ℝ → E} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (h : deriv γ t ≠ 0) :
    deriv (fun s => T (γ s)) t ≠ 0 := by
  intro h0
  apply h
  have h1 : HasDerivAt (fun s => T (γ s)) (deriv (fun s => T (γ s)) t) t :=
    ((hT (γ t)).comp t hγ).hasDerivAt
  have h2 : HasDerivAt (fun s => S (T (γ s)))
      (fderiv ℝ S (T (γ t)) (deriv (fun s => T (γ s)) t)) t :=
    (hS (T (γ t))).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (fun s => S (T (γ s))) = γ := funext fun s => hST (γ s)
  rw [h3, h0, map_zero] at h2
  exact h2.deriv

/-- A twist by a smooth angle function carries curves with nonzero velocity to curves with
nonzero velocity. -/
theorem deriv_twist_comp_ne_zero {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (h : deriv γ t ≠ 0) : deriv (fun s => twist θ (γ s)) t ≠ 0 :=
  deriv_comp_ne_zero_of_leftInverse ((contDiff_twist hθ).differentiable (by simp))
    ((contDiff_twist hθ.neg).differentiable (by simp)) (twist_neg_twist θ) hγ h

/-- A link in `ℝ³` is isotopic to its image under a twist about the vertical axis by a smooth
angle function `θ`: the twists by the angle functions `φ θ`, for `φ` from `0` to `1`, move the
one to the other. -/
theorem isotopic_twist {n : ℕ}
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h : ∀ i t, L' i t = twist θ (L i t)) : L.IsotopicB L' := by
  have hfam : ∀ u : ℝ, ContDiff ℝ ∞ fun z : ℝ => u * θ z := fun u => contDiff_const.mul hθ
  refine Knot.Link.isotopic_of_curveFamily L L'
    (fun u i t => twist (fun z => u * θ z) (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h1 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => p.1.1 * θ p.2 :=
      (contDiff_fst.comp contDiff_fst).mul (hθ.comp contDiff_snd)
    exact contDiff_twist_comp (θ := fun (p : ℝ × ℝ) z => p.1 * θ z) h1
      ((L.contDiff i).comp contDiff_snd)
  · intro u _ i t
    simp only [L.periodic i t]
  · intro u _ i t
    exact deriv_twist_comp_ne_zero (hfam u) ((L.contDiff i).differentiable (by simp) t)
      (L.deriv_ne_zero i t)
  · intro u _ i j s t hst
    exact L.injective (twist_injective _ hst)
  · intro i t
    simp [twist, Knot.rotZ_zero]
  · intro i t
    simp [h]

end Vassiliev
