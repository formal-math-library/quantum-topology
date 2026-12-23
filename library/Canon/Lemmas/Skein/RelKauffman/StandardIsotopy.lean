/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.StandardRectangles

/-!
# Standard rectangles with the same end twist angles are isotopic

Two families of twist angles of the standard rectangles of a matching which end at the same
values are joined by the segment of their convex combinations; every function of the segment is
a twist angle, so the standard rectangles form a relative link all along, and the family is
smooth in the parameter of the segment: it is an isotopy of relative links.

## Main results

* `Skein.RelKauffmanCylinder.isTwistAngle_convexComb`: convex combinations of twist angles with
  the same end values are twist angles.
* `Skein.RelKauffmanCylinder.contDiff_canonBand_convexComb`: the standard band is smooth in the
  parameter of the convex combination jointly with its two variables.
* `Skein.RelKauffmanCylinder.relIsotopic_modelArcs`: the isotopy.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The convex combinations of two twist angles which end at the same values are twist
angles. -/
theorem isTwistAngle_convexComb {θa θb : ℝ} {γ γ' : ℝ → ℝ} (hγ : IsTwistAngle θa θb γ)
    (hγ' : IsTwistAngle θa θb γ') (hend : ∀ τ, 5 / 8 ≤ τ → γ τ = γ' τ) (u : ℝ) :
    IsTwistAngle θa θb fun τ => (1 - u) * γ τ + u * γ' τ := by
  obtain ⟨h1, h2, k, h3⟩ := hγ
  obtain ⟨h1', h2', -⟩ := hγ'
  refine ⟨(contDiff_const.mul h1).add (contDiff_const.mul h1'), fun τ hτ => ?_, k, fun τ hτ => ?_⟩
  · show (1 - u) * γ τ + u * γ' τ = 0
    rw [h2 τ hτ, h2' τ hτ]
    ring
  · show (1 - u) * γ τ + u * γ' τ = θb - θa + Real.pi + 2 * Real.pi * k
    rw [← hend τ hτ, h3 τ hτ]
    ring

/-- The standard band with the convex combination of two smooth twist angles is smooth in the
parameter of the combination jointly with the two variables of the band. -/
theorem contDiff_canonBand_convexComb (θa θb w : ℝ) (n g : ℕ) {γ γ' : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ') :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      canonBand θa θb w n g (fun τ => (1 - q.1) * γ τ + q.1 * γ' τ)
        (-(3 / 8) + 7 / 4 * q.2.1, q.2.2) := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -(3 / 8 : ℝ) + 7 / 4 * q.2.1 := by fun_prop
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := by fun_prop
  have hrad : ContDiff ℝ ∞ radLow := by
    unfold radLow
    exact (contDiff_const.sub contDiff_id).mul
      (contDiff_const.sub (hS.comp (by fun_prop)))
  have hstr : ContDiff ℝ ∞ straighten := by
    unfold straighten
    exact (hS.comp (by fun_prop)).mul (hS.comp (by fun_prop))
  have hhgt : ContDiff ℝ ∞ (canonHeight n g) := by
    unfold canonHeight
    exact contDiff_const.add (((contDiff_const.add (contDiff_const.mul contDiff_id)).mul
      ((hS.comp (by fun_prop)).mul (hS.comp (by fun_prop)))))
  have hr1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => radLow (-(3 / 8) + 7 / 4 * q.2.1) :=
    hrad.comp hτ
  have hr2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => radLow (1 - (-(3 / 8) + 7 / 4 * q.2.1)) :=
    hrad.comp (contDiff_const.sub hτ)
  have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => straighten (-(3 / 8) + 7 / 4 * q.2.1) :=
    hstr.comp hτ
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (1 - q.1) * γ (-(3 / 8) + 7 / 4 * q.2.1) + q.1 * γ' (-(3 / 8) + 7 / 4 * q.2.1) :=
    ((contDiff_const.sub hu).mul (hγ.comp hτ)).add (hu.mul (hγ'.comp hτ))
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => canonHeight n g (-(3 / 8) + 7 / 4 * q.2.1) :=
    hhgt.comp hτ
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      radLow (-(3 / 8) + 7 / 4 * q.2.1) *
          ((1 - straighten (-(3 / 8) + 7 / 4 * q.2.1)) * Real.cos (θa - w * q.2.2) +
            straighten (-(3 / 8) + 7 / 4 * q.2.1) * Real.cos θa) +
        radLow (1 - (-(3 / 8) + 7 / 4 * q.2.1)) *
          ((1 - straighten (-(3 / 8) + 7 / 4 * q.2.1)) * Real.cos (θb + w * q.2.2) +
            straighten (-(3 / 8) + 7 / 4 * q.2.1) * Real.cos θb) +
        q.2.2 * (1 / 32) * straighten (-(3 / 8) + 7 / 4 * q.2.1) *
          Real.sin (θa + ((1 - q.1) * γ (-(3 / 8) + 7 / 4 * q.2.1) +
            q.1 * γ' (-(3 / 8) + 7 / 4 * q.2.1)))
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      radLow (-(3 / 8) + 7 / 4 * q.2.1) *
          ((1 - straighten (-(3 / 8) + 7 / 4 * q.2.1)) * Real.sin (θa - w * q.2.2) +
            straighten (-(3 / 8) + 7 / 4 * q.2.1) * Real.sin θa) +
        radLow (1 - (-(3 / 8) + 7 / 4 * q.2.1)) *
          ((1 - straighten (-(3 / 8) + 7 / 4 * q.2.1)) * Real.sin (θb + w * q.2.2) +
            straighten (-(3 / 8) + 7 / 4 * q.2.1) * Real.sin θb) -
        q.2.2 * (1 / 32) * straighten (-(3 / 8) + 7 / 4 * q.2.1) *
          Real.cos (θa + ((1 - q.1) * γ (-(3 / 8) + 7 / 4 * q.2.1) +
            q.1 * γ' (-(3 / 8) + 7 / 4 * q.2.1)))
    fun_prop
  · exact hh

/-- **Standard rectangles whose twist angles end at the same values are isotopic**: the
standard rectangles of the convex combinations of the two families of twist angles form a smooth
family of relative links. -/
theorem relIsotopic_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ γ' : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    (hγ' : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ' g))
    (hend : ∀ g, g < m.1 g → ∀ τ, 5 / 8 ≤ τ → γ g τ = γ' g τ) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w) (arcSet (modelArcs θ w m γ))
      (arcSet (modelArcs θ w m γ')) := by
  have hlo : ∀ j, pairLo m j < m.1 (pairLo m j) :=
    (Classical.choose_spec (exists_pairs m)).2.1
  have hband : ∀ a : Fin n → ℝ × ℝ → E3,
      arcSet a = bandSet (fun i : Fin 0 => i.elim0) ∪ arcSet a := by
    intro a
    ext p
    simp only [bandSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact Or.inr hp
    · rintro (⟨i, -⟩ | hp)
      · exact i.elim0
      · exact hp
  refine ⟨0, n, fun _ i => i.elim0,
    fun u => modelArcs θ w m fun g τ => (1 - u) * γ g τ + u * γ' g τ, fun i => i.elim0,
    fun j => ?_, fun u _ => ?_, ?_, ?_⟩
  · exact ((contDiff_canonBand_convexComb (θ (pairLo m j)) (θ (m.1 (pairLo m j))) w n
      (pairLo m j) (hγ _ (hlo j)).1 (hγ' _ (hlo j)).1).contMDiff).contMDiffOn
  · exact isRelLinkParam_modelArcs hθ m fun g hg =>
      isTwistAngle_convexComb (hγ g hg) (hγ' g hg) (hend g hg) u
  · have h0 : (fun (g : Fin (2 * n)) (τ : ℝ) => (1 - (0 : ℝ)) * γ g τ + 0 * γ' g τ) = γ := by
      funext g τ
      ring
    show arcSet (modelArcs θ w m γ) = bandSet (fun i : Fin 0 => i.elim0) ∪
      arcSet (modelArcs θ w m fun g τ => (1 - (0 : ℝ)) * γ g τ + 0 * γ' g τ)
    rw [h0]
    exact hband _
  · have h1 : (fun (g : Fin (2 * n)) (τ : ℝ) => (1 - (1 : ℝ)) * γ g τ + 1 * γ' g τ) = γ' := by
      funext g τ
      ring
    show arcSet (modelArcs θ w m γ') = bandSet (fun i : Fin 0 => i.elim0) ∪
      arcSet (modelArcs θ w m fun g τ => (1 - (1 : ℝ)) * γ g τ + 1 * γ' g τ)
    rw [h1]
    exact hband _

end RelKauffmanCylinder

end Skein
