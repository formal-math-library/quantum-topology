/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice
import Canon.Lemmas.QuantumTrace.Unique.TrianglePlane
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Angle bands with the same numbers of full turns have isotopic thin bands

Two systems of angles over one diagram, with the same heights and the same numbers of full turns
of every component (`Skein.IsTwistData`), are joined by the straight path of angles
`(1 - u) φ + u φ'`: every angle of the path is again a system of angles with these numbers of
full turns, so the angle bands of the path are a smooth family of germs of tangles, and its two
ends have isotopic thin bands.

## Main statements

* `Skein.IsTwistData.anglePath`: the twist data of the straight path of angles.
* `Skein.IsTwistData.thinIsotopic`: the angle bands of two systems of angles with the same
  numbers of full turns have isotopic thin bands.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

open KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc φc φc' : Fin n → ℝ → ℝ} {ηa φa φa' : Fin m → ℝ → ℝ} {kc : Fin n → ℤ} {ka : Fin m → ℤ}

/-- **The straight path of angles.**  For two systems of angles over one diagram with the same
heights and the same numbers of full turns, the angles `(1 - u) φ + u φ'` are twist data with
these numbers of full turns, for every `u`. -/
theorem IsTwistData.anglePath [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka)
    (hT' : IsTwistData lam g y f x ηc ηa φc' φa' kc ka) (u : ℝ) :
    IsTwistData lam g y f x ηc ηa (fun i τ => (1 - u) * φc i τ + u * φc' i τ)
      (fun j τ => (1 - u) * φa j τ + u * φa' j τ) kc ka := by
  refine hT.of_angle h hside
    (fun i => (contDiff_const.mul (hT.contDiff_loopAngle i)).add
      (contDiff_const.mul (hT'.contDiff_loopAngle i)))
    (fun i τ => ?_)
    (fun j => (contDiff_const.mul (hT.contDiff_arcAngle j)).add
      (contDiff_const.mul (hT'.contDiff_arcAngle j)))
    (fun j => ?_)
  · rw [hT.loopAngle_add_one, hT'.loopAngle_add_one]
    ring
  · obtain ⟨δ, hδ, h0, h1⟩ := hT.arcAngle_ends j
    obtain ⟨δ', hδ', h0', h1'⟩ := hT'.arcAngle_ends j
    refine ⟨min δ δ', lt_min hδ hδ', fun τ hτ => ?_, fun τ hτ => ?_⟩
    · rw [h0 τ (hτ.trans (min_le_left _ _)), h0' τ (hτ.trans (min_le_right _ _))]
      ring
    · rw [h1 τ (by linarith [min_le_left δ δ']), h1' τ (by linarith [min_le_right δ δ'])]
      ring

/-- **Angle bands with the same numbers of full turns have isotopic thin bands.**  Two systems
of angles over the same diagram and heights, with the same numbers of full turns, are joined by
the angle bands of the angles `(1 - u) φ + u φ'`, a family of germs of tangles. -/
theorem IsTwistData.thinIsotopic [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {φc' : Fin n → ℝ → ℝ} {φa' : Fin m → ℝ → ℝ}
    (hT : IsTwistData lam g y f x ηc ηa φc φa kc ka)
    (hT' : IsTwistData lam g y f x ηc ηa φc' φa' kc ka) :
    KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ (loopAngleBands lam g y ηc φc)
      (loopAngleBands lam g y ηc φc') (arcAngleBands lam f x ηa φa)
      (arcAngleBands lam f x ηa φa') := by
  have := lam.t2Space
  have hd := hT.isTangleDiagram
  have hf : ∀ f₀ : F, Function.Injective (lam.side f₀) := fun f₀ k k' hk =>
    (Prod.mk.inj (hside (a₁ := (f₀, k)) (a₂ := (f₀, k')) hk)).2
  -- the angles of the path are smooth in the time of the path and the parameter of the curve
  have hpath : ∀ {φ φ' : ℝ → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ φ' →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * φ q.2 + q.1 * φ' q.2 := fun hφ hφ' =>
    ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
      (contDiff_fst.mul (hφ'.comp contDiff_snd))
  have hfam : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun u => loopAngleBands lam g y ηc fun i τ => (1 - u) * φc i τ + u * φc' i τ)
      (fun u => arcAngleBands lam f x ηa fun j τ => (1 - u) * φa j τ + u * φa' j τ) := by
    refine ⟨fun i => ?_, fun j => ?_, fun u _ => (hT.anglePath h hside hT' u).isTangleGerm⟩
    · obtain ⟨par, pl, hP, hpar⟩ := h.exists_isTrianglePlane (g i) (hf (g i))
      have hs := hP.coords.contMDiffOn_angleBand_param hpar (hd.isFaceLoop i).contDiff
        (D := univ)
        (fun τ _ => mem_idealTriangle_of_pos ((hd.isFaceLoop i).sum_eq τ)
          ((hd.isFaceLoop i).pos τ))
        (hT.contDiff_loopHeight i)
        (Φ := fun q : ℝ × ℝ => (1 - q.1) * φc i q.2 + q.1 * φc' i q.2)
        (hpath (hT.contDiff_loopAngle i) (hT'.contDiff_loopAngle i))
      rw [univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at hs
      exact hs
    · obtain ⟨par, pl, hP, hpar⟩ := h.exists_isTrianglePlane (f j) (hf (f j))
      exact hP.coords.contMDiffOn_angleBand_param hpar (hd.isFaceStrand j).contDiff
        (hd.isFaceStrand j).mem (hT.contDiff_arcHeight j)
        (Φ := fun q : ℝ × ℝ => (1 - q.1) * φa j q.2 + q.1 * φa' j q.2)
        (hpath (hT.contDiff_arcAngle j) (hT'.contDiff_arcAngle j))
  have h01 := hfam.thinIsotopic (L := ℤˣ)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h01
  exact h01

end Skein
