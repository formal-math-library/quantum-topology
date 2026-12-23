/-
Framed arcs in the thickened plane whose framing is not vertical.
-/
import Canon.Lemmas.SLnSkein.PlaneArcs

/-!
# Arcs with a tilted framing in the thickened plane

The arc `t ↦ (t + (t - t²) w, 0)` in `ℂ × ℝ` goes from the point `0` of the plane to the point `1`.
Here it has the constant framing `(1, 1)`, which is not vertical.  The arc for `w = i` and the arc
for `w = -2 - i` meet at their ends only and leave the point `0` in opposite directions.  All this
is stated without reference to webs.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.WebPicture

/-- The arc `t ↦ (t + (t - t²) w, 0)`, with the constant framing `(1, 1)`. -/
def tiltedArc (w : ℂ) : ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  fun t => ⟨(planeArc 0 1 w 0 t).proj, ((1 : ℂ), (1 : ℝ))⟩

/-- The arc is smooth with continuous framing. -/
theorem tiltedArc_smooth (w : ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) ∞
        (fun t => (tiltedArc w t).proj) ∧ Continuous (tiltedArc w) := by
  have h := (planeArc_smooth 0 1 w 0).1
  refine ⟨h, ?_⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℂ)) (M := ℂ) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (h.continuous.fst.prodMk (continuous_const (y := (1 : ℂ))))).prodMk
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (h.continuous.snd.prodMk (continuous_const (y := (1 : ℝ))))))

/-- The velocity of the arc on the unit interval. -/
theorem tiltedArc_deriv (w : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ))
        (fun t => (tiltedArc w t).proj) (Icc 0 1) t (1 : ℝ) : ℂ × ℝ) =
      (1 + (1 - 2 * t) • w, 0) :=
  (planeArc_deriv 0 1 w 0 ht).trans (Prod.ext rfl (zero_mul _))

/-- A horizontal vector that is not zero and the framing are independent. -/
theorem tiltedArc_independent {v : ℂ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![((v, 0) : ℂ × ℝ), ((1 : ℂ), (1 : ℝ))] :=
  LinearIndependent.pair_iff.2 fun a b hab => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
      zero_add, mul_one, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    subst h₂
    simpa [hv] using h₁

/-- The two arcs, for `w = i` and for `w = -2 - i`. -/
def oppositeArcs (i : Fin 2) : ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  tiltedArc (![Complex.I, -2 - Complex.I] i)

/-- The two arcs are embedded and meet at their ends only. -/
theorem oppositeArcs_proj_eq {i j : Fin 2} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : (oppositeArcs i t).proj = (oppositeArcs j u).proj) :
    t = u ∧ (i = j ∨ t = 0 ∨ t = 1) := by
  have h' : (planeArc 0 1 (![Complex.I, -2 - Complex.I] i) 0 t).proj =
      (planeArc 0 1 (![Complex.I, -2 - Complex.I] j) 0 u).proj := h
  have hre := congrArg (fun p : ℂ × ℝ => p.1.re) h'
  have him := congrArg (fun p : ℂ × ℝ => p.1.im) h'
  simp only [(planeArc_coords _ _ _ _ _).1, (planeArc_coords _ _ _ _ _).2.1] at hre him
  have h01 : 0 ≤ t - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h01' : 0 ≤ u - u ^ 2 := by nlinarith [hu.1, hu.2]
  have key {t : ℝ} (h : t - t ^ 2 = 0) : t = 0 ∨ t = 1 := by
    rcases mul_eq_zero.1 (show t * (1 - t) = 0 by linarith) with h | h
    exacts [Or.inl h, Or.inr (by linarith)]
  fin_cases i <;> fin_cases j <;> simp at hre him ⊢
  · exact hre
  · exact ⟨by linarith, key (by linarith)⟩
  · exact ⟨by linarith, key (by linarith)⟩
  · linarith

end Skein.WebPicture

end
