/-
A web with two opposite half-edges at a vertex.
-/
import Canon.Lemmas.SLnSkein.TiltedArcs
import Canon.Skein.SLn.Web

/-!
# Opposite half-edges at a vertex

Two edges from the point `0` of the plane to the point `1` make a `2`-web whose half-edges leave the
source `0` in opposite directions, and whose framing is not vertical there.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.WebPicture

/-- The ends of the two arcs, with the framing there. -/
theorem endFrame_oppositeArcs (x : Fin 2 × Bool) :
    endFrame oppositeArcs x = ⟨(((endTime x.2 : ℝ) : ℂ), 0), ((1 : ℂ), (1 : ℝ))⟩ :=
  congrArg (fun p : ℂ × ℝ =>
      (⟨p, ((1 : ℂ), (1 : ℝ))⟩ : TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ)))
    (show (planeArc 0 1 (![Complex.I, -2 - Complex.I] x.1) 0 (endTime x.2)).proj = _ by
      cases x.2 <;> simp [planeArc, endTime])

/-- The velocities of the two arcs at their ends. -/
theorem endVelocity_oppositeArcs (x : Fin 2 × Bool) :
    endVelocity oppositeArcs x =
      ((1 + (1 - 2 * endTime x.2) • ![Complex.I, -2 - Complex.I] x.1, 0) : ℂ × ℝ) :=
  tiltedArc_deriv _ (by cases x.2 <;> simp [endTime])

/-- Two ends of the two arcs are at the same point when both are tails or both are heads. -/
theorem endFrame_oppositeArcs_proj_eq_iff (x y : Fin 2 × Bool) :
    (endFrame oppositeArcs y).proj = (endFrame oppositeArcs x).proj ↔ y.2 = x.2 := by
  rw [endFrame_oppositeArcs, endFrame_oppositeArcs]
  cases hx : x.2 <;> cases hy : y.2 <;> simp [endTime]

/-- The two arcs are a `2`-web. -/
theorem isWebParam_oppositeArcs :
    IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ))
      oppositeArcs := by
  have hint (z : ℂ) : z ∈ 𝓘(ℝ, ℂ).interior ℂ := BoundarylessManifold.isInteriorPoint
  have hbd (z : ℂ) : z ∉ 𝓘(ℝ, ℂ).boundary ℂ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  refine ⟨fun i => i.elim0, fun j => ⟨⟨(tiltedArc_smooth _).1.contMDiffOn,
    (tiltedArc_smooth _).2.continuousOn, fun t ht => ?_⟩, fun _ _ => hint _⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => ?_, fun x hx => (hbd _ hx).elim,
    fun x _ hx => (hbd _ hx).elim, fun x _ => ⟨?_, fun y hy => ?_⟩⟩
  · have hv : curveVelocity (oppositeArcs j) (Icc 0 1) t =
        ((1 + (1 - 2 * t) • ![Complex.I, -2 - Complex.I] j, 0) : ℂ × ℝ) := tiltedArc_deriv _ ht
    rw [hv]
    refine tiltedArc_independent fun h => ?_
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    fin_cases j <;> simp at hre him
    linarith
  · obtain ⟨rfl, h₁⟩ := oppositeArcs_proj_eq ht ht' h
    exact h₁.elim (fun h => Or.inl ⟨h, rfl⟩) fun h => Or.inr ⟨h, h, hint _⟩
  · have : {y | (endFrame oppositeArcs y).proj = (endFrame oppositeArcs x).proj} =
        {(0, x.2), (1, x.2)} := by
      ext ⟨i, b⟩
      rw [mem_ofPred_eq, endFrame_oppositeArcs_proj_eq_iff]
      fin_cases i <;> simp
    rw [this, ncard_pair (by simp)]
  · rw [endFrame_oppositeArcs_proj_eq_iff] at hy
    refine ⟨hy, by rw [endFrame_oppositeArcs, endFrame_oppositeArcs, hy], ?_⟩
    rcases eq_or_ne y x with h | h
    · exact Or.inl h
    refine Or.inr fun a r ha h' => ?_
    have hf : endFraming oppositeArcs x = ((1 : ℂ), (1 : ℝ)) := by
      rw [endFraming, endFrame_oppositeArcs]
    rw [endVelocity_oppositeArcs, endVelocity_oppositeArcs, hf] at h'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    have hre := congrArg Complex.re h₁
    have him := congrArg Complex.im h₁
    obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain rfl : b' = b := hy
    fin_cases i <;> fin_cases j <;> cases b' <;> simp [endTime] at h h₂ hre him <;> linarith

end Skein.WebPicture

end
