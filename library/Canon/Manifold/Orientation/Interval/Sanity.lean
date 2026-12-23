/-
Tests for the standard orientation of a segment.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Bordism.HalfLine
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for `Manifold.Orientation.icc`

The standard orientation of a segment is tested against the standard orientation of the half
line: a map from the half line into the segment with increasing coordinate function preserves
orientation, one with decreasing coordinate function reverses it, at interior points and at both
end points.  Further tests: the values in Mathlib's preferred charts, the flip of the unit
segment, and the fact that the segment has exactly two orientations, the standard one and its
reverse.

The last section tests the convention itself against the real line, oriented so that `1` is
positive: the inclusion of the segment preserves orientation at every point, the reverse
orientation fails this at every point, and the convention at a single point determines the
orientation.  Maps of segments induced by real functions follow: increasing ones preserve the
standard orientations and decreasing ones reverse them, a map preserves them at a point exactly
where its derivative is positive, and the flip of any segment and the affine parametrisation by
the unit segment are examples.
-/

namespace Manifold

namespace Orientation

open scoped Manifold Topology ContDiff
open Module Set

section General

variable {x y : ℝ} [h : Fact (x < y)]

/-- Value. At a point other than the right end point, where Mathlib's preferred chart is
`s ↦ s - x`, the standard orientation is that of the basis vector of the line. -/
theorem icc_value_of_lt (z : Icc x y) (hz : (z : ℝ) < y) :
    (Orientation.icc x y).toFun z = Orientation.line :=
  icc_toFun_of_lt hz

/-- Value. At the right end point, where Mathlib's preferred chart is `s ↦ y - s`, the standard
orientation is the opposite of that of the basis vector of the line. -/
theorem icc_value_right (z : Icc x y) (hz : y ≤ (z : ℝ)) :
    (Orientation.icc x y).toFun z = -Orientation.line :=
  icc_toFun_of_le hz

/-- Property. A map from the half line to the segment whose coordinate function has positive
derivative at a point preserves orientation there, whether the image is an interior point or
one of the two end points. -/
theorem icc_preservesAt_of_pos (f : EuclideanHalfSpace 1 → Icc x y) (φ : ℝ → ℝ)
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) (p : EuclideanHalfSpace 1) (d : ℝ)
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hd : 0 < d) :
    (Orientation.ofModel (𝓡∂ 1) Orientation.line).PreservesAt (Orientation.icc x y) f p :=
  preservesAt_icc_of_hasDerivAt_pos hf hφ hd

/-- Property. A map from the half line to the segment whose coordinate function has negative
derivative at a point reverses orientation there. -/
theorem icc_preservesAt_neg_of_neg (f : EuclideanHalfSpace 1 → Icc x y) (φ : ℝ → ℝ)
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) (p : EuclideanHalfSpace 1) (d : ℝ)
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hd : d < 0) :
    (Orientation.ofModel (𝓡∂ 1) Orientation.line).PreservesAt (-Orientation.icc x y) f p :=
  preservesAt_neg_icc_of_hasDerivAt_neg hf hφ hd

/-- Non-example. A map from the half line to the segment whose coordinate function has negative
derivative at a point does not preserve orientation there. -/
theorem icc_not_preservesAt_of_neg (f : EuclideanHalfSpace 1 → Icc x y) (φ : ℝ → ℝ)
    (hf : ∀ p, (f p : ℝ) = φ (halfLineCoord p)) (p : EuclideanHalfSpace 1) (d : ℝ)
    (hφ : HasDerivAt φ d (halfLineCoord p)) (hd : d < 0) :
    ¬ (Orientation.ofModel (𝓡∂ 1) Orientation.line).PreservesAt (Orientation.icc x y) f p := by
  intro hp
  have hneg := preservesAt_neg_icc_of_hasDerivAt_neg hf hφ hd
  exact hp.not_neg hneg

/-- Property. The standard orientation of a segment differs from its reverse. -/
theorem icc_ne_neg : Orientation.icc x y ≠ -Orientation.icc x y := by
  intro hne
  have hx : (x : ℝ) ∈ Icc x y := ⟨le_rfl, h.out.le⟩
  have h1 : (Orientation.icc x y).toFun ⟨x, hx⟩ = (-Orientation.icc x y).toFun ⟨x, hx⟩ :=
    congrArg (fun o => o.toFun ⟨x, hx⟩) hne
  exact Module.Ray.ne_neg_self _ h1

/-- Property. A segment has exactly two orientations: every orientation is the standard one or
its reverse. -/
theorem icc_eq_or_eq_neg (o : Orientation (𝓡∂ 1) (Icc x y)) :
    o = Orientation.icc x y ∨ o = -Orientation.icc x y := by
  have : PreconnectedSpace (Icc x y) := Subtype.preconnectedSpace isPreconnected_Icc
  exact Orientation.eq_or_eq_neg o (Orientation.icc x y)

end General

section Unit

/-- The derivative of `t ↦ t / (1 + t)` at a point `t ≥ 0` is positive. -/
theorem exists_hasDerivAt_div_one_add {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => s / (1 + s)) d t := by
  have hne : (1 : ℝ) + t ≠ 0 := by positivity
  have h0 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := HasDerivAt.const_add 1 h0
  have h2 : HasDerivAt (fun s : ℝ => s / (1 + s)) ((1 * (1 + t) - t * 1) / (1 + t) ^ 2) t :=
    HasDerivAt.div h0 h1 hne
  refine ⟨_, ?_, h2⟩
  have hnum : (1 : ℝ) * (1 + t) - t * 1 = 1 := by ring
  rw [hnum]
  positivity

/-- The real coordinate of the image of a point of the half line under the map
`t ↦ t / (1 + t)` into the unit segment. -/
theorem coe_projIcc_div_one_add (p : EuclideanHalfSpace 1) :
    ((projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord p / (1 + halfLineCoord p)) :
      Icc (0 : ℝ) 1) : ℝ) = (fun s : ℝ => s / (1 + s)) (halfLineCoord p) := by
  have ht : 0 ≤ halfLineCoord p := p.2
  have hmem : halfLineCoord p / (1 + halfLineCoord p) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  rw [projIcc_of_mem zero_le_one hmem]

/-- Example. The map `t ↦ t / (1 + t)` from the half line to the unit segment, which moves in
the direction of increasing parameter, preserves the standard orientations. -/
theorem icc_preserves_div_one_add :
    (Orientation.ofModel (𝓡∂ 1) Orientation.line).Preserves (Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 =>
        projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord p / (1 + halfLineCoord p))) := by
  intro p
  obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_div_one_add (t := halfLineCoord p) p.2
  exact preservesAt_icc_of_hasDerivAt_pos coe_projIcc_div_one_add hφ hd

/-- Non-example. The map `t ↦ t / (1 + t)` from the half line to the unit segment does not
preserve orientation when the segment carries the reverse of its standard orientation. -/
theorem icc_not_preserves_neg_div_one_add :
    ¬ (Orientation.ofModel (𝓡∂ 1) Orientation.line).Preserves (-Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 =>
        projIcc (0 : ℝ) 1 zero_le_one (halfLineCoord p / (1 + halfLineCoord p))) := by
  intro hneg
  exact (icc_preserves_div_one_add (halfLineMk 0)).not_neg (hneg (halfLineMk 0))

/-- Property. The flip `s ↦ 1 - s` of the unit segment reverses its standard orientation. -/
theorem icc_reverses_flip :
    (Orientation.icc 0 1).Reverses (Orientation.icc 0 1) BordismB.intervalFlip :=
  BordismB.reverses_intervalFlip

/-- Link. The standard orientation of the half line used for collars is the constant
orientation given by the basis vector of the line, the orientation against which the segment
is tested here. -/
theorem ofModel_line_eq_halfLine :
    Orientation.ofModel (𝓡∂ 1) Orientation.line = BordismB.halfLine :=
  rfl

end Unit

section RealLine

/-- Convention. The inclusion of a segment into the real line, oriented so that `1` is
positive, preserves orientation at every point, the two end points included. -/
theorem icc_preserves_subtypeVal (x y : ℝ) [h : Fact (x < y)] :
    (icc x y).Preserves
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (Subtype.val : Icc x y → ℝ) := by
  intro z
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  by_cases hz : (z : ℝ) < y
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine preservesAt_of_basis_det_pos hn hn' (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (Basis.singleton (Fin 1) ℝ) (if_pos hz) rfl ?_
    rw [(hasMFDerivAt_subtypeVal_Icc_of_lt x y hz).mfderiv]
    exact hdet.symm ▸ one_pos
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine preservesAt_neg_neg_iff.1 ?_
    refine preservesAt_neg_of_basis_det_neg hn hn' (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
    · rw [neg_toFun]
      exact (congrArg Neg.neg (if_neg hz)).trans (_root_.neg_neg line)
    · rw [(hasMFDerivAt_subtypeVal_Icc_of_le x y (not_lt.1 hz)).mfderiv]
      exact hdet.symm ▸ neg_one_lt_zero

/-- Non-example. The opposite orientation, in which the direction of decreasing parameter is
positive, is preserved by the inclusion into the real line at no point. -/
theorem neg_icc_not_preservesAt_subtypeVal (x y : ℝ) [h : Fact (x < y)] (z : Icc x y) :
    ¬ (-icc x y).PreservesAt
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (Subtype.val : Icc x y → ℝ) z := by
  intro hneg
  rw [← Orientation.neg_neg (ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)] at hneg
  exact (icc_preserves_subtypeVal x y z).not_neg (preservesAt_neg_neg_iff.1 hneg)

/-- Property. The convention determines the orientation: an orientation of a segment for which the
inclusion into the real line preserves orientation at a single point is the standard one. -/
theorem icc_eq_of_preservesAt_subtypeVal (x y : ℝ) [h : Fact (x < y)]
    (o : Orientation (𝓡∂ 1) (Icc x y)) (z : Icc x y)
    (ho : o.PreservesAt
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (Subtype.val : Icc x y → ℝ) z) : o = icc x y := by
  rcases icc_eq_or_eq_neg o with rfl | rfl
  · rfl
  · exact absurd ho (neg_icc_not_preservesAt_subtypeVal x y z)

/-- A map of segments induced by a continuously differentiable real function is differentiable
as a map of manifolds with boundary. -/
theorem icc_mdifferentiableAt_of_contDiff (a b x y : ℝ) [Fact (a < b)] [h : Fact (x < y)]
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hmaps : ∀ t ∈ Icc a b, φ t ∈ Icc x y) (z : Icc a b) :
    MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc a b => (⟨φ s, hmaps s s.2⟩ : Icc x y)) z := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (fun s : Icc a b => φ s) :=
    hφ.contMDiff.comp contMDiff_subtypeVal_Icc
  have h2 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) 1 (Set.projIcc x y h.out.le ∘ fun s : Icc a b => φ s) :=
    contMDiffOn_projIcc.comp_contMDiff h1 fun s => hmaps s s.2
  have h3 : (Set.projIcc x y h.out.le ∘ fun s : Icc a b => φ s) =
      fun s : Icc a b => (⟨φ s, hmaps s s.2⟩ : Icc x y) :=
    funext fun s => Set.projIcc_of_mem h.out.le (hmaps s s.2)
  rw [h3] at h2
  exact (h2 z).mdifferentiableAt (by simp)

/-- Property. A continuously differentiable real function carrying one segment into another
induces a map of segments which preserves the standard orientations at every point where the derivative
of the function is positive. -/
theorem icc_preservesAt_icc_of_pos (a b x y : ℝ) [Fact (a < b)] [h : Fact (x < y)]
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hmaps : ∀ t ∈ Icc a b, φ t ∈ Icc x y) (z : Icc a b)
    (hz : 0 < deriv φ z) :
    (icc a b).PreservesAt (icc x y) (fun s : Icc a b => (⟨φ s, hmaps s s.2⟩ : Icc x y)) z := by
  have hd : HasDerivAt φ (deriv φ z) z :=
    (hφ.differentiable (by simp) z).hasDerivAt
  refine PreservesAt.of_comp_left (g := (Subtype.val : Icc x y → ℝ))
    (icc_preserves_subtypeVal x y _) ?_
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp))
    (icc_mdifferentiableAt_of_contDiff a b x y φ hφ hmaps z)
  exact PreservesAt.comp (f := (Subtype.val : Icc a b → ℝ)) (g := φ)
    (preservesAt_ofModel_of_hasDerivAt_pos hd hz _) (icc_preserves_subtypeVal a b z)
    (hφ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp))

/-- Property. A continuously differentiable real function carrying one segment into another
induces a map of segments which reverses the standard orientations at every point where the derivative
of the function is negative. -/
theorem icc_preservesAt_neg_icc_of_neg (a b x y : ℝ) [Fact (a < b)] [h : Fact (x < y)]
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hmaps : ∀ t ∈ Icc a b, φ t ∈ Icc x y) (z : Icc a b)
    (hz : deriv φ z < 0) :
    (icc a b).PreservesAt (-icc x y) (fun s : Icc a b => (⟨φ s, hmaps s s.2⟩ : Icc x y)) z := by
  have hd : HasDerivAt φ (deriv φ z) z :=
    (hφ.differentiable (by simp) z).hasDerivAt
  refine PreservesAt.of_comp_left (g := (Subtype.val : Icc x y → ℝ))
    (preservesAt_neg_neg_iff.2 (icc_preserves_subtypeVal x y _)) ?_
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp))
    (icc_mdifferentiableAt_of_contDiff a b x y φ hφ hmaps z)
  exact PreservesAt.comp (f := (Subtype.val : Icc a b → ℝ)) (g := φ)
    (preservesAt_neg_ofModel_of_hasDerivAt_neg hd hz _) (icc_preserves_subtypeVal a b z)
    (hφ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp))

/-- Property. A map of segments induced by a continuously differentiable real function preserves
the standard orientations at a point exactly when the derivative of the function is positive
there: where the derivative is negative the map reverses them, and at a critical point its
differential is not invertible. -/
theorem icc_preservesAt_icc_iff_pos (a b x y : ℝ) [Fact (a < b)] [h : Fact (x < y)]
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hmaps : ∀ t ∈ Icc a b, φ t ∈ Icc x y) (z : Icc a b) :
    (icc a b).PreservesAt (icc x y) (fun s : Icc a b => (⟨φ s, hmaps s s.2⟩ : Icc x y)) z ↔
      0 < deriv φ z := by
  refine ⟨fun hp => ?_, icc_preservesAt_icc_of_pos a b x y φ hφ hmaps z⟩
  rcases lt_trichotomy (deriv φ z) 0 with hneg | hzero | hpos
  · exact absurd (icc_preservesAt_neg_icc_of_neg a b x y φ hφ hmaps z hneg) hp.not_neg
  · exfalso
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) z :=
      (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp)
    obtain ⟨C, hC, -⟩ := PreservesAt.comp (g := (Subtype.val : Icc x y → ℝ))
      (icc_preserves_subtypeVal x y _) hp
      ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt (by simp))
      (icc_mdifferentiableAt_of_contDiff a b x y φ hφ hmaps z)
    have hd0 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (φ ∘ (Subtype.val : Icc a b → ℝ)) z = 0 := by
      rw [mfderiv_comp z (hφ.contMDiff.mdifferentiableAt (by simp)) hval, mfderiv_eq_fderiv]
      have h0 : fderiv ℝ φ z = 0 := by
        ext
        simp [hzero]
      rw [h0]
      exact ContinuousLinearMap.zero_comp _
    have hall : ∀ v : TangentSpace (𝓡∂ 1) z, v = 0 := fun v =>
      C.map_eq_zero_iff.1 ((hC v).trans (congrArg (fun L => L v) hd0))
    have hne : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
      simp at this
    exact hne (hall _)
  · exact hpos

/-- Example. The flip `s ↦ x + y - s` of a segment reverses its standard orientation. -/
theorem icc_reverses_segment_flip (x y : ℝ) [h : Fact (x < y)] :
    (icc x y).Reverses (icc x y)
      (fun s : Icc x y => (⟨x + y - s, by linarith [s.2.2], by linarith [s.2.1]⟩ : Icc x y)) := by
  intro z
  refine icc_preservesAt_neg_icc_of_neg x y x y (fun t => x + y - t)
    (contDiff_const.sub contDiff_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) z ?_
  have hd : HasDerivAt (fun t : ℝ => x + y - t) (-1) z := by
    simpa using (hasDerivAt_id (z : ℝ)).const_sub (x + y)
  rw [hd.deriv]
  exact neg_one_lt_zero

/-- Example. The affine parametrisation `t ↦ x + t (y - x)` of a segment by the unit interval
preserves the standard orientations. -/
theorem icc_preserves_affine (x y : ℝ) [h : Fact (x < y)] :
    (icc 0 1).Preserves (icc x y)
      (fun t : unitInterval => (⟨x + t * (y - x),
        by nlinarith [t.2.1, h.out], by nlinarith [t.2.2, h.out]⟩ : Icc x y)) := by
  intro z
  refine icc_preservesAt_icc_of_pos 0 1 x y (fun t => x + t * (y - x))
    (contDiff_const.add (contDiff_id.mul contDiff_const))
    (fun t ht => ⟨by nlinarith [ht.1, h.out], by nlinarith [ht.2, h.out]⟩) z ?_
  have hd : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) z :=
    (hasDerivAt_mul_const (y - x)).const_add x
  rw [hd.deriv]
  linarith [h.out]

end RealLine

end Orientation

end Manifold
