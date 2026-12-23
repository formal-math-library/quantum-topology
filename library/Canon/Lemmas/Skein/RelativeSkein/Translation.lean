/-
The standard unknot and a translated one, as relative links of space.
-/
import Canon.Skein.Module.RelativeSkein
import Canon.Knot.SkeinTriple

/-!
# Translated unknots

The standard unknot of space and its translation by `(1, 0, 0)` are two different relative links
without marked points, the figure of the second being the translated figure of the first.
-/

open Set Skein Skein.RelativeLink
open scoped Manifold ContDiff

noncomputable section

namespace RelativeSkeinSpace

/-- The standard unknot as a relative link of space. -/
def circleLink : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅
    fun _ => 0 where
  numArcs := 0
  numLoops := 1
  loops := Knot.unknot
  arc i := i.elim0
  contMDiffOn_arc' i := i.elim0
  velocity_ne_zero' i := i.elim0
  injective_arc' i := i.elim0
  arc_ne_loop' i := i.elim0
  loop_mem_interior' _ _ := BoundarylessManifold.isInteriorPoint
  arc_mem_boundary_iff' i := i.elim0
  transverse' i := i.elim0
  range_ends' := by simp [range_eq_empty]
  range_oriented' _ := ⟨by simp [range_eq_empty], by simp [range_eq_empty]⟩
  loopFraming h := absurd h Bool.false_ne_true
  arcFraming h := absurd h Bool.false_ne_true
  contMDiff_loopFraming' h := absurd h Bool.false_ne_true
  periodic_loopFraming' h := absurd h Bool.false_ne_true
  independent_loopFraming' h := absurd h Bool.false_ne_true
  contMDiffOn_arcFraming' h := absurd h Bool.false_ne_true
  independent_arcFraming' h := absurd h Bool.false_ne_true
  arcFraming_end' h := absurd h Bool.false_ne_true

/-- The vector `(1, 0, 0)`. -/
def unitX : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

/-- The translation by `(1, 0, 0)` has the identity as differential. -/
theorem mfderiv_shift (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => p + unitX) p v = v := by
  rw [mfderiv_eq_fderiv, show (fun p : EuclideanSpace ℝ (Fin 3) => p + unitX) =
    fun p => id p + unitX from rfl, fderiv_add_const, fderiv_id]
  rfl

/-- The standard unknot moved by `(1, 0, 0)`. -/
def shiftedLink : RelativeLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) LinkStructure.orientedOnly ∅ ∅
    fun _ => 0 :=
  { circleLink with
    loops := Knot.unknot.map (fun p : EuclideanSpace ℝ (Fin 3) => p + unitX)
      (contDiff_id.add contDiff_const).contMDiff (add_left_injective unitX)
      (fun x v w h => ((mfderiv_shift x v).symm.trans h).trans (mfderiv_shift x w))
    arc := fun i => i.elim0
    contMDiffOn_arc' := fun i => i.elim0
    velocity_ne_zero' := fun i => i.elim0
    injective_arc' := fun i => i.elim0
    arc_ne_loop' := fun i => i.elim0
    loop_mem_interior' := fun _ _ => BoundarylessManifold.isInteriorPoint
    arc_mem_boundary_iff' := fun i => i.elim0
    transverse' := fun i => i.elim0
    loopFraming := fun h => absurd h Bool.false_ne_true
    contMDiff_loopFraming' := fun h => absurd h Bool.false_ne_true
    periodic_loopFraming' := fun h => absurd h Bool.false_ne_true
    independent_loopFraming' := fun h => absurd h Bool.false_ne_true }

/-- The figure of the moved unknot is the translated figure. -/
theorem figure_shiftedLink :
    shiftedLink.figure =
      mapFigurePoint (fun p : EuclideanSpace ℝ (Fin 3) => p + unitX) '' circleLink.figure := by
  have hd : ∀ (t : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Knot.unknot 0 u + unitX) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) t (1 : ℝ) := fun t => by
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_add_const]
    rfl
  ext ⟨x, v, u⟩
  constructor
  · rintro (hw | hw)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact i.elim0
    · obtain ⟨j, t, c, u', hc, hc', hu, he⟩ := mem_iUnion₂.1 hw
      change Fin 1 at j
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      refine ⟨⟨Knot.unknot 0 t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) t (1 : ℝ), u'⟩,
        Or.inr (mem_iUnion₂.2 ⟨(0 : Fin 1), t, c, u', hc, hc',
          fun h => absurd h Bool.false_ne_true, rfl⟩), ?_⟩
      rw [he]
      exact Sigma.ext rfl (heq_of_eq (Prod.ext
        ((mfderiv_shift _ _).trans (congrArg (c • ·) (hd t).symm)) (mfderiv_shift _ _)))
  · rintro ⟨w', hw, e⟩
    rcases hw with hw | hw
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact i.elim0
    · obtain ⟨j, t, c, u', hc, hc', hu, rfl⟩ := mem_iUnion₂.1 hw
      change Fin 1 at j
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      refine Or.inr (mem_iUnion₂.2 ⟨(0 : Fin 1), t, c, u', hc, hc',
        fun h => absurd h Bool.false_ne_true, ?_⟩)
      rw [← e]
      exact Sigma.ext rfl (heq_of_eq (Prod.ext
        ((mfderiv_shift _ _).trans (congrArg (c • ·) (hd t).symm)) (mfderiv_shift _ _)))

/-- The moved unknot is a different link. -/
theorem figure_shiftedLink_ne : circleLink.figure ≠ shiftedLink.figure := by
  intro h
  have h2 : (⟨Knot.unknot 0 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) 0 (1 : ℝ), 0⟩ :
      Σ p : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) p × TangentSpace (𝓡 3) p) ∈
      circleLink.figure :=
    Or.inr (mem_iUnion₂.2 ⟨(0 : Fin 1), 0, 1, 0, one_ne_zero, fun _ => one_pos,
      fun h => absurd h Bool.false_ne_true,
      Sigma.ext rfl (heq_of_eq (Prod.ext (one_smul ℝ _).symm rfl))⟩)
  rw [h] at h2
  rcases h2 with h2 | h2
  · obtain ⟨i, -⟩ := mem_iUnion.1 h2
    exact i.elim0
  · obtain ⟨j, t, c, u, hc0, hc, -, e⟩ := mem_iUnion₂.1 h2
    change Fin 1 at j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    have h1 : ∀ s, Knot.unknot 0 s = !₂[Real.cos s, Real.sin s, 0] := fun s => rfl
    have h0 : Knot.unknot 0 0 = Knot.unknot 0 t + unitX := congrArg Sigma.fst e
    rw [h1, h1, unitX] at h0
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h0
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h0
    simp at e0 e1
    have h3 := Real.sin_sq_add_cos_sq t
    nlinarith

end RelativeSkeinSpace
