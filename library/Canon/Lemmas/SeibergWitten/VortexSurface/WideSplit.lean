/-
The linearised equation of a holomorphic curve and the operator on its wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# The operator of a curve and the one of its wide strip

The linearised equation of a holomorphic curve is an operator on functions on a wide strip. It is
the one with walls behind the edges, up to a rest near the edges.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.operator_eq_add_rest`: the rest.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.continuous_cutStrip_operator`: the values of the
  operator are continuous, if they are cut off.
-/

open Complex FloerAnalysis Manifold FurtherProofs.InstantonKnot
open SeibergWitten.DiscSurface Set
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h : ℝ} {p q q' : Fin g → Bool → ℝ}
  {X : WideCurve Y g}

namespace WideCurve

/-- **The operator of a curve** is the one of its wide strip, up to the rest. -/
theorem IsWide.operator_eq_add_rest (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (a : ℂ → EuclideanSpace ℂ (Fin g)) (z : ℂ) (j : Fin g) :
    X.operator a z j = wideOperator X.S X.m X.c a z j + X.rest p a z j := by
  have h1 : X.operator a z j - wideOperator X.S X.m X.c a z j =
      (X.A z (fderiv ℝ a z I) - fderiv ℝ a z I) j +
        (X.C z (a z) - wideField X.S X.m X.c z (a z)) j := by
    simp [operator, planeOperator, wideOperator]
    ring
  have h0 : X.rest p a z j = {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1}.indicator
      (fun z => X.operator a z j - wideOperator X.S X.m X.c a z j) z := rfl
  by_cases h2 : z.re ∈ Icc 0 1
  · have h3 (b : EuclideanSpace ℂ (Fin g)) : wallField X.m X.c (z.re, z.im) b = 0 := by
      obtain ⟨_, _, _, h3⟩ := hX.exists_isSlowWall
      ext j
      obtain ⟨h4, h5⟩ := ((h3 j).1.isThinWall z.im).page h2
      rw [timeSlice_apply] at h4 h5
      rw [wallField_apply, wallMap_apply, h4, h5]
      simp
    have h4 : wideField X.S X.m X.c z = X.S (z.re, z.im) + wallField X.m X.c (z.re, z.im) :=
      congrArg (· + _) (indicator_of_mem (s := {z : ℂ | z.re ∈ Icc 0 1}) h2 _)
    rw [h0, indicator_of_notMem fun h => h.2 h2, add_zero, ← sub_eq_zero, h1,
      (hX.isWideLift.eq_page h2 _).1, (hX.isWideLift.eq_page h2 _).2, h4]
    simp [h3]
  · by_cases h3 : z.re ∈ Icc (p j false) (p j true)
    · have h4 : z ∈ {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1} := ⟨h3, h2⟩
      rw [h0, indicator_of_mem h4, add_sub_cancel]
    · have h4 : wideField X.S X.m X.c z = 0 + wallField X.m X.c (z.re, z.im) :=
        congrArg (· + _) (indicator_of_notMem (s := {z : ℂ | z.re ∈ Icc 0 1}) h2 _)
      rw [h0, indicator_of_notMem fun h => h3 h.1, add_zero, ← sub_eq_zero, h1, h4, zero_add,
        ((hX.isWideLift.norm_layer_le h2 j _).2.2 h3).1,
        ((hX.isWideLift.norm_layer_le h2 j _).2.2 h3).2, add_zero]

/-- **The values of the operator are continuous**, if they are cut off. -/
theorem IsWide.continuous_cutStrip_operator (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    {a : ℂ → EuclideanSpace ℂ (Fin g)} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hη : ∀ j, Continuous (η j)) (hτ : Continuous τ)
    (h0 : ∀ j, tsupport (fun z => η j z.re * τ z) ⊆ stripPart r X.Z q' j) :
    Continuous (cutStrip η τ (X.operator a)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have h1 : Continuous fun z : ℂ => η j z.re * τ z := ((hη j).comp continuous_re).mul hτ
  have h2 (L : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
      (hL : ∀ b, ContinuousOn (fun z => L z b j) (stripPart r X.Z q' j))
      {b : ℂ → EuclideanSpace ℂ (Fin g)} (hb : Continuous b) :
      ContinuousOn (fun z => L z (b z) j) (stripPart r X.Z q' j) := by
    have h3 : ContinuousOn (fun z => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin g => ℂ) j ∘L L z)
        (stripPart r X.Z q' j) := continuousOn_clm_apply.2 hL
    exact h3.clm_apply hb.continuousOn
  have h3 (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have h4 : ContinuousOn (fun z => X.operator a z j) (stripPart r X.Z q' j) := by
    have h4 : Continuous fun z => (-(I • fderiv ℝ a z 1)) j :=
      (PiLp.continuous_apply 2 _ j).comp ((h3 1).const_smul I).neg
    exact (h4.continuousOn.add (h2 X.A (fun b => (hX.isWideLift.continuousOn b j).1) (h3 I))).add
      (h2 X.C (fun b => (hX.isWideLift.continuousOn b j).2) ha.continuous)
  have h5 : IsClosed {z : ℂ | η j z.re * τ z = 0} := isClosed_eq h1 continuous_const
  refine continuousOn_univ.1 (((h1.continuousOn.smul (h4.mono (h0 j))).union_of_isClosed
    ((continuousOn_const (c := 0)).congr fun z hz => ?_) (isClosed_tsupport _) h5).mono
      fun z _ => ?_)
  · exact (congrArg (· • X.operator a z j) hz).trans (zero_smul ℝ _)
  · by_cases h6 : η j z.re * τ z = 0
    exacts [.inr h6, .inl (subset_tsupport _ h6)]

end WideCurve

end SeibergWitten.VortexSurface
