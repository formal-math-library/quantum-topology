/-
The interval triangulated by one edge that is not of class `C¹`.
-/
import Canon.Lemmas.Analysis.SingularFunction
import Canon.Lemmas.FieldTheory.BVBFV.IntervalEdge

/-!
# An edge that is not of class `C¹`

The unit interval is triangulated by one edge whose parametrisation has derivative one half almost
everywhere.  The integral of `dt` over this edge, read off the derivative, is one half and not one.
So triangulations that are homeomorphisms only do not give the periods of forms, and the torsion in
given classes, without the condition that the triangulation is of class `C¹`, has several values.

## Main definitions

* `Supplements.SingularEdge.bentEdge`: the edge, bent by a homeomorphism.

## Main results

* `Supplements.SingularEdge.exists_homeomorph`: the homeomorphism.
* `Supplements.SingularEdge.mem_filter_faces_bentEdge_iff`: the faces outside chosen ends.
* `Supplements.SingularEdge.setIntegral_dt_half`: the integral of `dt`.
-/

open MeasureTheory Set Filter BVBFV BVBFV.IntervalEdge BVBFV.IntervalModel Manifold
  Gauge.IsReidemeisterTorsion
open scoped Topology Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.SingularEdge

/-- A homeomorphism of the unit interval that fixes its ends and has derivative one half almost
everywhere. -/
theorem exists_homeomorph : ∃ (φ : unitInterval ≃ₜ unitInterval) (f : ℝ → ℝ), φ 0 = 0 ∧ φ 1 = 1 ∧
    (∀ t, (φ t : ℝ) = f t) ∧ ∀ᵐ x, HasDerivAt f (1 / 2) x := by
  obtain ⟨f, hf, hmono, h0, h1, hd⟩ := exists_continuous_strictMono_hasDerivAt_half
  have hmaps : ∀ t : unitInterval, f t ∈ unitInterval := fun t =>
    ⟨h0 ▸ hmono.monotone t.2.1, h1 ▸ hmono.monotone t.2.2⟩
  let g : unitInterval → unitInterval := fun t => ⟨f t, hmaps t⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hb : Function.Bijective g := by
    refine ⟨fun s t h => Subtype.ext (hmono.injective (congrArg Subtype.val h)), fun t => ?_⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
      (show (t : ℝ) ∈ Icc (f 0) (f 1) by rw [h0, h1]; exact t.2)
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hg, f, Subtype.ext h0,
    Subtype.ext h1, fun t => rfl, hd⟩

variable {φ : unitInterval ≃ₜ unitInterval} {f : ℝ → ℝ}

/-- The triangulation of the interval by one edge, followed by a homeomorphism. -/
abbrev bentEdge (φ : unitInterval ≃ₜ unitInterval) : TriangulationB unitInterval :=
  TriangulationB.ofHomeomorph ⊤ (edgeHomeomorph.trans φ)

/-- The simplices are the images of those of the edge. -/
theorem simplex_bentEdge (s : Finset (Fin 2)) :
    (bentEdge φ).simplex s = φ '' edge.simplex s := by
  simp only [TriangulationB.simplex, image_image]
  rfl

/-- A homeomorphism that fixes the ends changes no face at the ends. -/
theorem simplex_bentEdge_subset_iff (h0 : φ 0 = 0) (h1 : φ 1 = 1) (A : Set Ends)
    (s : Finset (Fin 2)) :
    (bentEdge φ).simplex s ⊆ endMap '' A ↔ edge.simplex s ⊆ endMap '' A := by
  have he : ∀ a, φ (endMap a) = endMap a := by
    rintro (a | a)
    exacts [h0, h1]
  have hA : φ ⁻¹' (endMap '' A) = endMap '' A := by
    ext x
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, φ.injective ((he a).trans h)⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (he a).symm⟩
  rw [simplex_bentEdge, image_subset_iff, hA]

/-- The faces outside the chosen end points. -/
theorem mem_filter_faces_bentEdge_iff (h0 : φ 0 = 0) (h1 : φ 1 = 1) (A : Set Ends)
    [DecidablePred fun s : Finset (Fin 2) => ¬ (bentEdge φ).simplex s ⊆ endMap '' A]
    (s : Finset (Fin 2)) :
    s ∈ (faces (bentEdge φ)).filter
        (fun s : Finset (Fin 2) => ¬ (bentEdge φ).simplex s ⊆ endMap '' A) ↔
      s = Finset.univ ∨
        ∃ i : Fin 2, s = {i} ∧ (if i = 0 then (Sum.inl 0 : Ends) else Sum.inr 0) ∉ A := by
  classical
  rw [Finset.mem_filter, simplex_bentEdge_subset_iff h0 h1, ← mem_filter_faces_iff A,
    Finset.mem_filter]
  rfl

/-- The chosen end points are unions of vertices. -/
theorem exists_simplex_bentEdge_subset (h0 : φ 0 = 0) (h1 : φ 1 = 1) (A : Set Ends) :
    ∀ x ∈ endMap '' A, ∃ s ∈ faces (bentEdge φ), x ∈ (bentEdge φ).simplex s ∧
      (bentEdge φ).simplex s ⊆ endMap '' A := by
  intro x hx
  obtain ⟨s, hs, hxs, hsA⟩ := exists_simplex_subset A x hx
  refine ⟨s, hs, ?_, (simplex_bentEdge_subset_iff h0 h1 A s).2 hsA⟩
  rw [simplex_bentEdge]
  refine ⟨x, hxs, ?_⟩
  obtain ⟨a | a, -, rfl⟩ := hx
  exacts [h0, h1]

/-- The integral of `dt` over a parametrisation of the interval by a function with derivative one
half almost everywhere is one half. -/
theorem setIntegral_dt_half (hd : ∀ᵐ x, HasDerivAt f (1 / 2) x) {g : (Fin 1 → ℝ) → unitInterval}
    (hg : ∀ x ∈ affineSimplex 1, (g x : ℝ) = f (x 0)) :
    ∫ x in affineSimplex 1, IntervalForms.dt (g x) (fun i =>
      mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g (affineSimplex 1) x (Pi.single i (1 : ℝ))) =
        1 / 2 := by
  set S : Set (Fin 1 → ℝ) := affineSimplex 1
  have hS : S = Set.Icc 0 1 := by
    ext x
    simp only [S, affineSimplex, Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_Icc, Pi.le_def,
      Fin.sum_univ_one, Pi.zero_apply, Pi.one_apply]
  have hu : UniqueDiffOn ℝ S := by
    rw [hS]
    exact uniqueDiffOn_convex (convex_Icc 0 1)
      (by rw [← Set.pi_univ_Icc]; exact ⟨fun _ => 2⁻¹, by
        rw [interior_pi_set Set.finite_univ]; intro i _; simp; norm_num⟩)
  have hd' : ∀ᵐ x : Fin 1 → ℝ, HasDerivAt f (1 / 2) (x 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving.ae hd
  have key : ∀ x ∈ S, HasDerivAt f (1 / 2) (x 0) → IntervalForms.dt (g x) (fun i =>
      mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single i (1 : ℝ))) = 1 / 2 := by
    intro x hx hfx
    have h2 := (hfx.hasFDerivAt.comp_hasFDerivWithinAt x
      (hasFDerivWithinAt_apply (𝕜 := ℝ) (0 : Fin 1) x S)).congr (f₁ := Subtype.val ∘ g)
        (fun y hy => hg y hy) (hg x hx)
    have hd : MDifferentiableWithinAt 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x := by
      have h := ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiableOn
        one_ne_zero _ (g x).2).comp x h2.differentiableWithinAt.mdifferentiableWithinAt
          (s := S) (show S ⊆ (Subtype.val ∘ g) ⁻¹' Icc 0 1 from fun y _ => (g y).2)
      exact h.congr (fun y _ => (projIcc_val zero_le_one (g y)).symm)
        (projIcc_val zero_le_one (g x)).symm
    have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g x) :=
      ((contMDiff_subtypeVal_Icc (n := 1) (x := (0 : ℝ)) (y := 1)) (g x)).mdifferentiableAt
        one_ne_zero
    have hvec : (fun i : Fin 1 =>
        mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single i (1 : ℝ))) =
        ![mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single 0 (1 : ℝ))] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hvec]
    refine (extDeriv_constOfIsEmpty_apply (I := 𝓡∂ 1) (fun z : unitInterval => (z : ℝ)) (g x) hv
      _).trans ?_
    have h1 := (hv.hasMFDerivAt.comp_hasMFDerivWithinAt x hd.hasMFDerivWithinAt)
    let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g x)).comp
        (mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x)
    have h1' : HasFDerivWithinAt (Subtype.val ∘ g) L S x :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    have h3 := (hu x hx).eq h1' h2
    show L (Pi.single 0 1) = 1 / 2
    rw [h3]
    simp
  have hSm : MeasurableSet S := by rw [hS]; exact measurableSet_Icc
  rw [setIntegral_congr_ae hSm (g := fun _ => (1 / 2 : ℝ)) (by
    filter_upwards [hd'] with x hx hxS
    exact key x hxS hx), setIntegral_const, hS, smul_eq_mul, Measure.real, Real.volume_Icc_pi]
  simp

end Supplements.SingularEdge

end
