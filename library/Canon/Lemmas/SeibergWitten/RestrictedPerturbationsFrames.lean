/-
The restricted perturbations of two frames on a compact three-manifold.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.Manifold.FrameComparison.ExteriorDerivative

/-!
# Restricted perturbations and the choice of the frame

Let `e` and `e'` be two smooth frames of a compact Hausdorff three-manifold without boundary.

* `SeibergWitten.exists_mem_frameSobolevJets_exteriorDerivative_of_frames`: a two-form which is the
  exterior derivative of a one-form of class `L²_1` for the frame `e` is one for the frame `e'`:
  the components of the one-form in `e'` form a jet of `e'`, and the exterior derivative does
  not depend on the frame.
* `SeibergWitten.exists_frameSobolevJets_curvature_add_eq_zero_of_frames`,
  `SeibergWitten.restrictedPerturbations_eq_of_frames`: if the direction of the vector field `u`
  has vanishing derivatives in both frames, for instance if `u` is a field of both frames, then
  both base gauge fields are flat, a gauge field of class `L²_1` with `F_A + i η = 0` exists for
  `e` if and only if one exists for `e'`, and the restricted perturbation spaces
  (`SeibergWitten.restrictedPerturbations`) of the two frames are the same.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **Exactness in `L²_1` does not depend on the frame.**  Let `e` and `e'` be two smooth frames
of a compact Hausdorff three-manifold without boundary and let `β` be a two-form.  If the
one-form of a jet `a` of the frame `e` has the exterior derivative `β` almost everywhere, that
is `e i (a j) - e j (a i) - a ([e i, e j]) = β (e i, e j)` for all `i` and `j`, then there is a
jet of the frame `e'` with the exterior derivative `β`: the jet of the components in `e'` of the
same one-form. -/
theorem exists_mem_frameSobolevJets_exteriorDerivative_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {a : Lp ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2 (frameVolume e)}
    (ha : a ∈ frameSobolevJets (Fin 3 → ℝ) he)
    (h : ∀ᵐ x ∂frameVolume e, ∀ i j : Fin 3,
      (a x).2 i j - (a x).2 j i - ∑ k, structureFunction he i j k x * (a x).1 k =
        β x ![e i x, e j x]) :
    ∃ a' ∈ frameSobolevJets (Fin 3 → ℝ) he', ∀ᵐ x ∂frameVolume e', ∀ i j : Fin 3,
      (a' x).2 i j - (a' x).2 j i - ∑ k, structureFunction he' i j k x * (a' x).1 k =
        β x ![e' i x, e' j x] := by
  obtain ⟨a', ha', hae⟩ := exists_mem_frameSobolevJets_sum_frameMatrix_mul he he' ha
  refine ⟨a', ha', ?_⟩
  filter_upwards [hae, (frameVolume_absolutelyContinuous_of_frames he he').ae_le h]
    with x hx hx' i j
  rw [hx]
  simp only
  rw [frameExteriorDerivative_of_frames he he' _ _ i j x]
  conv_rhs => rw [← sum_frameMatrix_smul he e' i x, ← sum_frameMatrix_smul he e' j x]
  rw [apply_sum_smul_sum_smul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hx' k l]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- Where the direction of `u` has vanishing derivatives along the frame, the base gauge field
is flat and the curvature is the exterior derivative of the one-form. -/
theorem curvature_eq_of_frameDeriv_direction_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {x : M}
    (hn : ∀ i, frameDeriv e i (direction he u) x = 0) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he u x a da i j = da i j - da j i - ∑ k, structureFunction he i j k x * a k := by
  simp [curvature, hn]

/-- An antisymmetric family of numbers indexed by pairs in `Fin 3` vanishes as soon as it
vanishes on the pairs `(i + 1, i + 2)`. -/
theorem eq_zero_of_cyclic {F : Fin 3 → Fin 3 → ℝ} (hF : ∀ i j, F j i = -F i j)
    (h : ∀ i, F (i + 1) (i + 2) = 0) (i j : Fin 3) : F i j = 0 := by
  have h0 : F 1 2 = 0 := h 0
  have h1 : F 2 0 = 0 := h 1
  have h2 : F 0 1 = 0 := h 2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hF 0 0, hF 1 1, hF 2 2, hF 0 1, hF 1 2, hF 2 0]

/-- **Reducible monopoles in another frame.**  Let `e` and `e'` be two smooth frames of a
compact Hausdorff three-manifold without boundary, and let the direction of `u` have vanishing
derivatives in both frames, so that both base gauge fields are flat.  If a gauge field of class
`L²_1` of the frame `e` has `F_A + i η = 0` almost everywhere, then so has one of the frame
`e'`: the same one-form written in `e'`. -/
theorem exists_frameSobolevJets_curvature_add_eq_zero_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {u : (x : M) → TangentSpace I x}
    (hn : ∀ i x, frameDeriv e i (direction he u) x = 0)
    (hn' : ∀ i x, frameDeriv e' i (direction he' u) x = 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a' : ↥(frameSobolevJets (Fin 3 → ℝ) he'), ∀ᵐ x ∂frameVolume e', ∀ i : Fin 3,
      curvature he' u x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2)
        + η x ![e' (i + 1) x, e' (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := h
  have hswap : ∀ (x : M) (v w : TangentSpace I x), η x ![w, v] = -η x ![v, w] := by
    intro x v w
    have h1 := (η x).map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have h2 : ![v, w] ∘ (Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h1
    exact h1
  have hall : ∀ᵐ x ∂frameVolume e, ∀ i j : Fin 3,
      (a.1 x).2 i j - (a.1 x).2 j i - ∑ k, structureFunction he i j k x * (a.1 x).1 k =
        (-η x) ![e i x, e j x] := by
    filter_upwards [ha] with x hx i j
    have key := eq_zero_of_cyclic
      (F := fun i j => (a.1 x).2 i j - (a.1 x).2 j i
        - ∑ k, structureFunction he i j k x * (a.1 x).1 k + η x ![e i x, e j x])
      (fun i j => by
        have hc : ∀ k, structureFunction he j i k x = -structureFunction he i j k x := by
          intro k
          unfold structureFunction
          rw [VectorField.mlieBracket_swap_apply, map_neg]
        simp only [hc, neg_mul, Finset.sum_neg_distrib, hswap x (e i x) (e j x)]
        ring)
      (fun i => by
        have := hx i
        rwa [curvature_eq_of_frameDeriv_direction_eq_zero he u (fun i => hn i x)] at this) i j
    rw [ContinuousAlternatingMap.neg_apply]
    linarith
  obtain ⟨a', ha', hae⟩ :=
    exists_mem_frameSobolevJets_exteriorDerivative_of_frames he he' (fun x => -η x) a.2 hall
  refine ⟨⟨a', ha'⟩, ?_⟩
  filter_upwards [hae] with x hx i
  rw [curvature_eq_of_frameDeriv_direction_eq_zero he' u (fun i => hn' i x), hx (i + 1) (i + 2),
    ContinuousAlternatingMap.neg_apply, neg_add_cancel]

/-- **The restricted perturbations do not depend on the frame**, for a vector field whose
direction has vanishing derivatives in both frames: on a compact Hausdorff three-manifold
without boundary, the restricted perturbation spaces `P_k (σ)` of two smooth frames are then
the same set of two-forms. -/
theorem restrictedPerturbations_eq_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {u : (x : M) → TangentSpace I x}
    (hn : ∀ i x, frameDeriv e i (direction he u) x = 0)
    (hn' : ∀ i x, frameDeriv e' i (direction he' u) x = 0) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u k := by
  ext η
  constructor
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_frames he' he hn' hn hex)⟩
  · rintro ⟨hcl, hno⟩
    exact ⟨closedTwoForms_eq_of_frames he he' k ▸ hcl, fun hex =>
      hno (exists_frameSobolevJets_curvature_add_eq_zero_of_frames he he' hn hn' hex)⟩

end SeibergWitten
