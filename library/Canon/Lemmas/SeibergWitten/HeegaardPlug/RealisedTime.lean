/-
The time of the plug along the fields that realise it.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# The time of realised fields

The fields that we construct on a manifold with a plug increase the time of the plug, in their
handles, too.

## Main result

* `SeibergWitten.HeegaardPlug.Realisation.hasTime`
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u L : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin thin' : Set (S × ℝ)}

/-- The time of the plug grows along the field of a realisation. -/
theorem Realisation.hasTime (hu : 0 < u) (hT : 0 < T) (R : Realisation E P u thin)
    {F : PlugField o ι a b c thin' T L} (hFR : F.toExactField = R.toExactField)
    (hFh : F.handles = R.handles)
    (hW : ∀ x ∈ core β P.outer, F.winding x = exp (2 * π / T * (P.time x * I))) : F.HasTime := by
  intro x hx h0
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 < r ∧ (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x
      (F.vector (F.field x) x)) = ((2 * π / T * r : ℝ) : ℂ) * I * F.winding x := by
    by_cases hxc : x ∈ interior (core β P.outer)
    · refine ⟨mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (F.vector (F.field x) x), ?_, ?_⟩
      · rw [hFR] at hx ⊢
        refine R.mfderiv_time_pos hu hxc (fun i h => hx ?_) fun i h => hx ?_
        · rw [h, ← R.lower_zero, (R.isFlatZero_lower i).field_zero]
        · rw [h, ← R.upper_zero, (R.isFlatZero_upper i).field_zero]
      · have h1 : F.winding =ᶠ[𝓝 x] (fun t : ℝ => exp (2 * π / T * (t * I))) ∘ P.time := by
          filter_upwards [isOpen_interior.mem_nhds hxc] with y hy
          exact hW y (interior_subset hy)
        have h2 : HasDerivAt (fun t : ℝ => exp (2 * π / T * (t * I)))
            (exp (2 * π / T * (P.time x * I)) * (2 * π / T * (1 * I))) (P.time x) :=
          (((hasDerivAt_id (P.time x)).ofReal_comp.mul_const I).const_mul _).cexp
        have h3 := mfderiv_comp x h2.differentiableAt.mdifferentiableAt
          (P.contMDiff_time.mdifferentiableAt (by simp) (x := x))
        rw [← h1.mfderiv_eq, mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv] at h3
        refine (congrArg (fun A => A (F.vector (F.field x) x)) h3).trans ?_
        rw [hW x (interior_subset hxc)]
        have h4 (r : ℝ) (e : ℂ) : r • (e * (2 * π / T * (1 * I))) =
            ((2 * π / T * r : ℝ) : ℂ) * I * e := by
          rw [real_smul]
          push_cast
          ring
        exact h4 _ _
    · refine ⟨1, one_pos, ?_⟩
      have h1 : x ∉ F.handles := fun h => hxc (R.handles_subset (hFh.le h)).1
      have h2 := F.mfderiv_winding x h1 (F.field x)
      have h3 : F.vector 0 x = 0 := by simp [ExactField.vector]
      rw [cross_self, F.dotProduct_self x h1, h3] at h2
      have h4 (d W : ℂ) (h : 0 = I * d + 2 * π / T * (1 : ℝ) * W) :
          d = ((2 * π / T * 1 : ℝ) : ℂ) * I * W := by
        push_cast at h ⊢
        linear_combination I * h + d * I_sq
      exact h4 _ _ ((map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x)).symm.trans h2)
  change 0 < T / (2 * π) * (_ / F.winding x).im
  rw [h, mul_div_assoc, div_self h0, mul_one, im_ofReal_mul, I_im]
  positivity

end SeibergWitten.HeegaardPlug
