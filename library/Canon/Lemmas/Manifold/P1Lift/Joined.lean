/-
The oriented planes of ℝ^∞ are joined by paths.
-/
import Canon.Lemmas.Manifold.P1Lift.PlaneFibration

/-!
# Paths of oriented planes

Every oriented plane of `ℝ^∞` is joined by a path to the plane of three unit vectors of high degree:
the vectors of a frame move along straight lines.

## Main results

* `Manifold.P1Fibre.joined_infiniteOrientedGrassmannian`
-/

open TopCat unitInterval

noncomputable section

namespace Manifold.P1Fibre

/-- The planes of two frames are joined by a path if the vectors between them are independent. -/
theorem joined_orientedSpan {w w' : Fin 3 → (ℕ →₀ ℝ)} (hw : LinearIndependent ℝ w)
    (hw' : LinearIndependent ℝ w')
    (h : ∀ t : I, LinearIndependent ℝ fun i => (1 - t : ℝ) • w i + (t : ℝ) • w' i) :
    Joined (orientedSpan w hw) (orientedSpan w' hw') := by
  let T := Fintype.linearCombination ℝ (Sum.elim w w')
  let v (t : I) (i : Fin 3) : Fin 3 ⊕ Fin 3 → ℝ :=
    (1 - t : ℝ) • Pi.single (.inl i) 1 + (t : ℝ) • Pi.single (.inr i) 1
  have hT (t i) : T (v t i) = (1 - t : ℝ) • w i + (t : ℝ) • w' i := by
    simp [T, v, Fintype.linearCombination_apply_single]
  have hi (t) : LinearIndependent ℝ fun i => T (v t i) := by
    simpa only [hT] using h t
  have hc := continuous_plane.comp (continuous_framed_map T (v := v) (by fun_prop) hi
    (A := fun _ => ⟨1, 1, one_pos, by simp⟩) continuous_const)
  have he {u u' : Fin 3 → (ℕ →₀ ℝ)} (hu hu') (h : u = u') :
      orientedSpan u hu = orientedSpan u' hu' := by
    subst h
    rfl
  exact ⟨⟨⟨_, hc⟩, he _ _ (funext fun i => by simp [hT]), he _ _ (funext fun i => by simp [hT])⟩⟩

/-- **The oriented planes are joined by paths.** -/
theorem joined_infiniteOrientedGrassmannian (W W' : infiniteOrientedGrassmannian 3) :
    Joined W W' := by
  obtain ⟨q, v, rfl⟩ := exists_span_eq W
  obtain ⟨q', v', rfl⟩ := exists_span_eq W'
  let e (i : Fin 3) : ℕ →₀ ℝ := .single (max q q' + i) 1
  have he : LinearIndependent ℝ e :=
    (Finsupp.linearIndependent_single_one ℝ ℕ).comp _ fun i j h => Fin.ext (Nat.add_left_cancel h)
  have h {q₀ : ℕ} (hq : q₀ ≤ max q q') (v : Frames q₀) :
      Joined (X := infiniteOrientedGrassmannian 3) (infiniteOrientedGrassmannianSpan v)
        (orientedSpan e he) := by
    have hv := independent_finiteCoordinates v.2.linearIndependent
    refine joined_orientedSpan hv he fun t => Fintype.linearIndependent_iff.2 fun c hc j => ?_
    by_cases ht : (t : ℝ) = 0
    · refine Fintype.linearIndependent_iff.1 hv c ?_ j
      simpa [ht] using hc
    · have h1 := DFunLike.congr_fun hc (max q q' + j)
      have hj : ¬ max q q' + j < q₀ := by omega
      simpa [e, Finsupp.single_apply, finiteCoordinates_apply, ht, hj, Fin.val_inj] using h1
  exact (h (le_max_left _ _) v).trans (h (le_max_right _ _) v').symm

end Manifold.P1Fibre
