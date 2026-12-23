/-
Tubular families of framings remain tubular when they get further coordinates.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Extend
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Tubular

/-!
# Further coordinates for a tubular family

A tubular family of framings with further coordinates, which are only continuous, is again tubular:
near a morphism the old coordinates separate the points of the tubes.

## Main results

* `StatementNotions.KhovanovFlow.IsTubular.extend`: the family with further coordinates is tubular.
-/

universe v u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d e : Fin N → ℕ} {l m : ℕ}

/-- The old coordinates of a family of numbers for the levels from `l` to `m`. -/
def oldFrame (b : FrameIndex (fun i => d i + e i) l m → ℝ) : FrameIndex d l m → ℝ :=
  fun k => b ⟨⟨k.1.1, Fin.castAdd _ k.1.2⟩, k.2⟩

/-- **Further coordinates for a tubular family.**  A tubular family of framings remains tubular when
it gets further coordinates that are continuous in the parameter and the morphism together. -/
theorem IsTubular.extend {I : unitInterval → FlowFraming C g d} (hI : IsTubular I)
    {κ : unitInterval → Shift C g e}
    (hκ : ∀ x y : C, Continuous fun z : unitInterval × (x ⟶ y) => (κ z.1).shift z.2) :
    IsTubular fun t => (I t).extend (κ t) where
  continuous_immersion x y := continuous_join (hI.continuous_immersion x y) (hκ x y)
  continuous_frame x y k := by
    obtain ⟨i, j⟩ := k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [FlowFraming.frame_extend_castAdd]
      exact continuous_join (hI.continuous_frame x y ⟨i, j⟩) continuous_const
    · simp only [FlowFraming.frame_extend_natAdd]
      exact continuous_const
  injective_near x y t f := by
    obtain ⟨U, hU, hU'⟩ := hI.injective_near x y t f
    have hc : Continuous fun w : unitInterval × (x ⟶ y) ×
        (FrameIndex (fun i => d i + e i) (g y) (g x) → ℝ) => (w.1, w.2.1, oldFrame w.2.2) := by
      unfold oldFrame
      fun_prop
    refine ⟨_, (hc.tendsto (t, f, 0)).eventually hU, fun s f₁ b₁ f₂ b₂ h₁ h₂ h => ?_⟩
    simp only [FlowFraming.tube_extend] at h
    obtain ⟨h3, h4⟩ := join_eq_join.1 h
    obtain ⟨rfl, h5⟩ := hU' s f₁ _ f₂ _ h₁ h₂ h3
    refine ⟨rfl, funext ?_⟩
    rintro ⟨⟨i, j⟩, hk⟩
    revert hk
    refine Fin.addCases (fun j hk => ?_) (fun j hk => ?_) j
    · exact congrFun h5 ⟨⟨i, j⟩, hk⟩
    · have h6 := add_left_cancel (congrFun h4 ⟨i, j⟩)
      rw [if_pos hk, if_pos hk] at h6
      unfold new extendFrame at h6
      rwa [dif_pos hk, dif_pos hk] at h6
  nonneg_near x y i t f := by
    have hc : Continuous fun w : ((Σ i : Fin N, Fin (d i + e i)) → ℝ) × unitInterval × (x ⟶ y) =>
        (old w.1, w.2) := by
      unfold old
      fun_prop
    filter_upwards [(hc.tendsto (0, t, f)).eventually (hI.nonneg_near x y i t f)] with w hw
    simp only [FlowFraming.tube_extend, join_inl]
    exact hw

end StatementNotions.KhovanovFlow
