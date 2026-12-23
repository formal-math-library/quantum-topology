/-
The sections on the cylinder do not depend on the frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedJets

/-!
# The sections in another frame

On a closed manifold the bounds on the derivatives of a path of pairs hold in one frame exactly
when they hold in any other, so the decaying sections and the orientation sections are those of
every frame of the orientation.

* `FarTopology.InstantonClosed.sections_frame_eq`: the decaying sections.
* `FarTopology.InstantonClosed.orientationSections_frame_eq`: the orientation sections.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] in
/-- Turning the components by the unit matrix does nothing. -/
theorem turnPair_one (u : Pair M) : turnPair (fun _ => 1) u = u := by
  simp [turnPair, matForm_one]

/-- The decaying sections of one frame are those of another. -/
theorem sections_frame_eq (e e' : OrientedFrame o) : sections e = sections e' := by
  have key : ∀ f f' : OrientedFrame o, sections f ⊆ sections f' :=
    fun f f' u ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, by
      simpa [turnPair_one] using isExpSmall_turnPair (e := f) (e' := f') (T := fun _ => 1)
        (fun _ _ => contMDiff_const) (⟨h₁, h₂⟩ : IsSmoothPairPath u) h₄⟩
  exact (key e e').antisymm (key e' e)

/-- **The orientation sections of one frame are those of another.** -/
theorem orientationSections_frame_eq (e e' : OrientedFrame o) :
    orientationSections e = orientationSections e' := by
  have key : ∀ f f' : OrientedFrame o, orientationSections f ⊆ orientationSections f' :=
    fun f f' u ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, by
      simpa [turnPair_one] using isExpSmall_turnPair (e := f) (e' := f') (T := fun _ => 1)
        (fun _ _ => contMDiff_const) (⟨h₁, h₂⟩ : IsSmoothPairPath u) h₄,
      fun η hη j w => by
        simpa [turnPair_one] using exists_bound_turnPair (e := f) (e' := f') (T := fun _ => 1)
          (fun _ _ => contMDiff_const) (⟨h₁, h₂⟩ : IsSmoothPairPath u) (S := Iic 0)
          (φ := fun t => Real.exp (η * |t|)) (fun _ _ => (Real.exp_pos _).le) j w
          (fun v => h₅ η hη j v)⟩
  exact (key e e').antisymm (key e' e)

end FarTopology.InstantonClosed

end
