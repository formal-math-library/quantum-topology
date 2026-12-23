import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops

/-!
# Points of loops over fields

Over a field that contains the ground field, too, the point of a loop of level `N` is the one given
by its windows.

## Main results

* `SatakeTheory.OneLabel.HasLevel.isBounded`
* `SatakeTheory.OneLabel.windowPoint_eq_loopPoint_of_field`
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {K : Type u} [Field K] [Algebra k K] {g : LoopGroup k H K}

theorem HasLevel.isBounded (hg : HasLevel ρ N g) : ρ.IsBounded N g :=
  (ρ.isBounded_iff N).2 fun j => ⟨hg.1 j, hg.2 j⟩

/-- The rows of the window. -/
theorem span_windowMatrix_of_field (hg : HasLevel ρ N g) (j : Fin ρ.count) :
    Submodule.span K (Set.range (windowMatrix ρ N g j).row) = ρ.window N g j := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(p.down.1, p.down.2), funext fun q => ?_⟩
    exact (windowMatrix_apply g j p q).symm
  · rw [MatrixRealisation.window, Submodule.span_le]
    rintro _ ⟨⟨b, i⟩, rfl⟩
    by_cases hi : i < 2 * N
    · refine Submodule.subset_span ⟨⟨b, ⟨i, hi⟩⟩, funext fun q => ?_⟩
      exact windowMatrix_apply g j _ q
    · refine (congrArg (· ∈ Submodule.span K _) (funext fun q => hg.1 j _ _ _ ?_)).mpr
        (zero_mem _)
      have := q.down.2.2
      omega

/-- **The point of a loop over a field is that of its windows.** -/
theorem windowPoint_eq_loopPoint_of_field (hg : HasLevel ρ N g) :
    windowPoint hg = (ρ.loopPoint N g).left := by
  obtain ⟨d, M, J, hd, hJ, hM⟩ : ∃ (d : ρ.AmbientDim N)
      (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) K) (J : ∀ j, Fin (d j) → ρ.Slots j N),
      (∀ j, Module.finrank K (ρ.window N g j) = d j) ∧
        (∀ j, IsUnit ((M j).submatrix id (J j)).det) ∧
          ∀ j, Submodule.span K (Set.range (M j).row) = ρ.window N g j := by
    choose M J hJ hM using fun j => Grassmannian.exists_frame (ρ.window N g j)
    exact ⟨fun j => ⟨_, ρ.finrank_window_lt N g j⟩, M, J, fun j => rfl, hJ, hM⟩
  have h : IsFramedPoint (K := k) (windowKernel ρ N g) (ρ.loopPoint N g).left :=
    ⟨d, M, J, hJ, fun j => ker_eq_of_span_row_eq
      ((span_windowMatrix_of_field hg j).trans (hM j).symm),
      FurtherNotions.SchubertVariety.loopPoint_left_eq_ambientPoint ρ N g hd M J hJ hM⟩
  exact IsLatticePoint.unique hg.projective (isLatticePoint_windowPoint hg)
    (isLatticePoint_of_forall fun p => ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, h.map _⟩)

end SatakeTheory.OneLabel

end
