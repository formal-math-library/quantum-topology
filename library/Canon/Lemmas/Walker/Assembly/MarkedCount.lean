/-
The corrected count of a Heegaard splitting in terms of classes of representations of its surface.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.Walker.Assembly.GroupModel
import Canon.Lemmas.Walker.Assembly.Words

/-!
# The corrected count in terms of classes

The corrected count of a Heegaard splitting is defined with the characters of the surface minus a
disc.  Here the correction terms are those of the abelian classes of representations of the closed
surface that extend to both handlebodies.

## Main results

* `ComparisonTheorems.Walker.isCorrectedCount_iff_exists_correctionValues`
-/

open Function Matrix Set
open SU2Rep (RepSpace)
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {W₁ W₂ : Set M}

/-- The homology matrix of a marking, with the maps that pass through the closed surface, has a
positive determinant. -/
theorem det_homologyMatrix_pos {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {hx₀ : x₀ ∈ W₁ ∩ W₂}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
    (h : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    0 < (homologyMatrix c x₁ x₂
      ((inclusionHom inter_subset_left hx₀).comp (inclusionHom sdiff_subset hψ))
      ((inclusionHom inter_subset_right hx₀).comp (inclusionHom sdiff_subset hψ))).det :=
  have e {B : Set M} (h : W₁ ∩ W₂ ⊆ B) : inclusionHom (sdiff_subset.trans h) hψ =
      (inclusionHom h hx₀).comp (inclusionHom sdiff_subset hψ) :=
    MonoidHom.ext <| FundamentalGroup.map_comp_apply ⟨Set.inclusion h, continuous_inclusion h⟩
      ⟨Set.inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ ⟨x₀, hψ⟩
  (congrArg₂ (IsPositiveBasis _ _ _) (e _) (e _)).mp h.2.2.2

/-- **The corrected count in terms of classes** of representations of the Heegaard surface: the
order of the first homology group times the count is the sum of the correction terms `I` of the
abelian classes that extend to both handlebodies, minus the intersection number of the irreducible
ones. -/
theorem isCorrectedCount_iff_exists_correctionValues [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {hs : Manifold3.IsHeegaardSplitting g W₁ W₂} {v : ℝ} :
    IsCorrectedCount o hs v ↔
      ∃ (x₀ : M) (hx₀ : x₀ ∈ W₁ ∩ W₂)
        (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ)
        (ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
        (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩))
        (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))
        (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩))
        (Φ : ℝ → Equiv.Perm
          (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* specialUnitaryGroup (Fin 2) ℂ)),
        haveI := hs.hasTraceCharts_fst hx₀.1
        haveI := hs.hasTraceCharts_snd hx₀.2
        haveI := hs.hasTraceCharts_inter hx₀
        let p := inclusionHom sdiff_subset hψ
        let j₁ := inclusionHom inter_subset_left hx₀
        let j₂ := inclusionHom inter_subset_right hx₀
        let A := {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}
        IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧ IsStratifiedIsotopy Φ ∧
          ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus _))
            (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus _))
            (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (SU2Rep.irreducibleLocus _))
            (r₁ : SU2Rep.irreducibleLocus _ → SU2Rep.irreducibleLocus _)
            (r₂ : SU2Rep.irreducibleLocus _ → SU2Rep.irreducibleLocus _) (I : RepSpace _ → ℝ),
            IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
            IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∧
            IsSymplecticOrientation (p ∘ evenTerms c) (p ∘ oddTerms c) oS ∧
            IsMovedRestriction j₁ (Φ 1) r₁ ∧ IsMovedRestriction j₂ id r₂ ∧
            Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂ ∧
            (∀ χ ∈ A, MeetCleanly (Φ 1 '' extendableReps j₁) (extendableReps j₂) χ ∧
              correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
                {I (RepSpace.mk (abelianRep χ))}) ∧
            Manifold3.firstHomologyOrder M * v =
              (∑ᶠ x ∈ (fun χ => RepSpace.mk (abelianRep χ)) '' A, I x) -
                Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  refine exists_congr fun x₀ => exists_congr fun hx₀ => exists_congr fun ψ => exists_congr fun hψ =>
    exists_congr fun ℓ => exists_congr fun c => exists_congr fun x₁ => exists_congr fun x₂ =>
      exists_congr fun Φ => and_congr_right fun hm => and_congr_right fun hΦ => ?_
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have key (hp : SU2Rep.IsStandardGenerators (inclusionHom sdiff_subset hψ ∘ evenTerms c)
      (inclusionHom sdiff_subset hψ ∘ oddTerms c)) :=
    isCorrectedIntersection_iff (j₁ := inclusionHom inter_subset_left hx₀)
      (j₂ := inclusionHom inter_subset_right hx₀) hΦ hp
      (surjective_and_ker_eq_of_isStandardGenerators _ _ hp).1
      (FarTopology.SkeinFloer.Splitting.surjective_map_surface_fst hs ⟨x₀, hx₀⟩)
      (FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd hs ⟨x₀, hx₀⟩)
      (det_homologyMatrix_pos hm).ne' (w := Manifold3.firstHomologyOrder M * v)
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, -, -, hS, -⟩ := id h
    exact (key hS.1).1 h
  · intro h
    obtain ⟨_, _, _, _, _, _, -, -, hS, -⟩ := id h
    exact (key hS.1).2 h

end ComparisonTheorems.Walker
