/-
Lemmas only: a family of systems that extends a system of a diagram with linked cappings.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Family

/-!
# Systems carried from a diagram with linked cappings

The systems of a diagram whose cappings can be chosen to link only linked generators belong to
families of systems on all diagrams, such that the systems that differ from these by one family of
characters have the same groups.

## Main results

* `StatementNotions.SuturedFloer.exists_carried`: the family.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured FarFloer.Sutured FurtherTheory.SuturedGraded
open FurtherNotions.SuturedTransfer
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace StatementNotions.SuturedFloer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A system carried to all diagrams.**  Let an admissible diagram have a connected surface, or
two circles in each component that has one, or disks between any two generators of one structure.
Then each of its systems belongs to a family of systems on all diagrams: the systems that differ
from these by one family of characters have the same groups. -/
theorem exists_carried (hγ : γ.IsBalanced) {D₀ : BalancedDiagram γ} [Nonempty D₀.Surface]
    (h₀ : D₀.IsAdmissible) (hlink : ConnectedSpace D₀.Surface ∨
      (∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) ∨
      ∀ (x y : D₀.Generator) (s : γ.Spinc), D₀.IsGeneratorSpinc x s → D₀.IsGeneratorSpinc y s →
        Nonempty (WhitneyClass (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper)) x.1 y.1))
    (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper)) (or₀ : T₀.Orientations) :
    ∃ carried : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
        (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), T.Orientations,
      carried D₀ T₀ = or₀ ∧
        ∀ δ, ∃ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ),
          ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
            ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
              SurfaceFloerData.IsDifference (carried D T) or δ → IsSuturedFloerHomology or A B := by
  choose G hG hgen using fun s : γ.Spinc => exists_hasTwistedGroupsIn (O := {s}) h₀
    (hasTwistedCore hγ h₀) (exists_linkedCappings hlink) T₀ or₀
  -- the systems with their groups
  have hX : ∀ (D : BalancedDiagram γ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), ∃ or : T.Orientations,
        (D₀ = D → HEq T₀ T → HEq or₀ or) ∧ (D.IsAdmissible → ∀ s χ or₁,
          DiffersIn {s} χ or or₁ → T.HoldsForGenericPath fun J =>
            Nonempty (T.homology J or₁ (generatorsIn {s} D) ≃+ G s χ)) := fun D hne T => by
    by_cases h : D₀ = D ∧ HEq T₀ T
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      exact ⟨or₀, fun _ _ => HEq.rfl, fun _ => hgen⟩
    have h' : ∀ {or : T.Orientations}, D₀ = D → HEq T₀ T → HEq or₀ or := fun h₁ h₂ =>
      absurd ⟨h₁, h₂⟩ h
    by_cases hD : D.IsAdmissible
    · choose ors hors using fun s => ((hG s).transfer hγ h₀ hD).exists_orientations hD T
      obtain ⟨or, hor⟩ := exists_differsIn_glue ors
      exact ⟨or, h', fun _ s χ or₁ hd => hors s χ or₁ (hor s χ or₁ hd)⟩
    · obtain ⟨or⟩ := SurfaceFloerData.nonempty_orientations T
      exact ⟨or, h', fun h => absurd h hD⟩
  choose c hc₀ hc using hX
  refine ⟨fun D hne T => c D hne T, (eq_of_heq (hc₀ D₀ _ T₀ rfl HEq.rfl)).symm,
    fun δ => ⟨ModuleCat.of ℤ (⨁ s, G s (δ s)), fun s => G s (δ s), fun D _ hD T or hd =>
      isSuturedFloerHomology_directSum hD fun s => ?_⟩⟩
  refine (hc D _ T hD s (δ s) or fun x hx φ P η hP hη => ?_).mono fun J hJ => ?_
  · exact isDifference_iff.1 hd x s (by rwa [generatorsIn_singleton] at hx) φ P η hP hη
  · rwa [generatorsIn_singleton] at hJ

end StatementNotions.SuturedFloer

end
