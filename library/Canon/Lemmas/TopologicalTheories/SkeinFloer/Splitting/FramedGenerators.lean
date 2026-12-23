/-
Generators of the stalks for the framed pair of a marked splitting.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CleanIntersection
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Count
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorDescent
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorPieces
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.PointGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.StalkGenerators

/-!
# Generators for the framed pair

When first-order deformations of the representations are conjugations every point of the
intersection of the framed Lagrangians is clean, with as many common tangents as the dimension of
the coboundaries.  Pieces on which that dimension is constant and which are oriented therefore
carry generators of the stalks of the vanishing cycles.

## Main results

* `FarTopology.SkeinFloer.SplittingMarking.exists_rep_of_mem_intersection`
* `FarTopology.SkeinFloer.SplittingMarking.nonempty_stalkGenerators`
-/

open Set Manifold3 CharacterVariety Matrix TrivSqZeroExt TopologicalSpace
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)

include h in
/-- Every point of the intersection is the tuple of values of a representation of the space. -/
theorem SplittingMarking.exists_rep_of_mem_intersection (x : μ.framedPair.intersection) :
    ∃ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      ∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1 := by
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  have hI := (exists_homeomorph_intersection μ h).2
  obtain ⟨E, hE⟩ := hI
  exact ⟨E.symm x, fun s => by
    have h' := hE (E.symm x) s
    rwa [Homeomorph.apply_symm_apply] at h'⟩

include h in
/-- **Generators on oriented pieces of constant orbit dimension.** -/
theorem SplittingMarking.nonempty_stalkGenerators (k : Type) [Field k]
    (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y μ.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    {ι : Type} (Z : ι → Opens μ.framedPair.intersection) (m : ι → ℕ)
    (hd : Pairwise fun a b => Disjoint (Z a) (Z b))
    (hdim : ∀ i, ∀ x ∈ Z i, ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i)
    (hν : ∀ i, (Z i : Set μ.framedPair.intersection).Nonempty → ∃ (n : ℕ)
      (e : Fin μ.framedPair.halfDim ≃ Fin n ⊕ Fin (m i))
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin (m i)]→ₗ[ℂ] ℂ),
      IsOrientingForm μ.framedPair e (Subtype.val '' (Z i : Set μ.framedPair.intersection)) ν)
    (hpull : ∀ (n l : ℕ) (e : Fin μ.framedPair.halfDim ≃ Fin n ⊕ Fin l)
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin l]→ₗ[ℂ] ℂ)
      (c' c : ChartFamily μ.framedPair) (f : ChartFamily.Hom c' c) (z : c'.crit)
      (D : OrientedDatum c e ν (f.critMap z)),
      stalkHomologyMap (f.vanishingCyclesPullback k) z (-(l : ℤ)) (D.element k) =
        (D.pullback f).element k) :
    Nonempty (StalkGenerators μ.framedPair k Z fun i => -(m i : ℤ)) := by
  refine nonempty_stalkGenerators_of_nonempty_pieces k hd (fun i x hx => ?_) hν hpull
  obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
  rw [← hdim i x hx η hη]
  refine isCleanAt_framedPair h μ η (fun σ hσ => ?_) hη
  obtain ⟨A, -, hA⟩ := hrig η σ hσ
  exact ⟨A, hA⟩

end FarTopology.SkeinFloer

end
