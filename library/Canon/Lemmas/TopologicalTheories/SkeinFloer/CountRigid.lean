/-
The rank of the framed cohomology of a three-manifold with rigid fundamental group.
-/
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedCover
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.PieceHypercohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedGenerators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Count
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedOrientingForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality

/-!
# The count for spaces with rigid fundamental group

When at every base point the reducible representations are diagonalisable, the first-order
deformations are conjugations and there are `N` characters, a space with a marked Heegaard
splitting has `HP_#^0` of dimension `N`: for each marked splitting charts cover the intersection,
one family has connected fibres over it and the vanishing cycles have generators of the stalks on
the orbit pieces.

## Main results

* `FarTopology.SkeinFloer.hasFramedFloerRank_zero_of_rigid`
-/

open CategoryTheory TopologicalSpace Topology Set Manifold3 CharacterVariety Matrix TrivSqZeroExt
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

/-- **The count for rigid spaces.** -/
theorem hasFramedFloerRank_zero_of_rigid (k : Type) [Field k] [CharZero k] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (N : ℕ)
    (hsplit : ∃ (g : ℕ) (U₀ U₁ : Set Y),
      IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁))
    (hN : ∀ y : Y,
      (∀ τ : FundamentalGroup Y y →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
      (∀ (ρ : FundamentalGroup Y y →* SL(2, ℂ)) (σ : FundamentalGroup Y y →* SL(2, DualNumber ℂ)),
        (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
      Finite (CharRing ℂ (FundamentalGroup Y y) →ₐ[ℂ] ℂ) ∧
      (characterSet (FundamentalGroup Y y)).ncard = N) :
    HasFramedFloerRank k Y 0 N := by
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  have hcount : ∀ (g : ℕ) (U₀ U₁ : Set Y), IsHeegaardSplitting g U₀ U₁ →
      ∀ (μ : SplittingMarking g U₀ U₁),
        (∃ K, IsPerverseSheafOfPair μ.framedPair k K) ∧
        ∀ K, IsPerverseSheafOfPair μ.framedPair k K →
          Module.rank k ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection 0).obj K) =
            (N : Cardinal) := by
    intro g U₀ U₁ h μ
    obtain ⟨hd, hrig, hfin, hcard⟩ := hN μ.base.1
    have hP := exists_intersection_pieces_hypercohomology k h2 h μ hd hrig
    obtain ⟨ι, _, Z, e, m, hι, he, hdis, hcov, hdeg, hval⟩ := hP
    obtain ⟨hcharts, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
    have hdim : ∀ i, ∀ x ∈ pieceOpens (he i), ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
        (∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1) →
          Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i :=
      fun i x hx => hdeg i x (by obtain ⟨z, -, rfl⟩ := hx; exact ⟨z, rfl⟩)
    have hG := μ.nonempty_stalkGenerators h k hrig (fun i => pieceOpens (he i)) m
      (fun a b hab => disjoint_iff.2 (pieceOpens_inf_eq_bot he hdis hab)) hdim
      (fun i ⟨x, hx⟩ => by
        obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
        have hle : m i ≤ g * 3 := (hdim i x hx η hη).symm ▸
          finrank_range_commutatorMap_le h μ η fun σ hσ => (hrig η σ hσ).imp fun _ hA => hA.2
        let e : Fin μ.framedPair.halfDim ≃ Fin (g * 3 - m i) ⊕ Fin (m i) :=
          (finCongr (Nat.sub_add_cancel hle).symm).trans finSumFinEquiv.symm
        exact ⟨_, e, exists_isOrientingForm_framedPair h μ hd hrig e
          (Subtype.coe_image_subset _ _) (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hdim i y hy)⟩)
      fun n l e ν c' c f z D => D.stalkHomologyMap_element k f
    have hboth := StalkGenerators.exists_and_rank_eq_card he hdis hcov hG.some 0
      (fun i => (hval i).2) hcharts c S hsurj hopen hconn
    exact ⟨hboth.1, fun K hK => by rw [hboth.2 K hK, hι, hcard]⟩
  refine ⟨?_, fun g U₀ U₁ h μ => (hcount g U₀ U₁ h μ).2⟩
  obtain ⟨g, U₀, U₁, h, ⟨μ⟩⟩ := hsplit
  obtain ⟨K, hK⟩ := (hcount g U₀ U₁ h μ).1
  exact ⟨g, U₀, U₁, h, μ, K, hK⟩

end FarTopology.SkeinFloer

end
