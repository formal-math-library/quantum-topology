/-
The representations of the Dehn fillings of the figure-eight knot.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CharacterPoints
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FigureEightFilling
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.Skein.DehnFillingCount.FigureEightCharacters

/-!
# Regularity of the representation varieties of figure-eight fillings

For a filling of the figure-eight knot at a slope `p / q` with `p ≠ 0` and `|p| ≠ 4 |q|` every
representation is semisimple, the characters are the conjugation orbits and are finite in number,
the character scheme is reduced, and every first order deformation of a representation is a
conjugation. So the tangent space of the representation scheme at each representation is that of
its orbit, the condition under which Neithalath computes the framed Floer cohomology.

## Main results

* `FarTopology.SkeinFloer.FigureEight.regular_surgery`
-/

open scoped Manifold ContDiff MatrixGroups
open CharacterVariety Matrix TrivSqZeroExt

namespace FarTopology.SkeinFloer.FigureEight

/-- **Regularity of the fillings of the figure-eight knot.** -/
theorem regular_surgery {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    (T : Knot.Tube Knot.figureEight.toSphere) (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    IsReduced (CharRing ℂ (FundamentalGroup M x)) ∧
    Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
    (∀ ρ : FundamentalGroup M x →* SL(2, ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) →
        ∃ P : SL(2, ℂ), ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0) ∧
    (∀ ρ η : FundamentalGroup M x →* SL(2, ℂ), character ρ = character η →
      ∃ A, conjRep A ρ = η) ∧
    ∀ (ρ : FundamentalGroup M x →* SL(2, ℂ))
      (σ : FundamentalGroup M x →* SL(2, DualNumber ℂ)),
      (∀ g, (σ g).1.map fst = (ρ g).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  obtain ⟨-, -, hfd, hle⟩ :=
    Skein.figureEightFilling_characters_of_abs_ne hpq hp h4 T hT oM hM x
  obtain ⟨hred, hfin⟩ := isReduced_of_finrank_le_ncard hle
  obtain ⟨p', q', α, β, hpp, -, hgen, hf, -⟩ :=
    Skein.FigureEightFilling.exists_isFillingPair_fundamentalGroup hT hM x
  have hp' : p' ≠ 0 := by rw [← abs_ne_zero, hpp, abs_ne_zero]; exact hp
  have : Group.FG (FundamentalGroup M x) :=
    Group.fg_iff.2 ⟨{α, β}, hgen, Set.toFinite _⟩
  have hd : ∀ ρ : FundamentalGroup M x →* SL(2, ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) →
        ∃ P : SL(2, ℂ), ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0 := fun ρ hρ =>
    ((not_exists_eigenvector_or_eq hp' hf ρ).resolve_left (not_not_intro hρ)).elim
      (exists_conj_diag hp' hgen ρ)
  refine ⟨hred, hfin, hd, fun ρ η h =>
    exists_conjRep_eq_of_character_eq_of_diagonalisable hd h, fun ρ σ hσ => ?_⟩
  rcases not_exists_eigenvector_or_eq hp' hf ρ with hirr | ⟨he, hpow⟩
  · exact (existsUnique_deformation_eq_commutator hirr hσ).exists
  · have hmap : ∀ g, Matrix.SpecialLinearGroup.map (fstHom ℂ ℂ ℂ).toRingHom (σ g) = ρ g :=
      fun g => Subtype.ext (hσ g)
    obtain ⟨Q, hQ, hQσ⟩ := exists_conj_const (fstHom ℂ ℂ ℂ) (fun _ _ => dualNumber_mul_eq_zero)
      hp' hf hgen σ (by rw [hmap, hmap, he]) (by rw [hmap, hpow])
    exact exists_commutator_eq_of_conj_const hσ hQ hQσ

end FarTopology.SkeinFloer.FigureEight
