/-
Products of the neck twist and the bridge twist of the standard handlebody, and the matrices of
composites and inverses of linear maps on a finite family of vectors.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Twists
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Skein.Functoriality

/-!
# Products of the two disc twists

The neck twist and the bridge twist of the neighbourhood of the standard handlebody restrict to
Dehn twists of the standard surface.  This file composes them: the product of the neck twist
with the bridge twist, or with its inverse, is an orientation-preserving diffeomorphism of the
neighbourhood which restricts to the product of the Dehn twists and acts on the skein module by
the composite of the actions.  It also contains the linear algebra used to pass from the
matrices of the two twists on a finite family of classes to the matrix of such a product.

## Main results

* `QuantumRep.comp_apply_eq_sum_mul_smul`: the matrix of a composite on a finite family.
* `QuantumRep.apply_eq_sum_inv_smul_of_comp_eq_id`: the matrix of a left inverse.
* `QuantumRep.exists_twistProduct`: the products of the two twists.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

section Family

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {n : ℕ}

/-- If two linear maps send each vector of a finite family to the combinations of the family
given by the columns of the matrices `P` and `Q`, their composite does so with the matrix
`P * Q`. -/
theorem comp_apply_eq_sum_mul_smul {φ ψ : V →ₗ[R] V} {N : Fin n → V}
    {P Q : Matrix (Fin n) (Fin n) R} (hφ : ∀ i, φ (N i) = ∑ k, P k i • N k)
    (hψ : ∀ i, ψ (N i) = ∑ k, Q k i • N k) (i : Fin n) :
    φ (ψ (N i)) = ∑ k, (P * Q) k i • N k := by
  rw [hψ, map_sum]
  simp_rw [map_smul, hφ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

/-- If a linear map `φ` sends each vector of a finite family to the combination of the family
given by the columns of an invertible matrix `Q`, a left inverse of `φ` does so with the inverse
matrix. -/
theorem apply_eq_sum_inv_smul_of_comp_eq_id {φ ψ : V →ₗ[R] V} {N : Fin n → V}
    {Q : Matrix (Fin n) (Fin n) R} (hQ : IsUnit Q.det) (h : ψ ∘ₗ φ = LinearMap.id)
    (hφ : ∀ i, φ (N i) = ∑ k, Q k i • N k) (i : Fin n) :
    ψ (N i) = ∑ k, Q⁻¹ k i • N k := by
  have h1 : ∀ l, N l = ∑ k, Q k l • ψ (N k) := fun l => by
    have h2 := congrArg ψ (hφ l)
    rw [← LinearMap.comp_apply, h, LinearMap.id_apply, map_sum] at h2
    simpa only [map_smul] using h2
  calc ψ (N i) = ∑ k, (Q * Q⁻¹) k i • ψ (N k) := by
        rw [Matrix.mul_nonsing_inv Q hQ]
        simp [Matrix.one_apply, ite_smul]
    _ = ∑ l, Q⁻¹ l i • ∑ k, Q k l • ψ (N k) := by
        simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm]
    _ = ∑ l, Q⁻¹ l i • N l := by simp_rw [← h1]

end Family

variable {g : ℕ} {ε : ℝ}

/-- The two twists of the neighbourhood of the handlebody and a product of them: the composite
of the neck twist with the bridge twist or with its inverse preserves orientation, restricts on
the standard surface to the product of the Dehn twists, and acts on the skein module by the
composite of the actions. -/
theorem exists_twistProduct (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) (A : ℂˣ) :
    (∃ (F : handleNbhd hg ε ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ handleNbhd hg ε)
      (f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g))),
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)).Preserves
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) F ∧
      (∀ (p : Surface.standard g) (q : handleNbhd hg ε),
        (q : EuclideanSpace ℝ (Fin 3)) = p → ((F q : handleNbhd hg ε) : EuclideanSpace ℝ (Fin 3)) =
          ((f : Surface.standard g ≃ₜ Surface.standard g) p : EuclideanSpace ℝ (Fin 3))) ∧
      SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A F =
        (SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (neckTwist hg hε)).comp
        (SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (bridgeTwist hg hε hε'))) ∧
    ∃ (F : handleNbhd hg ε ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ handleNbhd hg ε)
      (f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g))),
      ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)).Preserves
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) F ∧
      (∀ (p : Surface.standard g) (q : handleNbhd hg ε),
        (q : EuclideanSpace ℝ (Fin 3)) = p → ((F q : handleNbhd hg ε) : EuclideanSpace ℝ (Fin 3)) =
          ((f : Surface.standard g ≃ₜ Surface.standard g) p : EuclideanSpace ℝ (Fin 3))) ∧
      SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A F =
        (SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (neckTwist hg hε)).comp
        (SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (bridgeTwist hg hε hε').symm) := by
  have hoa := preserves_neckTwist hg hε
  have hob := preserves_bridgeTwist hg hε hε'
  have hobs := hob.diffeomorph_symm
  refine ⟨⟨(bridgeTwist hg hε hε').trans (neckTwist hg hε),
      neckDehnTwist hg hε * bridgeDehnTwist hg hε hε', hob.diffeomorph_trans hoa, ?_, ?_⟩,
    ⟨(bridgeTwist hg hε hε').symm.trans (neckTwist hg hε),
      neckDehnTwist hg hε * (bridgeDehnTwist hg hε hε')⁻¹, hobs.diffeomorph_trans hoa, ?_, ?_⟩⟩
  · intro p q hq
    have h1 := bridgeTwist_eq_bridgeDehnTwist hg hε hε' p q hq
    exact neckTwist_eq_neckDehnTwist hg hε _ _ h1
  · rw [Diffeomorph.coe_trans]
    exact SkeinModule.map_comp (neckTwist hg hε).contMDiff (neckTwist hg hε).injective hoa
      (bridgeTwist hg hε hε').contMDiff (bridgeTwist hg hε hε').injective hob
  · intro p q hq
    set p' : Surface.standard g :=
      ((bridgeDehnTwist hg hε hε')⁻¹ : Surface.diffeoGroup (Surface.standardOrientation g)
        (∅ : Set (Surface.standard g))).1 p with hp'
    have hmem : (p' : EuclideanSpace ℝ (Fin 3)) ∈ handleSet g ε :=
      standard_subset_handleSet hg hε p'.2
    have h1 := bridgeTwist_eq_bridgeDehnTwist hg hε hε' p' ⟨p', hmem⟩ rfl
    have h2 : ((bridgeDehnTwist hg hε hε' : Surface.standard g ≃ₜ Surface.standard g) p') = p := by
      rw [hp']
      exact (bridgeDehnTwist hg hε hε').1.apply_symm_apply p
    have h3 : bridgeTwist hg hε hε' ⟨p', hmem⟩ = q := Subtype.ext (by rw [h1, h2, hq])
    have h4 : (bridgeTwist hg hε hε').symm q = ⟨p', hmem⟩ := by
      rw [← h3, Diffeomorph.symm_apply_apply]
    show ((neckTwist hg hε ((bridgeTwist hg hε hε').symm q) : handleNbhd hg ε) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [h4]
    exact neckTwist_eq_neckDehnTwist hg hε p' ⟨p', hmem⟩ rfl
  · rw [Diffeomorph.coe_trans]
    exact SkeinModule.map_comp (neckTwist hg hε).contMDiff (neckTwist hg hε).injective hoa
      (bridgeTwist hg hε hε').symm.contMDiff (bridgeTwist hg hε hε').symm.injective hobs

end QuantumRep
