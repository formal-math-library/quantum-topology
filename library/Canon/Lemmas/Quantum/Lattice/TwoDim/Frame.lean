/-
Representations that split after an automorphism are frames for cone automorphisms.
-/
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Canon.Lemmas.Quantum.Lattice.TwoDim.IndexData

/-!
# Frames from product vectors

An irreducible representation with a unit vector whose functional is a product over a set of sites
and its complement generates a factor of type I on the algebra of that set.  An irreducible
representation that has such a vector after composing with an automorphism commuting with those
supported in two sets on either side is a frame for the two sets.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.isTypeI_of_product_vector`: the factor of type I.
* `Quantum.Lattice.IsConeFrame.of_product_vector`: the frame.
-/

open scoped InnerProductSpace

universe u

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A product vector gives a factor of type I.** -/
theorem IsQuasiLocalAlgebra.isTypeI_of_product_vector (hι : IsQuasiLocalAlgebra d ι)
    {σ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hσ : σ.IsIrreducibleRep) {S : Set V} {v : H} (hv : ‖v‖ = 1)
    (hprod : ∀ a ∈ hι.regionAlgebra S, ∀ b ∈ hι.regionAlgebra Sᶜ,
      ⟪v, σ (b * a) v⟫_ℂ = ⟪v, σ b v⟫_ℂ * ⟪v, σ a v⟫_ℂ) :
    (σ.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI := by
  classical
  have hsum : ∀ x, VonNeumannAlgebra.vecSum (lp.single (E := fun _ : Unit => H) 2 () v) x =
      ⟪v, x v⟫_ℂ := fun x => by
    simp [VonNeumannAlgebra.vecSum_eq_tsum, tsum_fintype]
  refine isTypeI_restrict_of_product hσ (ξ := lp.single (E := fun _ : Unit => H) 2 () v)
    (fun h => ?_) fun a ha b hb => ?_
  · have := hsum 1
    rw [h, VonNeumannAlgebra.vecSum_one] at this
    simp [inner_self_eq_norm_sq_to_K, hv] at this
  · rw [hsum, hsum, hsum, ← map_mul]
    exact hprod a ha b hb

/-- **An irreducible representation with a product vector after an automorphism is a frame.** -/
theorem IsConeFrame.of_product_vector {hι : IsQuasiLocalAlgebra d ι}
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducibleRep) {Θ : A ≃⋆ₐ[ℂ] A} {L R S : Set V}
    (hR : R ⊆ S) (hL : L ⊆ Sᶜ) (hΘR : ∀ g ∈ hι.supportedAut R, Commute Θ g)
    (hΘL : ∀ f ∈ hι.supportedAut L, Commute Θ f) {v : H} (hv : ‖v‖ = 1)
    (hprod : ∀ a ∈ hι.regionAlgebra S, ∀ b ∈ hι.regionAlgebra Sᶜ,
      ⟪v, π (Θ.symm (b * a)) v⟫_ℂ =
        ⟪v, π (Θ.symm b) v⟫_ℂ * ⟪v, π (Θ.symm a) v⟫_ℂ) :
    IsConeFrame hι π L R := by
  set σ := π.comp (Θ.symm : A →⋆ₐ[ℂ] A)
  have hσ : σ.IsIrreducibleRep := ⟨hπ.1, fun T hT hinv => hπ.2 T hT fun b x hx => by
    have h := hinv (Θ b) x hx
    change π (Θ.symm (Θ b)) x ∈ T at h
    rwa [StarAlgEquiv.symm_apply_apply] at h⟩
  have hI := hι.isTypeI_of_product_vector hσ hv hprod
  have he : σ.comp (Θ : A →⋆ₐ[ℂ] A) = π := StarAlgHom.ext fun a => by
    show π (Θ.symm (Θ a)) = π a
    rw [StarAlgEquiv.symm_apply_apply]
  refine ⟨Set.disjoint_of_subset hL hR disjoint_compl_left, hπ, ?_, ?_⟩
  · intro f hf g hg w hw
    rw [← he] at hw ⊢
    exact hι.exists_isImplementer_of_mul hI hR hL hΘR hΘL hf hg hw
  · intro f hf g hg u w hu hw
    rw [← he] at hu hw
    exact hι.commute_of_isImplementer hσ hI hR hL hΘR hΘL hf hg hu hw

end Quantum.Lattice
