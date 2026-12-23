/-
Families of subspaces moved by a rational family of automorphisms.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# Bundles of subspaces

An invertible matrix takes a subspace to one whose orthogonal projector is rational in the matrix
and the projector.  So when a linear automorphism depends rationally on a subspace `W`, the pairs
of `W` and the image of a `U` are in regular bijection with the pairs `(W, U)`, and the Euler
characteristic is a product.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_bundle`: the Euler characteristic of such a family.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinates of the product of two subspaces are those of the two projectors in blocks. -/
theorem subspaceCoord_pairSubspace (W : Submodule ℂ (ι → ℂ)) (U : Submodule ℂ (κ → ℂ)) :
    subspaceCoord (pairSubspace W U) = matrixCoord
      (fromBlocks (toMatrix (subspaceCoord W)) 0 0 (toMatrix (subspaceCoord U))) := by
  refine subspaceCoord_eq_matrixCoord _ ?_ ?_ fun v => ?_
  · simp [fromBlocks_multiply, toMatrix_subspaceCoord_mul_self]
  · simp [fromBlocks_conjTranspose, conjTranspose_toMatrix_subspaceCoord]
  · simp only [pairSubspace, Submodule.mem_inf, Submodule.mem_comap,
      ← toMatrix_subspaceCoord_mulVec_eq_self_iff, fromBlocks_mulVec, zero_mulVec, add_zero,
      zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.funLeft_apply]
    rfl

/-- The coordinates of the pairs of a subspace in `X` and the image of one in `S₀` form a
constructible set of Euler characteristic the product. -/
theorem isConstructible_and_chi_bundle {X : Set (Submodule ℂ (ι → ℂ))}
    {S₀ : Set (Submodule ℂ (κ → ℂ))} (hX : IsConstructible (subspaceCoord '' X))
    (hS : IsConstructible (subspaceCoord '' S₀))
    (g : Submodule ℂ (ι → ℂ) → (κ → ℂ) ≃ₗ[ℂ] κ → ℂ)
    (hg : ∀ i k, ∃ φ, IsRationalOn φ (subspaceCoord '' X) ∧
      ∀ W ∈ X, φ (subspaceCoord W) = LinearMap.toMatrix' (g W).toLinearMap i k) :
    IsConstructible (subspaceCoord ''
        {P | ∃ W ∈ X, ∃ U ∈ S₀, P = pairSubspace W (U.map (g W).toLinearMap)}) ∧
      chi (subspaceCoord '' {P | ∃ W ∈ X, ∃ U ∈ S₀,
        P = pairSubspace W (U.map (g W).toLinearMap)}) =
        chi (subspaceCoord '' X) * chi (subspaceCoord '' S₀) := by
  choose φ hφ hφg using hg
  set A := subspaceCoord '' X
  set B := subspaceCoord '' S₀
  set G : (ι × ι × Bool → ℝ) → Matrix κ κ ℂ := fun z => Matrix.of fun i k => φ i k z
  have hG : ∀ W ∈ X, G (subspaceCoord W) = LinearMap.toMatrix' (g W).toLinearMap := fun W hW =>
    Matrix.ext fun i k => hφg i k W hW
  have hdet : ∀ z ∈ A, IsUnit (G z).det := by
    rintro _ ⟨W, hW, rfl⟩
    refine Matrix.isUnit_det_of_left_inverse
      (B := LinearMap.toMatrix' (g W).symm.toLinearMap) ?_
    rw [hG W hW, ← LinearMap.toMatrix'_mul, Module.End.mul_eq_comp, LinearEquiv.symm_comp,
      LinearMap.toMatrix'_id]
  let sW : ι × ι × Bool → (ι ⊕ κ) × (ι ⊕ κ) × Bool := fun t => (.inl t.1, .inl t.2.1, t.2.2)
  let sU : κ × κ × Bool → (ι ⊕ κ) × (ι ⊕ κ) × Bool := fun t => (.inr t.1, .inr t.2.1, t.2.2)
  let F : ((ι × ι × Bool) ⊕ (κ × κ × Bool) → ℝ) → (ι ⊕ κ) × (ι ⊕ κ) × Bool → ℝ := fun z =>
    matrixCoord (fromBlocks (toMatrix (z ∘ Sum.inl)) 0 0
      (imageProjector (G (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr))))
  let H : ((ι ⊕ κ) × (ι ⊕ κ) × Bool → ℝ) → (ι × ι × Bool) ⊕ (κ × κ × Bool) → ℝ := fun y =>
    Sum.elim (y ∘ sW) (matrixCoord (imageProjector (G (y ∘ sW))⁻¹ (toMatrix (y ∘ sU))))
  -- the part of the coordinates in which `H` is rational
  set Z : Set ((ι ⊕ κ) × (ι ⊕ κ) × Bool → ℝ) :=
    {y | y ∘ sW ∈ A} ∩ {y | toMatrix (y ∘ sU) * toMatrix (y ∘ sU) = toMatrix (y ∘ sU) ∧
      (toMatrix (y ∘ sU))ᴴ = toMatrix (y ∘ sU)}
  have hproj : IsAlgebraic {x : κ × κ × Bool → ℝ |
      toMatrix x * toMatrix x = toMatrix x ∧ (toMatrix x)ᴴ = toMatrix x} :=
    range_subspaceCoord (ι := κ) ▸ isAlgebraic_range_subspaceCoord
  have hZ : IsConstructible Z :=
    (hX.preimage_coordMap sW).inter (hproj.preimage_coordMap sU).isConstructible
  have hinj : ∀ (M N : Matrix κ κ ℂ), M * N = 1 → ∀ (s : Matrix κ κ ℂ) v,
      (N * s) *ᵥ v = 0 → s *ᵥ v = 0 := fun M N h s v hv => by
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h] using congrArg (M *ᵥ ·) hv
  have hHreg : IsRegularOn H Z := isRegularOn_sumElim_matrixCoord sW
    (isRationalOn_imageProjector
      (fun i k => IsRationalOn.nonsingInv
        (fun a b => (hφ a b).comp_coordMap sW fun y hy => hy.1)
        (fun y hy => (hdet _ hy.1).ne_zero) i k)
      (isRationalOn_toMatrix sU Z)
      fun y hy => det_imageProjector_ne_zero hy.2.1 hy.2.2
        (hinj _ _ (Matrix.mul_nonsing_inv _ (hdet _ hy.1)) _))
  set C := coordProd A B
  have hC : ∀ z ∈ C, toMatrix (z ∘ Sum.inr) * toMatrix (z ∘ Sum.inr) = toMatrix (z ∘ Sum.inr) ∧
      (toMatrix (z ∘ Sum.inr))ᴴ = toMatrix (z ∘ Sum.inr) ∧
      ∀ v, (G (z ∘ Sum.inl) * toMatrix (z ∘ Sum.inr)) *ᵥ v = 0 →
        toMatrix (z ∘ Sum.inr) *ᵥ v = 0 := by
    intro z hz
    obtain ⟨U, -, hU⟩ := hz.2
    rw [← hU]
    exact ⟨toMatrix_subspaceCoord_mul_self U, conjTranspose_toMatrix_subspaceCoord U,
      hinj _ _ (Matrix.nonsing_inv_mul _ (hdet _ hz.1)) _⟩
  have hFrat : ∀ p q, IsRationalOn (fun z => fromBlocks (toMatrix (z ∘ Sum.inl)) 0 0
      (imageProjector (G (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr))) p q) C := by
    intro p q
    rcases p with i | i <;> rcases q with k | k
    · exact isRationalOn_toMatrix Sum.inl C i k
    · exact IsRationalOn.const _ C
    · exact IsRationalOn.const _ C
    · exact isRationalOn_imageProjector
        (fun a b => (hφ a b).comp_coordMap Sum.inl fun z hz => hz.1)
        (isRationalOn_toMatrix Sum.inr C)
        (fun z hz => det_imageProjector_ne_zero (hC z hz).1 (hC z hz).2.1 (hC z hz).2.2) i k
  have hFreg : IsRegularOn F C := isRegularOn_matrixCoord hFrat
  have hFU : ∀ z, toMatrix (F z ∘ sU) =
      imageProjector (G (z ∘ Sum.inl)) (toMatrix (z ∘ Sum.inr)) := fun z => rfl
  have hFW : ∀ z, F z ∘ sW = z ∘ Sum.inl := fun z => funext fun ⟨i, k, b⟩ => by
    cases b <;> rfl
  have hFZ : MapsTo F C Z := fun z hz => by
    obtain ⟨h1, h2, -, -, -⟩ := imageProjector_spec (hC z hz).1 (hC z hz).2.1 (hC z hz).2.2
    refine ⟨?_, ?_⟩
    · show F z ∘ sW ∈ A
      rw [hFW]
      exact hz.1
    · simp only [mem_ofPred_eq, hFU]
      exact ⟨h1, h2⟩
  have hHF : ∀ z ∈ C, H (F z) = z := fun z hz => by
    funext t
    rcases t with t | t
    · exact congrFun (hFW z) t
    · show matrixCoord (imageProjector (G (F z ∘ sW))⁻¹ (toMatrix (F z ∘ sU))) t = _
      rw [hFW, hFU, imageProjector_imageProjector (Matrix.nonsing_inv_mul _ (hdet _ hz.1))
        (hC z hz).1 (hC z hz).2.1, matrixCoord_toMatrix]
      rfl
  set off : Set ((ι ⊕ κ) × (ι ⊕ κ) × Bool → ℝ) :=
    (fun y => y ∘ fun t : (ι × κ ⊕ κ × ι) × Bool =>
      Sum.elim (fun p => (Sum.inl p.1, Sum.inr p.2, t.2))
        (fun p => (Sum.inr p.1, Sum.inl p.2, t.2)) t.1) ⁻¹' {0}
  have hoff : IsConstructible off :=
    ((isAlgebraic_singleton 0).preimage_coordMap _).isConstructible
  have himage : F '' C = Z ∩ H ⁻¹' C ∩ off := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨hFZ hz, ?_⟩, ?_⟩
      · show H (F z) ∈ C
        rw [hHF z hz]
        exact hz
      · refine funext fun ⟨t, b⟩ => ?_
        rcases t with p | p <;> cases b <;> rfl
    · rintro y ⟨⟨hy, hHy⟩, hoff⟩
      refine ⟨H y, hHy, funext fun ⟨p, q, b⟩ => ?_⟩
      have h0 := fun t => congrFun hoff (t, b)
      rcases p with i | i <;> rcases q with k | k
      · cases b <;> rfl
      · cases b <;> exact (h0 (Sum.inl (i, k))).symm
      · cases b <;> exact (h0 (Sum.inr (i, k))).symm
      · show matrixCoord (imageProjector (G (y ∘ sW))
          (imageProjector (G (y ∘ sW))⁻¹ (toMatrix (y ∘ sU)))) (i, k, b) = y (sU (i, k, b))
        rw [imageProjector_imageProjector (Matrix.mul_nonsing_inv _ (hdet _ hy.1)) hy.2.1 hy.2.2,
          matrixCoord_toMatrix]
        rfl
  have hFC : IsConstructible (F '' C) :=
    himage ▸ (hHreg.isConstructible_preimage hZ (hX.coordProd hS)).inter hoff
  have hcoord : subspaceCoord '' {P | ∃ W ∈ X, ∃ U ∈ S₀,
      P = pairSubspace W (U.map (g W).toLinearMap)} = F '' C := by
    have hval : ∀ W ∈ X, ∀ U, F (Sum.elim (subspaceCoord W) (subspaceCoord U)) =
        subspaceCoord (pairSubspace W (U.map (g W).toLinearMap)) := fun W hW U => by
      have hmap : subspaceCoord (U.map (g W).toLinearMap) =
          matrixCoord (imageProjector (G (subspaceCoord W)) (toMatrix (subspaceCoord U))) := by
        rw [hG W hW, ← subspaceCoord_map U _ fun v _ hv => (g W).map_eq_zero_iff.1
          (by rwa [LinearMap.toMatrix'_mulVec] at hv), Matrix.toLin'_toMatrix']
      rw [subspaceCoord_pairSubspace, hmap, toMatrix_matrixCoord]
      rfl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨W, hW, U, hU, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨W, hW, (Sum.elim_comp_inl _ _).symm⟩, ⟨U, hU, (Sum.elim_comp_inr _ _).symm⟩⟩,
        hval W hW U⟩
    · rintro _ ⟨z, ⟨⟨W, hW, hWz⟩, U, hU, hUz⟩, rfl⟩
      refine ⟨_, ⟨W, hW, U, hU, rfl⟩, ?_⟩
      rw [← hval W hW U, hWz, hUz, Sum.elim_comp_inl_inr]
  rw [hcoord]
  refine ⟨hFC, ?_⟩
  rw [← chi_coordProd hX hS]
  exact (chi_eq_of_bijOn (hX.coordProd hS) hFC F H hFreg (hHreg.mono (image_subset_iff.2 hFZ))
    ⟨hHF, fun y ⟨z, hz, hzy⟩ => by rw [← hzy, hHF z hz]⟩ (mapsTo_image F C)
    fun y ⟨z, hz, hzy⟩ => by rw [← hzy, hHF z hz]; exact hz).symm

/-- **Bundles of subspaces.** The pairs of a subspace `W` in `X` and the image of one in `S₀`
under an automorphism rational in `W` have the product of the Euler characteristics. -/
theorem subspaceChi_bundle {X : Set (Submodule ℂ (ι → ℂ))} {S₀ : Set (Submodule ℂ (κ → ℂ))}
    (hX : IsConstructible (subspaceCoord '' X)) (hS : IsConstructible (subspaceCoord '' S₀))
    (g : Submodule ℂ (ι → ℂ) → (κ → ℂ) ≃ₗ[ℂ] κ → ℂ)
    (hg : ∀ i k, ∃ φ, IsRationalOn φ (subspaceCoord '' X) ∧
      ∀ W ∈ X, φ (subspaceCoord W) = LinearMap.toMatrix' (g W).toLinearMap i k) :
    subspaceChi {P | ∃ W ∈ X, ∃ U ∈ S₀, P = pairSubspace W (U.map (g W).toLinearMap)} =
      subspaceChi X * subspaceChi S₀ :=
  (isConstructible_and_chi_bundle hX hS g hg).2

end SkeinStructure.PlaneCurve

end
