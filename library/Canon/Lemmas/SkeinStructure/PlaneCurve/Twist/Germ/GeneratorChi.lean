/-
Ideals by their number of generators, seen through a surjection from a truncation.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# Ideals by their number of generators

A surjection `π : R/𝔪^N → ℂ^σ` whose kernel lies in every ideal of colength `l` carries these
ideals to subspaces.  In a basis adapted to `π` the projector with kernel an ideal is the
complement of that onto the subspace, bordered by zeros, so the pieces with a given number of
generators keep their Euler characteristic, and so do the nested Hilbert schemes over them.

## Main definitions

* `SkeinStructure.PlaneCurve.generatorSubspaces`: the images of the ideals with `k` generators.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_generatorSubspaces`
* `SkeinStructure.PlaneCurve.eulerCharacteristic_nestedHilbertSpace_eq_sum`
-/

open Set Module Matrix AlgebraicTopology
open SkeinStructure.Constructible

set_option maxSynthPendingDepth 3

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

variable {σ : Type} [Fintype σ] [DecidableEq σ] {f : convergentSeries} {l m N N₀ : ℕ}

/-- The images of the ideals of colength `l` with `k` generators. -/
def generatorSubspaces (π : Truncation f N₀ →ₗ[ℂ] σ → ℂ) (l k : ℕ) :
    Set (Submodule ℂ (σ → ℂ)) :=
  (fun I => (truncate f N₀ I).map π) ''
    {I | (I, I) ∈ nestedPairs f l 0 ∧ generatorCount f I = k}

/-- An ideal of colength `l` has at most as many generators as `R/𝔪^N` has dimensions, `l < N`. -/
theorem generatorCount_le_finrank (hlN : l < N) {I : Ideal (LocalRing f)}
    (hI : (I, I) ∈ nestedPairs f l 0) : generatorCount f I ≤ finrank ℂ (Truncation f N) := by
  have := finite_truncation f N
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have h : maximalIdeal f ^ (N + 1) ≤ maximalIdeal f * I := by
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl ((Ideal.pow_le_pow_right (by omega : l ≤ N)).trans
      (maximalIdeal_pow_le_of_rank_eq hI.2.2.1))
  exact le_of_add_le_left
    ((generatorCount_add_finrank_truncate h).le.trans (truncate f _ I).finrank_le)

/-- The coordinates of the complementary projector. -/
private def complCoord (x : σ × σ × Bool → ℝ) : σ × σ × Bool → ℝ :=
  matrixCoord (1 - toMatrix x)

omit [Fintype σ] in
/-- The complement of the complement gives back the coordinates. -/
private theorem complCoord_complCoord (x : σ × σ × Bool → ℝ) : complCoord (complCoord x) = x := by
  rw [complCoord, complCoord, toMatrix_matrixCoord, sub_sub_cancel, matrixCoord_toMatrix]

/-- The complement is regular. -/
private theorem isRegularOn_complCoord (X : Set (σ × σ × Bool → ℝ)) :
    IsRegularOn complCoord X :=
  isRegularOn_matrixCoord fun i k =>
    (IsRationalOn.const _ X).sub (IsRationalOn.coord X (i, k, false) (i, k, true))

variable (π : Truncation f N₀ →ₗ[ℂ] σ → ℂ)

/-- In a basis adapted to `π` the piece with `k` generators is a regular copy of the set of their
images, at every exponent from `N₀` on. -/
theorem exists_basis_chi_generatorPiece (hπ : Function.Surjective π) (hl : l < N₀)
    (hker : ∀ I, (I, I) ∈ nestedPairs f l 0 → LinearMap.ker π ≤ truncate f N₀ I) (hN : N₀ ≤ N) :
    ∃ (D : ℕ) (B : Basis (Fin D) ℂ (Truncation f N)), ∀ k,
      IsConstructible (subspaceCoord '' generatorSubspaces π l k) ∧
        chi (generatorPiece B l k) = subspaceChi (generatorSubspaces π l k) := by
  have := finite_truncation f N
  have := finite_truncation f N₀
  obtain ⟨τ, hτ, hτx⟩ := exists_truncation_projection f hN
  obtain ⟨D, d, e, B, hB⟩ := exists_adapted_basis (π ∘ₗ τ) (hπ.comp hτ) (Pi.basisFun ℂ σ)
  refine ⟨D, B, fun k => ?_⟩
  let Φ := extendCoord e ∘ complCoord
  let Ψ := complCoord ∘ restrictCoord e
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => by
    simp [Φ, Ψ, restrictCoord_extendCoord, complCoord_complCoord]
  have hΦ : ∀ X, IsRegularOn Φ X := fun X =>
    (isRegularOn_extendCoord e univ).comp (isRegularOn_complCoord X) (mapsTo_univ _ _)
  have hΨ : ∀ X, IsRegularOn Ψ X := fun X =>
    (isRegularOn_complCoord univ).comp (isRegularOn_restrictCoord e X) (mapsTo_univ _ _)
  have key : ∀ {I : Ideal (LocalRing f)}, (I, I) ∈ nestedPairs f l 0 →
      ∀ (W : Grassmannian ℂ (Truncation f N) l), truncate f N I = W.toSubmodule →
        grassmannianCoord B W = Φ (subspaceCoord ((truncate f N₀ I).map π)) := by
    intro I hI W hW
    have hpow := maximalIdeal_pow_le_of_rank_eq hI.2.2.1
    set V := (truncate f N₀ I).map π
    have hp := toMatrix_subspaceCoord_mul_self V
    refine grassmannianCoord_eq_extendCoord _ (π ∘ₗ τ) B hB ?_ ?_ fun v => ?_
    · rw [complCoord, toMatrix_matrixCoord]
      simp [sub_mul, mul_sub, hp]
    · rw [complCoord, toMatrix_matrixCoord]
      simp [conjTranspose_toMatrix_subspaceCoord]
    · obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
      rw [complCoord, toMatrix_matrixCoord, Matrix.sub_mulVec, one_mulVec, sub_eq_zero, eq_comm,
        toMatrix_subspaceCoord_mulVec_eq_self_iff, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
        LinearMap.comp_apply, hτx, ← hW,
        toTruncation_mem_truncate_iff
          ((Ideal.pow_le_pow_right (hl.le.trans hN)).trans hpow),
        ← toTruncation_mem_truncate_iff ((Ideal.pow_le_pow_right hl.le).trans hpow)]
      refine ⟨fun hx => Submodule.mem_map_of_mem hx, ?_⟩
      rintro ⟨u, hu, hux⟩
      have := add_mem hu (hker I hI (show toTruncation f N₀ x - u ∈ LinearMap.ker π by
        rw [LinearMap.mem_ker, map_sub, hux, sub_self]))
      rwa [add_sub_cancel] at this
  have hpiece : generatorPiece B l k = Φ '' (subspaceCoord '' generatorSubspaces π l k) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨W, ⟨I, hI, hIW, hk⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨I, ⟨hI, hk⟩, rfl⟩, rfl⟩, (key hI W hIW).symm⟩
    · rintro _ ⟨_, ⟨_, ⟨I, ⟨hI, hk⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨W, hW⟩ := Grassmannian.exists_toSubmodule_eq (truncate f N I)
        ((rank_quotient_truncate ((Ideal.pow_le_pow_right (hl.le.trans hN)).trans
          (maximalIdeal_pow_le_of_rank_eq hI.2.2.1))).trans hI.2.2.1)
      exact ⟨W, ⟨I, hI, hW.symm, hk⟩, key hI W hW.symm⟩
  have hY := isConstructible_generatorPiece (B := B) (hl.trans_le hN) k
  have hX : IsConstructible (subspaceCoord '' generatorSubspaces π l k) := by
    convert (hΦ _).isConstructible_preimage isAlgebraic_range_subspaceCoord.isConstructible hY
      using 1
    rw [hpiece, preimage_image_eq _ (Function.LeftInverse.injective hΨΦ),
      inter_eq_right.2 (image_subset_range _ _)]
  refine ⟨hX, (chi_eq_of_bijOn hX hY Φ Ψ (hΦ _) (hΨ _) ⟨fun x _ => hΨΦ x, ?_⟩
    (hpiece ▸ mapsTo_image Φ _) ?_).symm⟩
  · rw [hpiece]
    rintro _ ⟨x, -, rfl⟩
    rw [hΨΦ]
  · rw [hpiece]
    rintro _ ⟨x, hx, rfl⟩
    rwa [hΨΦ]

/-- The images of the ideals with `k` generators form a constructible set. -/
theorem isConstructible_generatorSubspaces (hπ : Function.Surjective π) (hl : l < N₀)
    (hker : ∀ I, (I, I) ∈ nestedPairs f l 0 → LinearMap.ker π ≤ truncate f N₀ I) (k : ℕ) :
    IsConstructible (subspaceCoord '' generatorSubspaces π l k) :=
  let ⟨_, _, h⟩ := exists_basis_chi_generatorPiece π hπ hl hker le_rfl
  (h k).1

/-- **Nested schemes over the images.** The Euler characteristic of `C^{[l ≤ l + m]}` is the sum
over `k` of that of the images of the ideals with `k` generators times `k.choose m`. -/
theorem eulerCharacteristic_nestedHilbertSpace_eq_sum (hπ : Function.Surjective π) (hl : l < N₀)
    (hker : ∀ I, (I, I) ∈ nestedPairs f l 0 → LinearMap.ker π ≤ truncate f N₀ I) (m : ℕ) :
    eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ k ∈ Finset.range (finrank ℂ (Truncation f N₀) + 1),
        subspaceChi (generatorSubspaces π l k) * (k.choose m : ℤ) := by
  set N := max N₀ (l + m)
  have hN : N₀ ≤ N := le_max_left _ _
  obtain ⟨D, B, hB⟩ := exists_basis_chi_generatorPiece π hπ hl hker hN
  have hzero : ∀ k, (finrank ℂ (Truncation f N₀) < k ∨ D < k) →
      subspaceChi (generatorSubspaces π l k) = 0 := fun k hk => by
    have : generatorSubspaces π l k = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨I, ⟨hI, rfl⟩, rfl⟩
      have h₁ := generatorCount_le_finrank hl hI
      have h₂ := generatorCount_le_finrank (hl.trans_le hN) hI
      rw [finrank_eq_card_basis B, Fintype.card_fin] at h₂
      omega
    rw [subspaceChi, this, image_empty, chi_empty]
  rw [← eulerCharacteristic_nestedHilbertSpaceAt (le_max_right N₀ (l + m)),
    eulerCharacteristic_nestedHilbertSpaceAt_eq_sum (le_max_right _ _) (hl.trans_le hN) B]
  simp only [(hB _).2]
  rw [Finset.sum_subset (Finset.range_mono
      (show D + 1 ≤ D + finrank ℂ (Truncation f N₀) + 1 by omega))
      fun k _ hk => by rw [hzero k (Or.inr (by simpa using hk)), zero_mul],
    Finset.sum_subset (s₁ := Finset.range (finrank ℂ (Truncation f N₀) + 1))
      (Finset.range_mono (show _ ≤ D + finrank ℂ (Truncation f N₀) + 1 by omega))
      fun k _ hk => by rw [hzero k (Or.inl (by simpa using hk)), zero_mul]]

end SkeinStructure.PlaneCurve

end
