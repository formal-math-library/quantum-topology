/-
Subspaces that lie in the image of Rosso's map after multiplication by a dominant group-like
element.
-/
import Canon.Lemmas.StatementNotions.JosephLetzter.EntryModule

/-!
# Dominant group-like elements in the image of Rosso's map

Let `𝓡` be a ribbon structure on the quantum group of the weight lattice whose class is that of the
modules of type one and whose L-operators have the standard values on extreme vectors
(`StatementNotions.HasExtremeValues`). Then the image of Rosso's map contains `K_{2x}` for every
dominant weight `x` (`StatementNotions.K_mem_rossoImage`), and it contains every subspace `Y` stable
under the adjoint action with `Y K_{2x}` in the image for one dominant `x`
(`StatementNotions.mem_rossoImage_of_mul_K_mem`).
-/

universe u

open TensorProduct Hopf Hopf.RibbonCompletion QuantumGroup Coalgebra
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace StatementNotions

/-- The adjoint action on a product, for an element whose coproduct has two terms. -/
theorem adjoint_mul_of_comul {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {x a b c d : U}
    (h : Coalgebra.comul (R := k) x = a ⊗ₜ[k] b + c ⊗ₜ[k] d) (y z : U) :
    Hopf.adjoint k x (y * z) =
      Hopf.adjoint k a y * Hopf.adjoint k b z + Hopf.adjoint k c y * Hopf.adjoint k d z := by
  have h1 := congrArg (LinearMap.mul' k U ∘ₗ
    TensorProduct.map ((Hopf.adjoint k).flip y) ((Hopf.adjoint k).flip z)) h
  rw [← (ℛ k x).eq] at h1
  simpa [Hopf.adjoint_mul_right] using h1

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] {t : kˣ}

/-- A ribbon structure on the modules of type one with the standard values of `R` on highest weight
vectors and of `R₂₁` on lowest weight vectors. -/
structure HasExtremeValues (χ : (I → ℤ) → (I → ℤ) → kˣ)
    (𝓡 : RibbonCompletion k (Uq k t (weightLattice C))) [𝓡.LOperators] : Prop where
  /-- The class is that of the modules of type one. -/
  category_iff : ∀ W, 𝓡.category W ↔ Uq.IsTypeOne χ W.ρ
  /-- `R (v ⊗ 1) = v ⊗ K_x` for a highest weight vector of weight `x`. -/
  lPlus_apply : ∀ W (hW : 𝓡.category W) (x : I → ℤ) (v : W.V), v ∈ Uq.torusWeightSpace χ W.ρ x →
    (∀ i, W.ρ (Uq.E k t _ i) v = 0) →
      (LinearMap.applyₗ (R := k) v).rTensor _ (𝓡.lPlus W hW).val = v ⊗ₜ[k] Uq.K k t _ x
  /-- `R₂₁ (v ⊗ 1) = v ⊗ K_x` for a lowest weight vector of weight `x`. -/
  lMinus_apply : ∀ W (hW : 𝓡.category W) (x : I → ℤ) (v : W.V), v ∈ Uq.torusWeightSpace χ W.ρ x →
    (∀ i, W.ρ (Uq.F k t _ i) v = 0) →
      (LinearMap.applyₗ (R := k) v).rTensor _ (𝓡.lMinus W hW).val = v ⊗ₜ[k] Uq.K k t _ x

variable {χ : (I → ℤ) → (I → ℤ) → kˣ} {𝓡 : RibbonCompletion k (Uq k t (weightLattice C))}
  [𝓡.LOperators] (h𝓡 : HasExtremeValues χ 𝓡)
include h𝓡

/-- The entry of the monodromy at an extreme pair is `K_{2x}`. -/
theorem entry_of_isExtremePair {W : Hopf.FDRep k (Uq k t (weightLattice C))} (hW : 𝓡.category W)
    {x : I → ℤ} {v : W.V} {φ : Module.Dual k W.V} (h : IsExtremePair χ W.ρ x v φ) :
    entry _ (φ ∘ₗ LinearMap.applyₗ v) (𝓡.monodromy W hW) = Uq.K k t _ (x + x) := by
  rw [entry_monodromy_of_extreme hW (h𝓡.lPlus_apply W hW x v h.mem_highest h.E_apply)
    (h𝓡.lMinus_apply W.dual (𝓡.dual_mem W hW) (-x) φ h.mem_lowest h.F_apply)
    (h' := Uq.K k t _ x) (by rw [Uq.K_mul_K, neg_add_cancel, Uq.K_zero]), h.apply_eq_one, one_smul,
    Uq.K_mul_K]

variable [Fintype I] [DecidableEq I] (hχ : Uq.IsTorusForm t (weightLattice C) χ)
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
include hχ hC hq

/-- The image of Rosso's map contains `K_{2x}` for dominant `x`. -/
theorem K_mem_rossoImage (x : I → ℕ) :
    Uq.K k t (weightLattice C) (fun i => 2 * (x i : ℤ)) ∈ rossoImage 𝓡 := by
  obtain ⟨W, v, φ, hW, h⟩ := exists_isExtremePair hχ hC hq x
  rw [show (fun i => 2 * (x i : ℤ)) = (fun i => (x i : ℤ)) + fun i => (x i : ℤ) from
    funext fun i => two_mul _, ← entry_of_isExtremePair h𝓡 ((h𝓡.category_iff W).mpr hW) h]
  exact entry_mem_rossoImage W _ _

/-- **The trick of the right ideal.** A subspace stable under the adjoint action lies in the image
of Rosso's map if its product with one `K_{2x}`, `x` dominant, does. -/
theorem mem_rossoImage_of_mul_K_mem {Y : Submodule k (Uq k t (weightLattice C))}
    (hY : ∀ a, ∀ y ∈ Y, Hopf.adjoint k a y ∈ Y) (x : I → ℕ)
    (h : ∀ y ∈ Y, y * Uq.K k t _ (fun i => 2 * (x i : ℤ)) ∈ rossoImage 𝓡) :
    ∀ y ∈ Y, y ∈ rossoImage 𝓡 := by
  let S := Subalgebra.toSubmodule (rossoImage 𝓡)
  let P : Submodule k (Uq k t (weightLattice C)) :=
    S ⊓ ⨅ y : Y, S.comap (LinearMap.mulLeft k (y : Uq k t (weightLattice C)))
  have hP (a) : a ∈ P ↔ a ∈ rossoImage 𝓡 ∧ ∀ y ∈ Y, y * a ∈ rossoImage 𝓡 := by
    simp [P, S, Submodule.mem_iInf]
  have hKK (μ : I → ℤ) (y) : Hopf.adjoint k (Uq.K k t _ (-μ)) (Hopf.adjoint k (Uq.K k t _ μ) y) =
      (y : Uq k t (weightLattice C)) := by
    rw [← Hopf.adjoint_mul_left, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, Hopf.adjoint_one_left]
  have hK (μ : I → ℤ) (a) (ha : a ∈ P) : Hopf.adjoint k (Uq.K k t _ μ) a ∈ P := by
    rw [hP] at ha ⊢
    refine ⟨adjoint_mem_rossoImage _ ha.1, fun y hy => ?_⟩
    have h1 := adjoint_mem_rossoImage (Uq.K k t _ μ) (ha.2 _ (hY (Uq.K k t _ (-μ)) y hy))
    have h2 := hKK (-μ) y
    rw [neg_neg] at h2
    have h3 : comul (R := k) (Uq.K k t (weightLattice C) μ) = Uq.K k t _ μ ⊗ₜ[k] Uq.K k t _ μ +
        0 ⊗ₜ[k] 0 := by
      rw [TensorProduct.zero_tmul, add_zero]
      exact Uq.comul_K μ
    rwa [adjoint_mul_of_comul h3, h2, map_zero, LinearMap.zero_apply, zero_mul, add_zero] at h1
  have hE (i : I) (a) (ha : a ∈ P) : Hopf.adjoint k (Uq.E k t _ i) a ∈ P := by
    have ha' := hK ((weightLattice C).root i) a ha
    rw [hP] at ha ha' ⊢
    refine ⟨adjoint_mem_rossoImage _ ha.1, fun y hy => ?_⟩
    have h1 := adjoint_mem_rossoImage (Uq.E k t _ i) (ha.2 y hy)
    rw [adjoint_mul_of_comul (Uq.comul_E i), Hopf.adjoint_one_left] at h1
    exact (Submodule.add_mem_iff_right S (ha'.2 _ (hY _ y hy))).mp h1
  have hF (i : I) (a) (ha : a ∈ P) : Hopf.adjoint k (Uq.F k t _ i) a ∈ P := by
    rw [hP] at ha ⊢
    refine ⟨adjoint_mem_rossoImage _ ha.1, fun y hy => ?_⟩
    have h1 := adjoint_mem_rossoImage (Uq.F k t _ i)
      (ha.2 _ (hY (Uq.K k t _ ((weightLattice C).root i)) y hy))
    rw [adjoint_mul_of_comul (Uq.comul_F i), Hopf.adjoint_one_left, hKK] at h1
    exact (Submodule.add_mem_iff_right S (ha.2 _ (hY _ _ (hY _ y hy)))).mp h1
  obtain ⟨W, v, φ, hW, hvφ⟩ := exists_isExtremePair hχ hC hq x
  have hW' := (h𝓡.category_iff W).mpr hW
  have := nontrivial_of_ne v 0 fun h0 => by simpa [h0] using hvφ.apply_eq_one
  have h1 := one_mem_of_entry_mem W hW' (P := P) (fun a ha b hb => by
    rw [hP] at ha ⊢
    exact ⟨mul_mem ha.1 hb, fun y hy => mul_assoc y a b ▸ mul_mem (ha.2 y hy) hb⟩)
    (entry_mem_of_isExtremePair hW' hvφ hE hF (by
      rw [entry_of_isExtremePair h𝓡 hW' hvφ, hP, show ((fun i => (x i : ℤ)) + fun i => (x i : ℤ)) =
        fun i => 2 * (x i : ℤ) from funext fun i => by simp [two_mul]]
      exact ⟨K_mem_rossoImage h𝓡 hχ hC hq x, h⟩))
  exact fun y hy => mul_one y ▸ ((hP 1).mp h1).2 y hy

end StatementNotions
