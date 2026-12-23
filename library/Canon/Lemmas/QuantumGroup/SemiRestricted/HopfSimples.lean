/-
The simple objects of a generic degree and the modified dimension on them.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfTypical

/-!
# Exactly `r` simple objects in a generic degree

Let `A` be a Hopf algebra with generators of `U_q sl(2)` at `q = exp (π i / r)` and a map to the
unrolled quantum group respecting the generators.  In a degree `g ∉ ℤ` the representations with
`E ^ r = F ^ r = 0`, diagonalisable `K` and only scalar endomorphisms form exactly `r` isomorphism
classes, and the modified dimension is constant on each.

## Main results

* `QuantumGroup.SemiRestricted.HopfGenerators.exists_typical`: `V_γ` as a representation of `A`.
* `QuantumGroup.SemiRestricted.HopfGenerators.exists_simple_representatives`: the `r` classes.
* `QuantumGroup.SemiRestricted.HopfGenerators.modifiedDim_eq_of_iso`: `d` is an invariant.
-/

open CategoryTheory

namespace QuantumGroup

namespace SemiRestricted

namespace HopfGenerators

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {A : Type*} [Ring A] [HopfAlgebra ℂ A] {e f k k' : A}
  (h : HopfGenerators r e f k k')

/-- A map to the unrolled quantum group that respects the generators makes `V_γ` a representation
of `A`. -/
theorem exists_typical (p : A →ₐ[ℂ] UnrolledSl2 ℂ (rootQ r)) (he : p e = E) (hf : p f = F)
    (hk : p k = K) (hk' : p k' = Kinv) (γ : ℂ) :
    ∃ (M : Hopf.FDRep ℂ A) (Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V), ∀ x : Fin r → ℂ,
      M.ρ e (Φ x) = Φ ((typicalModule r γ).obj.ρ E x) ∧
      M.ρ f (Φ x) = Φ ((typicalModule r γ).obj.ρ F x) ∧
      M.ρ k (Φ x) = Φ ((typicalModule r γ).obj.ρ K x) ∧
      M.ρ k' (Φ x) = Φ ((typicalModule r γ).obj.ρ Kinv x) := by
  refine ⟨{ V := Fin r → ℂ, ρ := (typicalModule r γ).obj.ρ.comp p },
    LinearEquiv.refl ℂ (Fin r → ℂ), fun x => ?_⟩
  simp [he, hf, hk, hk']

include h

/-- In a degree `g ∉ ℤ` there are exactly `r` classes of representations with `E ^ r = F ^ r = 0`,
diagonalisable `K` and only scalar endomorphisms. -/
theorem exists_simple_representatives (hr : 0 < r)
    (hEF : e * f - f * e = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (k - k'))
    (p : A →ₐ[ℂ] UnrolledSl2 ℂ (rootQ r)) (he : p e = E) (hf : p f = F) (hk : p k = K)
    (hk' : p k' = Kinv) {g : ℂ} (hg : ∀ a : ℤ, g ≠ a) :
    ∃ (γ : Fin r → ℂ) (S : Fin r → Hopf.FDRep ℂ A) (Φ : ∀ i, (Fin r → ℂ) ≃ₗ[ℂ] (S i).V),
      (∀ i, ((∀ a : ℤ, γ i ≠ a) ∧
          ((γ i + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) ∧
        ∀ x : Fin r → ℂ, (S i).ρ e (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ E x) ∧
          (S i).ρ f (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ F x) ∧
          (S i).ρ k (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ K x) ∧
          (S i).ρ k' (Φ i x) = Φ i ((typicalModule r (γ i)).obj.ρ Kinv x)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ M : Hopf.FDRep ℂ A, Nontrivial M.V → M.ρ e ^ r = 0 → M.ρ f ^ r = 0 →
        (⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) →
        M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1 →
        (∀ T : M ⟶ M, ∃ a : ℂ, T = a • 𝟙 M) → ∃ i, Nonempty (S i ≅ M) := by
  let γ : Fin r → ℂ := fun i => g - r + 1 + 2 * (i : ℕ)
  have hγ : ∀ i (a : ℤ), γ i ≠ a := fun i a ha =>
    hg (a + r - 1 - 2 * (i : ℕ)) (by simp only [γ] at ha; push_cast; linear_combination ha)
  choose S Φ hS using fun i => exists_typical p he hf hk hk' (γ i)
  refine ⟨γ, S, Φ, fun i => ⟨⟨hγ i, ?_⟩, hS i⟩, fun i j hij => ?_,
    fun M _ hEr hFr hdiag hdeg hend => ?_⟩
  · rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(i : ℕ), ?_⟩
    simp only [γ, zsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨m, hm⟩ := (h.nonempty_iso_typical_iff (hS i) (hS j) hr (hγ j)).mp hij
    simp only [γ] at hm
    obtain ⟨i₀, -, huniq⟩ := existsUnique_shift hr (g - r + 1) (j : ℕ)
    rw [huniq i ⟨m, by push_cast; linear_combination hm⟩, huniq j ⟨0, by push_cast; ring⟩]
  · obtain ⟨δ, Ψ, hδ, hδg, hM⟩ := h.exists_typical_of_end_scalar hr hEF M hEr hFr hdiag hg hdeg
      hend
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hδg
    obtain ⟨n, hn⟩ := hδg
    rw [zsmul_eq_mul] at hn
    obtain ⟨i, ⟨m, hm⟩, -⟩ := existsUnique_shift hr (g - r + 1) (-n)
    refine ⟨i, (h.nonempty_iso_typical_iff (hS i) hM hr hδ).mpr ⟨m, ?_⟩⟩
    simp only [γ]
    push_cast at hm
    linear_combination hm + hn

omit h in
/-- The modified dimension is constant on isomorphism classes. -/
theorem modifiedDim_eq_of_iso (hr : 0 < r) {α β : ℂ} {M N : Hopf.FDRep ℂ A}
    {Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V} {Ψ : (Fin r → ℂ) ≃ₗ[ℂ] N.V} (hα : ∀ a : ℤ, α ≠ a)
    (hβ : ∀ a : ℤ, β ≠ a)
    (hM : ∀ x : Fin r → ℂ, M.ρ e (Φ x) = Φ ((typicalModule r α).obj.ρ E x) ∧
      M.ρ f (Φ x) = Φ ((typicalModule r α).obj.ρ F x) ∧
      M.ρ k (Φ x) = Φ ((typicalModule r α).obj.ρ K x) ∧
      M.ρ k' (Φ x) = Φ ((typicalModule r α).obj.ρ Kinv x))
    (hN : ∀ x : Fin r → ℂ, N.ρ e (Ψ x) = Ψ ((typicalModule r β).obj.ρ E x) ∧
      N.ρ f (Ψ x) = Ψ ((typicalModule r β).obj.ρ F x) ∧
      N.ρ k (Ψ x) = Ψ ((typicalModule r β).obj.ρ K x) ∧
      N.ρ k' (Ψ x) = Ψ ((typicalModule r β).obj.ρ Kinv x))
    (i : M ≅ N) : CGP.modifiedDim r α = CGP.modifiedDim r β := by
  obtain ⟨m, rfl⟩ := exists_eq_add_of_hom_ne_zero hM hN hr hβ i.hom fun h0 => by
    have h1 : (i.hom ≫ i.inv).1 (Φ (Pi.single ⟨0, hr⟩ 1)) = Φ (Pi.single ⟨0, hr⟩ 1) := by
      rw [i.hom_inv_id]
      rfl
    rw [h0, Limits.zero_comp, Hopf.FDRep.zero_val, LinearMap.zero_apply] at h1
    exact one_ne_zero (α := ℂ)
      (by simpa using congrFun (Φ.map_eq_zero_iff.mp h1.symm) ⟨0, hr⟩)
  exact (modifiedDim_add_two_mul hr.ne' hα m).symm

end HopfGenerators

end SemiRestricted

end QuantumGroup
