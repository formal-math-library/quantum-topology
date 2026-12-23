/-
The quantum Frobenius homomorphism of sl(2).
-/
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius.Pairs
import Canon.Lemmas.QuantumGroup.SmallFrobenius.TypeAOne
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Mathlib.LinearAlgebra.Trace

/-!
# The quantum Frobenius homomorphism of `𝔰𝔩₂`

The Frobenius pullback of the natural module gives a faithful action of `𝔰𝔩₂` by traceless
operators, so the graph of the prescribed values is that of a homomorphism.

* `QuantumGroup.CartanDatum.exists_isQuantumFrobenius_typeA_one`: at a primitive root of unity
  of odd order above `1` some homomorphism has the laws.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

open RestrictedUq

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A homomorphism out of the Lie algebra of type `A₁` is faithful, and so is its sum with the
scalars, when the images of the generators are an `𝔰𝔩₂` triple with nonzero `h`, in the
endomorphisms of a finite-dimensional space. -/
theorem exists_leftInverse_of_triple {m : ℕ}
    (σ : Matrix.ToLieAlgebra ℂ (typeA 1).cartan →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → ℂ))
    (hσ : σ (CartanMatrix.serreH (typeA 1).cartan 0) ≠ 0) :
    ∃ π : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] Matrix.ToLieAlgebra ℂ (typeA 1).cartan,
      π 1 = 0 ∧ ∀ y, π (σ y) = y := by
  set H := CartanMatrix.serreH (typeA 1).cartan 0 with hHdef
  set E := CartanMatrix.serreE (typeA 1).cartan 0 with hEdef
  set F := CartanMatrix.serreF (typeA 1).cartan 0 with hFdef
  have h2 : (typeA 1).cartan 0 0 = 2 := (typeA 1).cartan_diag 0
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := by
    rw [hHdef, hEdef, CartanMatrix.serre_lie_H_E, h2, ← Int.cast_smul_eq_zsmul ℂ]
    norm_num
  have hHF : ⁅H, F⁆ = (-2 : ℂ) • F := by
    rw [hHdef, hFdef, CartanMatrix.serre_lie_H_F, h2, ← Int.cast_smul_eq_zsmul ℂ, neg_smul]
    norm_num
  have hEF : ⁅E, F⁆ = H := by
    rw [hEdef, hFdef, CartanMatrix.serre_lie_E_F, if_pos rfl]
  have hE0 : σ E ≠ 0 := fun h0 => hσ (by rw [← hEF, LieHom.map_lie, h0, zero_lie])
  have hF0 : σ F ≠ 0 := fun h0 => hσ (by rw [← hEF, LieHom.map_lie, h0, lie_zero])
  have hspan : ∀ y : Matrix.ToLieAlgebra ℂ (typeA 1).cartan,
      ∃ a b c : ℂ, a • H + b • E + c • F = y := fun y => by
    have hy : y ∈ Submodule.span ℂ
        ({H, E, F} : Set (Matrix.ToLieAlgebra ℂ (typeA 1).cartan)) := by
      rw [show Submodule.span ℂ ({H, E, F} : Set (Matrix.ToLieAlgebra ℂ (typeA 1).cartan)) = ⊤
        from Gauge.serreA1_span_eq_top]
      exact Submodule.mem_top
    exact Submodule.mem_span_triple.1 hy
  let tr := LinearMap.trace ℂ (Fin m → ℂ)
  have hlie : ∀ x y, tr (σ ⁅x, y⁆) = 0 := fun x y => by
    rw [LieHom.map_lie, Ring.lie_def, map_sub, LinearMap.trace_mul_comm, sub_self]
  have htr : ∀ y, tr (σ y) = 0 := fun y => by
    obtain ⟨a, b, c, rfl⟩ := hspan y
    have hb := hlie H E
    have hc := hlie H F
    have ha := hlie E F
    rw [hHE, map_smul, map_smul, smul_eq_mul, mul_eq_zero] at hb
    rw [hHF, map_smul, map_smul, smul_eq_mul, mul_eq_zero] at hc
    rw [hEF] at ha
    simp only [map_add, map_smul, ha, hb.resolve_left two_ne_zero,
      hc.resolve_left (neg_ne_zero.2 two_ne_zero), smul_zero, add_zero]
  have hinj : ∀ y, σ y = 0 → y = 0 := fun y hy => by
    obtain ⟨a, b, c, rfl⟩ := hspan y
    have k1 : σ ⁅H, a • H + b • E + c • F⁆ = 0 := by rw [LieHom.map_lie, hy, lie_zero]
    have k2 : σ ⁅H, ⁅H, a • H + b • E + c • F⁆⁆ = 0 := by rw [LieHom.map_lie, k1, lie_zero]
    simp only [lie_add, lie_smul, lie_self, hHE, hHF, smul_zero, zero_add, map_add,
      map_smul] at k1 k2 hy
    have hb : b • σ E = 0 := by
      linear_combination (norm := module) (1 / 4 : ℂ) • k1 + (1 / 8 : ℂ) • k2
    have hc : c • σ F = 0 := by
      linear_combination (norm := module) (-1 / 4 : ℂ) • k1 + (1 / 8 : ℂ) • k2
    have ha : a • σ H = 0 := by rwa [hb, hc, add_zero, add_zero] at hy
    simp [(smul_eq_zero.1 ha).resolve_right hσ, (smul_eq_zero.1 hb).resolve_right hE0,
      (smul_eq_zero.1 hc).resolve_right hF0]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => hσ (by
    subst h0
    exact LinearMap.ext fun v => Subsingleton.elim _ _)
  let f : Matrix.ToLieAlgebra ℂ (typeA 1).cartan × ℂ →ₗ[ℂ] Module.End ℂ (Fin m → ℂ) :=
    σ.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ 1)
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 <| by
    rintro ⟨y, c⟩ h
    simp only [f, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
      LieHom.coe_toLinearMap] at h
    have hc : c = 0 := by
      have h' := congrArg tr h
      rw [map_add, htr, zero_add, map_smul, LinearMap.trace_one, Module.finrank_fin_fun,
        map_zero, smul_eq_mul] at h'
      exact (mul_eq_zero.1 h').resolve_right hm
    rw [hc, zero_smul, add_zero] at h
    rw [hc, hinj y h]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨LinearMap.fst ℂ _ _ ∘ₗ g, ?_, fun y => ?_⟩
  · have h := LinearMap.congr_fun hg (0, 1)
    simp only [f, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, zero_add,
      LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply] at h
    simp [h]
  · have h := LinearMap.congr_fun hg (y, 0)
    simp only [f, LinearMap.comp_apply, LinearMap.coprod_apply, map_zero, add_zero,
      LieHom.coe_toLinearMap, LinearMap.id_apply] at h
    simp [h]

/-- For quantum `𝔰𝔩₂` at a primitive root of unity of odd order above `1` some homomorphism of
Hopf algebras has the laws of the quantum Frobenius homomorphism. -/
theorem exists_isQuantumFrobenius_typeA_one {q : ℂˣ} {l : ℕ} (hl : Odd l) (hl1 : 1 < l)
    (hq : IsPrimitiveRoot (q : ℂ) l) :
    ∃ Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐc[ℂ] (typeA 1).Enveloping,
      (typeA 1).IsQuantumFrobenius q Fr := by
  obtain ⟨m, φ, w, u, -, hφ, -, hw0, hw, -, -, -⟩ :=
    RestrictedUq.exists_killsSmall_natural hl hl1 hq
  have h2 : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim j i, (typeA 1).cartan_diag]
  obtain ⟨σ, hσ, hσH, hσE, hσF⟩ := CartanMatrix.exists_serre_lift (typeA 1).cartan
    (fun i => φ (kBinomial (typeA 1).rootLatticeDatum ℂ q i 0 l))
    (fun i => φ (RestrictedUq.E (typeA 1).rootLatticeDatum ℂ q i l))
    (fun i => φ (RestrictedUq.F (typeA 1).rootLatticeDatum ℂ q i l))
    (fun i j => by rw [Subsingleton.elim j i, sub_self])
    (fun i j => by rw [Subsingleton.elim j i, if_pos rfl, hφ.e_mul_f, add_sub_cancel_left])
    (fun i j => by
      rw [hφ.h_mul_e, mul_add, add_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
        Int.cast_smul_eq_zsmul])
    (fun i j => by
      rw [hφ.h_mul_f, mul_sub, sub_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def,
        Int.cast_smul_eq_zsmul])
    (fun i j => by rw [Subsingleton.elim j i, h2]; simp)
    (fun i j => by rw [Subsingleton.elim j i, h2]; simp)
  let σ' : Matrix.ToLieAlgebra ℂ (typeA 1).cartan →ₗ⁅ℂ⁆ Module.End ℂ (Fin m → ℂ) :=
    { σ with map_lie' := fun {x y} => (hσ x y).trans (Ring.lie_def _ _).symm }
  have hh : σ' (CartanMatrix.serreH (typeA 1).cartan 0) ≠ 0 := fun h0 => by
    have h := (hw 0).2 l
    rw [show (l : ℤ) = (l : ℤ) * 1 by ring,
      qBinomialInt_mul_order_self (hφ.primitive 0) hl1 hl, Int.cast_one, one_smul] at h
    refine hw0 (h.symm.trans ?_)
    exact (congrArg (· w) ((hσH 0).symm.trans h0)).trans rfl
  obtain ⟨π, hπ1, hπ⟩ := exists_leftInverse_of_triple σ' hh
  have hu := IsPrimitiveRoot.coe_units_iff.1 hq
  obtain ⟨F, hF, hε, hΔ⟩ :=
    exists_algHom_of_mem_frobeniusPairs hφ σ' hσE hσF π hπ1 hπ hu.pow_eq_one
  let F' : (typeA 1).lusztigQuantumGroup ℂ q →ₐ[ℂ] (typeA 1).Enveloping := F
  refine ⟨BialgHom.ofAlgHom F' (AlgHom.ext hε) (AlgHom.ext fun x => (hΔ x).symm),
    fun i n => ?_, fun i n => ?_⟩
  · rw [← hu.eq_orderOf]
    exact hF _ (frobeniusPairE_mem i n)
  · rw [← hu.eq_orderOf]
    exact hF _ (frobeniusPairF_mem i n)

end QuantumGroup.CartanDatum

end
