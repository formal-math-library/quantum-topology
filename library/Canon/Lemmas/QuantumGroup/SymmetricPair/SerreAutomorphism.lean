/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraSerre
import Canon.QuantumGroup.SymmetricPairClassical

/-!
# The action of `Aut(A)` on Serre's Lie algebra

A permutation `σ` of the indices preserving the Cartan matrix acts on Serre's Lie algebra by
`e_i ↦ e_(σ i)`, `f_i ↦ f_(σ i)`, `h_i ↦ h_(σ i)`; this automorphism is unique.  The symmetrisers
play no part.

## Main statements

* `QuantumGroup.CartanDatum.existsUnique_lieEquiv_perm`.
* `QuantumGroup.CartanDatum.exists_lieHom_chevalley`: the Chevalley involution.
* `QuantumGroup.CartanDatum.exists_lieHom_scale`: the action of a character.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

open CartanMatrix ReductiveDatum ReductiveDatum.lieAlgebra

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The image of the relations of Serre under a relabelling of the generators by a permutation
preserving the Cartan matrix lies in the relations. -/
theorem exists_lieHom_perm (σ : Equiv.Perm I) (hσ : ∀ i j, C.cartan (σ i) (σ j) = C.cartan i j) :
    ∃ φ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ i, φ (C.serreGenerator (.E i)) = C.serreGenerator (.E (σ i))) ∧
        (∀ i, φ (C.serreGenerator (.F i)) = C.serreGenerator (.F (σ i))) ∧
          ∀ i, φ (C.serreGenerator (.H i)) = C.serreGenerator (.H (σ i)) := by
  let g : Generators I → Generators I
    | .H i => .H (σ i)
    | .E i => .E (σ i)
    | .F i => .F (σ i)
  let G : FreeLieAlgebra ℂ (Generators I) →ₗ⁅ℂ⁆ FreeLieAlgebra ℂ (Generators I) :=
    FreeLieAlgebra.lift ℂ (fun x => FreeLieAlgebra.of ℂ (g x))
  have hG : ∀ x, G (FreeLieAlgebra.of ℂ x) = FreeLieAlgebra.of ℂ (g x) :=
    fun x => FreeLieAlgebra.lift_of_apply _ _
  have hpow : ∀ (x y : FreeLieAlgebra ℂ (Generators I)) (n : ℕ),
      G ((LieAlgebra.ad ℂ _ x ^ n) y) = (LieAlgebra.ad ℂ _ (G x) ^ n) (G y) := fun x y n => by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      exact congrArg _ (LieHom.map_lie G x y)
  refine ⟨lieQuotLift ((serreMk ℂ C.cartan).comp G) (Relations.toIdeal ℂ C.cartan)
    (LieSubmodule.lieSpan_le.2 ?_), fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
      ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) <;>
    refine serreMk_eq_zero ℂ C.cartan ?_
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(σ i, σ j), by
        simp [Relations.HH, LieHom.map_lie, hG, g]⟩))))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(σ i, σ j), ?_⟩))))
      by_cases hij : i = j <;>
        simp [Relations.EF, hij, LieHom.map_lie, hG, g]
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(σ i, σ j), by
        simp [Relations.HE, LieHom.map_lie, hG, g, hσ]⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨(σ i, σ j), by
        simp [Relations.HF, LieHom.map_lie, hG, g, hσ]⟩))
    · exact Or.inl (Or.inr ⟨(σ i, σ j), by
        simp [Relations.adE, hpow, LieHom.map_lie, hG, g, hσ]⟩)
    · exact Or.inr ⟨(σ i, σ j), by
        simp [Relations.adF, hpow, LieHom.map_lie, hG, g, hσ]⟩
  all_goals exact congrArg (serreMk ℂ C.cartan) (hG _)

/-- **A permutation preserving the Cartan matrix gives exactly one automorphism of Serre's Lie
algebra permuting the generators.** -/
theorem existsUnique_lieEquiv_perm (σ : Equiv.Perm I)
    (hσ : ∀ i j, C.cartan (σ i) (σ j) = C.cartan i j) :
    ∃! θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ i, θ (C.serreGenerator (.E i)) = C.serreGenerator (.E (σ i))) ∧
        (∀ i, θ (C.serreGenerator (.F i)) = C.serreGenerator (.F (σ i))) ∧
          ∀ i, θ (C.serreGenerator (.H i)) = C.serreGenerator (.H (σ i)) := by
  obtain ⟨φ, hE, hF, hH⟩ := C.exists_lieHom_perm σ hσ
  obtain ⟨ψ, hE', hF', hH'⟩ := C.exists_lieHom_perm σ.symm fun i j => by
    rw [← hσ (σ.symm i) (σ.symm j), σ.apply_symm_apply, σ.apply_symm_apply]
  have h1 : φ.comp ψ = LieHom.id := serre_hom_ext ℂ C.cartan
    (fun i => by
      change φ (ψ (C.serreGenerator (.H i))) = C.serreGenerator (.H i)
      rw [hH', hH, σ.apply_symm_apply])
    (fun i => by
      change φ (ψ (C.serreGenerator (.E i))) = C.serreGenerator (.E i)
      rw [hE', hE, σ.apply_symm_apply])
    fun i => by
      change φ (ψ (C.serreGenerator (.F i))) = C.serreGenerator (.F i)
      rw [hF', hF, σ.apply_symm_apply]
  have h2 : ψ.comp φ = LieHom.id := serre_hom_ext ℂ C.cartan
    (fun i => by
      change ψ (φ (C.serreGenerator (.H i))) = C.serreGenerator (.H i)
      rw [hH, hH', σ.symm_apply_apply])
    (fun i => by
      change ψ (φ (C.serreGenerator (.E i))) = C.serreGenerator (.E i)
      rw [hE, hE', σ.symm_apply_apply])
    fun i => by
      change ψ (φ (C.serreGenerator (.F i))) = C.serreGenerator (.F i)
      rw [hF, hF', σ.symm_apply_apply]
  refine ⟨{ φ with
    invFun := ψ
    left_inv := fun x => LieHom.congr_fun h2 x
    right_inv := fun x => LieHom.congr_fun h1 x }, ⟨hE, hF, hH⟩, ?_⟩
  rintro θ ⟨gE, gF, gH⟩
  refine LieEquiv.ext fun x => ?_
  refine LieHom.congr_fun (serre_hom_ext ℂ C.cartan (φ := θ.toLieHom) (ψ := φ)
    (fun i => ?_) (fun i => ?_) fun i => ?_) x
  exacts [(gH i).trans (hH i).symm, (gE i).trans (hE i).symm, (gF i).trans (hF i).symm]

/-- A family with the relations of Serre gives a homomorphism out of Serre's Lie algebra. -/
theorem exists_lieHom_family {L : Type*} [LieRing L] [LieAlgebra ℂ L] (h e f : I → L)
    (hh : ∀ i j, ⁅h i, h j⁆ = 0) (hef : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0)
    (hhe : ∀ i j, ⁅h i, e j⁆ = (C.cartan i j : ℂ) • e j)
    (hhf : ∀ i j, ⁅h i, f j⁆ = -((C.cartan i j : ℂ) • f j))
    (hee : ∀ i j, (LieAlgebra.ad ℂ L (e i) ^ ((-C.cartan i j).toNat + 1)) (e j) = 0)
    (hff : ∀ i j, (LieAlgebra.ad ℂ L (f i) ^ ((-C.cartan i j).toNat + 1)) (f j) = 0) :
    ∃ φ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ L,
      (∀ i, φ (C.serreGenerator (.H i)) = h i) ∧ (∀ i, φ (C.serreGenerator (.E i)) = e i) ∧
        ∀ i, φ (C.serreGenerator (.F i)) = f i := by
  let g : Generators I → L
    | .H i => h i
    | .E i => e i
    | .F i => f i
  let G : FreeLieAlgebra ℂ (Generators I) →ₗ⁅ℂ⁆ L := FreeLieAlgebra.lift ℂ g
  have hG : ∀ x, G (FreeLieAlgebra.of ℂ x) = g x := fun x => FreeLieAlgebra.lift_of_apply _ _
  refine ⟨lieQuotLift G (Relations.toIdeal ℂ C.cartan) (LieSubmodule.lieSpan_le.2 ?_),
    fun i => hG _, fun i => hG _, fun i => hG _⟩
  rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
    ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
  · simp [Relations.HH, LieHom.map_lie, hG, g, hh]
  · by_cases hij : i = j <;> simp [Relations.EF, hij, LieHom.map_lie, hG, g, hef]
  · simp [Relations.HE, LieHom.map_lie, hG, g, hhe, Int.cast_smul_eq_zsmul]
  · simp [Relations.HF, LieHom.map_lie, hG, g, hhf, Int.cast_smul_eq_zsmul]
  · simpa [Relations.adE, map_ad_pow, LieHom.map_lie, hG, g, pow_succ] using hee i j
  · simpa [Relations.adF, map_ad_pow, LieHom.map_lie, hG, g, pow_succ] using hff i j

/-- The Serre relations of the generators with a scalar on each. -/
theorem ad_pow_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L] {x y : L} {n : ℕ}
    (h : (LieAlgebra.ad ℂ L x ^ n) y = 0) (a b : ℂ) :
    (LieAlgebra.ad ℂ L (a • x) ^ n) (b • y) = 0 := by
  rw [map_smul, map_smul (LieAlgebra.ad ℂ L) a x, smul_pow, LinearMap.smul_apply, h, smul_zero,
    smul_zero]

/-- **The Chevalley involution** `e_i ↦ -f_i`, `f_i ↦ -e_i`, `h_i ↦ -h_i` exists. -/
theorem exists_lieHom_chevalley :
    ∃ ω : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      ∀ i, ω (C.serreGenerator (.E i)) = -C.serreGenerator (.F i) ∧
        ω (C.serreGenerator (.F i)) = -C.serreGenerator (.E i) ∧
          ω (C.serreGenerator (.H i)) = -C.serreGenerator (.H i) := by
  obtain ⟨φ, hH, hE, hF⟩ := C.exists_lieHom_family (fun i => -serreH ℂ C.cartan i)
    (fun i => -serreF ℂ C.cartan i) (fun i => -serreE ℂ C.cartan i)
    (fun i j => by rw [neg_lie, lie_neg, neg_neg, serre_lie_H_H])
    (fun i j => by
      rw [neg_lie, lie_neg, neg_neg, ← lie_skew]
      by_cases h : i = j
      · subst h; rw [serre_lie_E_F_self, if_pos rfl]
      · rw [serre_lie_E_F_of_ne ℂ C.cartan (Ne.symm h), if_neg h, neg_zero])
    (fun i j => by rw [neg_lie, lie_neg, neg_neg, serre_lie_H_F, smul_neg])
    (fun i j => by rw [neg_lie, lie_neg, neg_neg, serre_lie_H_E, smul_neg, neg_neg])
    (fun i j => by
      rw [← neg_one_smul ℂ, ← neg_one_smul ℂ (serreF ℂ C.cartan j)]
      exact ad_pow_smul (serre_ad_F ℂ C.cartan i j) _ _)
    (fun i j => by
      rw [← neg_one_smul ℂ, ← neg_one_smul ℂ (serreE ℂ C.cartan j)]
      exact ad_pow_smul (serre_ad_E ℂ C.cartan i j) _ _)
  exact ⟨φ, fun i => ⟨hE i, hF i, hH i⟩⟩

/-- **The action of a character**: `e_i ↦ s_i e_i`, `f_i ↦ s_i⁻¹ f_i`, `h_i ↦ h_i`. -/
theorem exists_lieHom_scale (s : I → ℂ) (hs : ∀ i, s i ≠ 0) :
    ∃ a : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      ∀ i, a (C.serreGenerator (.E i)) = s i • C.serreGenerator (.E i) ∧
        a (C.serreGenerator (.F i)) = (s i)⁻¹ • C.serreGenerator (.F i) ∧
          a (C.serreGenerator (.H i)) = C.serreGenerator (.H i) := by
  obtain ⟨φ, hH, hE, hF⟩ := C.exists_lieHom_family (serreH ℂ C.cartan)
    (fun i => s i • serreE ℂ C.cartan i) (fun i => (s i)⁻¹ • serreF ℂ C.cartan i)
    (serre_lie_H_H ℂ C.cartan)
    (fun i j => by
      by_cases h : i = j
      · subst h
        rw [smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ (hs i), one_smul,
          serre_lie_E_F_self, if_pos rfl]
      · rw [smul_lie, lie_smul, serre_lie_E_F_of_ne ℂ C.cartan h, smul_zero, smul_zero, if_neg h])
    (fun i j => by rw [lie_smul, serre_lie_H_E, smul_comm])
    (fun i j => by rw [lie_smul, serre_lie_H_F, smul_neg, smul_comm])
    (fun i j => ad_pow_smul (serre_ad_E ℂ C.cartan i j) _ _)
    (fun i j => ad_pow_smul (serre_ad_F ℂ C.cartan i j) _ _)
  exact ⟨φ, fun i => ⟨hE i, hF i, hH i⟩⟩

end QuantumGroup.CartanDatum

end
