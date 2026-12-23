/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EdgeCoactionParam
import Canon.Lemmas.QuantumTrace.FaceTraceLeading
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The triangle trace after the coactions at the three sides

The triangle trace of the stated skein algebra of the model triangle forgets the order of the
states on a side.  Composed with the coactions of `O_{q²}(SL(2))` at the three sides
(`Skein.StatedSkein.exists_edgeCoaction`) it becomes a linear map

  `Ξ : S(D) → ((CF ⊗ O) ⊗ O) ⊗ O`,   `Ξ [T] = ∑ tr [T(s)] ⊗ x_{s₀ μ₀} ⊗ x_{s₁ μ₁} ⊗ x_{s₂ μ₂}`,

the sum being over the words `s₀`, `s₁`, `s₂` put in the place of the words `μ₀`, `μ₁`, `μ₂` of
the states of `T` on the sides.  The triangle trace of `T(s)` is a multiple of the monomial whose
exponents are the sums of the letters of `s₀`, `s₁`, `s₂`; these are largest for the words of
signs `+`, for which the three words in the generators are invertible multiples of the monomials
`a ^ p b ^ m`, with `p` and `m` the numbers of the states `+` and `-` of `T` on the side.  So the
coefficient of `Ξ [T]` at this vector of the tensor product basis is the coefficient of the
triangle trace of `T` with all states replaced by `+`, up to a unit, and it is the only nonzero
coefficient with these exponents.

## Main definitions

* `Skein.edgeTraceBasis w`: the tensor product basis of `((CF ⊗ O) ⊗ O) ⊗ O`.

## Main statements

* `Skein.exists_edgeTrace`: the map `Ξ` and its leading coefficient.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface QuantumGroup

noncomputable section

universe u

namespace Skein

variable {R : Type*} [CommRing R]

/-- The tensor product basis of `((CF ⊗ O) ⊗ O) ⊗ O`, for the Chekhov–Fock algebra `CF` of the
model triangle with its basis of monomials and `O = O_{q²}(SL(2))` with its monomial basis. -/
def edgeTraceBasis (w : Rˣ) :
    Module.Basis ((((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
        ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) R
      (((ChekhovFock R w ModelTriangle.triangulation.{u}.side ⊗[R] OqSL2 R (w⁻¹ ^ 4)) ⊗[R]
        OqSL2 R (w⁻¹ ^ 4)) ⊗[R] OqSL2 R (w⁻¹ ^ 4)) :=
  (((QuantumTorus.basis w (Surface.edgeForm ModelTriangle.triangulation.{u}.side)).tensorProduct
    (OqSL2.monomialBasis R (w⁻¹ ^ 4))).tensorProduct
      (OqSL2.monomialBasis R (w⁻¹ ^ 4))).tensorProduct (OqSL2.monomialBasis R (w⁻¹ ^ 4))

/-- The coordinates of an elementary tensor in the tensor product basis. -/
theorem edgeTraceBasis_repr_tmul (w : Rˣ)
    (x : ChekhovFock R w ModelTriangle.triangulation.{u}.side) (y₀ y₁ y₂ : OqSL2 R (w⁻¹ ^ 4))
    (z : Fin 3 → ℤ) (j₀ j₁ j₂ : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    (edgeTraceBasis.{u} w).repr (((x ⊗ₜ[R] y₀) ⊗ₜ[R] y₁) ⊗ₜ[R] y₂) (((z, j₀), j₁), j₂) =
      (QuantumTorus.basis w (Surface.edgeForm ModelTriangle.triangulation.{u}.side)).repr x z *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr y₀ j₀ *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr y₁ j₁ *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr y₂ j₂ := by
  unfold edgeTraceBasis
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [smul_eq_mul]
  ring

/-- **The triangle trace after the coactions at the three sides.**  There is a linear map `Ξ`
from the stated skein algebra of the model triangle to `((CF ⊗ O) ⊗ O) ⊗ O` with the following
leading coefficients.  Let `T` be a stated tangle of the triangle and `P` the stated tangle with
the same bands all of whose states are `+`; let `p e` and `m e` be the numbers of the ends of
`T` on the side `e` with the states `+` and `-`.  Every nonzero coefficient of `Ξ [T]` in the
tensor product basis has exponents of `Z` at most `p + m`, and the only one with the exponents
`p + m` is at the three monomials `a ^ (p e) b ^ (m e)`; this coefficient is invertible as soon
as the triangle trace of `P` is an invertible multiple of its monomial. -/
theorem exists_edgeTrace (w : Rˣ)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) :
    ∃ Ξ : StatedSkein ModelTriangle.orientation.{u} R w⁻¹ →ₗ[R]
        ((ChekhovFock R w ModelTriangle.triangulation.{u}.side ⊗[R] OqSL2 R (w⁻¹ ^ 4)) ⊗[R]
          OqSL2 R (w⁻¹ ^ 4)) ⊗[R] OqSL2 R (w⁻¹ ^ 4),
      ∀ T P : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, P.1.1 = T.1.1 → P.1.2 (-1) = ∅ →
        ∃ p m : Fin 3 → ℕ,
          (∀ e, P.stateSum (ModelTriangle.triangulation.{u}.edgeSet e) = (p e : ℤ) + m e) ∧
          (∀ e, T.stateSum (ModelTriangle.triangulation.{u}.edgeSet e) = (p e : ℤ) - m e) ∧
          (∀ z j₀ j₁ j₂, (edgeTraceBasis.{u} w).repr
              (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T)) (((z, j₀), j₁), j₂) ≠ 0 →
            (∀ e, z e ≤ (p e : ℤ) + m e) ∧
            ((∀ e, z e = (p e : ℤ) + m e) → j₀ = Sum.inl (0, p 0, m 0) ∧
              j₁ = Sum.inl (0, p 1, m 1) ∧ j₂ = Sum.inl (0, p 2, m 2))) ∧
          ∀ v : Rˣ, triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ P) =
              (v : R) • ChekhovFock.monomial w ModelTriangle.triangulation.{u}.side
                (fun e => P.stateSum (ModelTriangle.triangulation.{u}.edgeSet e)) →
            IsUnit ((edgeTraceBasis.{u} w).repr
              (Ξ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T))
              (((fun e => (p e : ℤ) + m e, Sum.inl (0, p 0, m 0)), Sum.inl (0, p 1, m 1)),
                Sum.inl (0, p 2, m 2))) := by
  classical
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  have hbd : ∀ e : Fin 3, τ.IsBoundaryEdge e := fun e => by
    obtain ⟨f, k, rfl⟩ := τ.side_surjective e
    exact τ.isBoundaryEdge_side_of_injective f hs k
  have hC : ∀ e : Fin 3, ∀ x ∈ τ.edgeSet e, x ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) x = τ.edgeSet e := fun e x hx =>
    ⟨IdealTriangulation.edgeSet_subset_boundary (hbd e) hx,
      IdealTriangulation.connectedComponentIn_boundary_eq (hbd e) hx⟩
  obtain ⟨Δ₀, hΔ₀⟩ := StatedSkein.exists_edgeCoaction ModelTriangle.orientation.{u} R w⁻¹ (hC 0)
  obtain ⟨Δ₁, hΔ₁⟩ := StatedSkein.exists_edgeCoaction ModelTriangle.orientation.{u} R w⁻¹ (hC 1)
  obtain ⟨Δ₂, hΔ₂⟩ := StatedSkein.exists_edgeCoaction ModelTriangle.orientation.{u} R w⁻¹ (hC 2)
  -- the value of the triangle trace on every stated tangle of the triangle
  have hφ : ∀ T₀ : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, ∃ c : R,
      triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T₀) =
        c • ChekhovFock.monomial w τ.side fun e => T₀.stateSum (τ.edgeSet e) := fun T₀ =>
    StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w hs ψ hψ
      (fun k ε ε' => exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε')
      T₀
  choose cc hcc using hφ
  refine ⟨(TensorProduct.map (TensorProduct.map (TensorProduct.map (triangleTrace w ψ)
      LinearMap.id) LinearMap.id) LinearMap.id) ∘ₗ
    (TensorProduct.map (TensorProduct.map Δ₀ LinearMap.id) LinearMap.id) ∘ₗ
    (TensorProduct.map Δ₁ LinearMap.id) ∘ₗ Δ₂, ?_⟩
  intro T P hB hplus
  -- a common parametrisation
  obtain ⟨n, m', c, a, σP, h, hBP, heP⟩ := P.2
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bandSystemSet_eq h (hB.symm.trans hBP)
  have hσP : σP = fun _ _ => 1 := by
    funext j b
    rcases Int.units_eq_one_or (σP j b) with h1 | h1
    · exact h1
    · have hmem : a j (endParam b, 0) ∈ P.1.2 (-1) := by
        rw [heP]
        exact mem_bandEnds_iff.2 ⟨(j, b), h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [hplus] at hmem
      exact absurd hmem (notMem_empty _)
  have hT : T = StatedTangle.ofParam h σ := Subtype.ext (Prod.ext (hB.symm.trans hBP) hσ)
  have hP : P = StatedTangle.ofParam h (fun _ _ => 1) :=
    Subtype.ext (Prod.ext hBP (hσP ▸ heP))
  have hd01 : Disjoint (τ.edgeSet 0) (τ.edgeSet 1) := τ.edgeSet_disjoint (by decide)
  have hd02 : Disjoint (τ.edgeSet 0) (τ.edgeSet 2) := τ.edgeSet_disjoint (by decide)
  have hd12 : Disjoint (τ.edgeSet 1) (τ.edgeSet 2) := τ.edgeSet_disjoint (by decide)
  -- the relabelled states
  set rel : (Fin (edgeEndList (τ.edgeSet 0) a).length → ℤˣ) →
      (Fin (edgeEndList (τ.edgeSet 1) a).length → ℤˣ) →
      (Fin (edgeEndList (τ.edgeSet 2) a).length → ℤˣ) → Fin m' → Bool → ℤˣ :=
    fun s₀ s₁ s₂ => relabelAt (τ.edgeSet 0) a (relabelAt (τ.edgeSet 1) a
      (relabelAt (τ.edgeSet 2) a σ (List.ofFn s₂)) (List.ofFn s₁)) (List.ofFn s₀) with hrel
  have hl0 : ∀ s₀ s₁ s₂, edgeLetters (τ.edgeSet 0) a (rel s₀ s₁ s₂) = s₀ := fun s₀ s₁ s₂ =>
    edgeLetters_relabelAt _ s₀
  have hl1 : ∀ s₀ s₁ s₂, edgeLetters (τ.edgeSet 1) a (rel s₀ s₁ s₂) = s₁ := fun s₀ s₁ s₂ => by
    rw [hrel]
    simp only
    rw [edgeLetters_relabelAt_of_disjoint hd01, edgeLetters_relabelAt]
  have hl2 : ∀ s₀ s₁ s₂, edgeLetters (τ.edgeSet 2) a (rel s₀ s₁ s₂) = s₂ := fun s₀ s₁ s₂ => by
    rw [hrel]
    simp only
    rw [edgeLetters_relabelAt_of_disjoint hd02, edgeLetters_relabelAt_of_disjoint hd12,
      edgeLetters_relabelAt]
  have hsum : ∀ (σ' : Fin m' → Bool → ℤˣ) (e : Fin 3),
      (StatedTangle.ofParam h σ').stateSum (τ.edgeSet e) =
        ∑ k, ((edgeLetters (τ.edgeSet e) a σ' k : ℤˣ) : ℤ) := fun σ' e => by
    rw [StatedTangle.stateSum_eq _ h rfl, paramStateSum_eq_sum_edgeLetters]
  -- the formula for `Ξ`
  have hΞ : ((TensorProduct.map (TensorProduct.map (TensorProduct.map (triangleTrace w ψ)
      LinearMap.id) LinearMap.id) LinearMap.id) ∘ₗ
      (TensorProduct.map (TensorProduct.map Δ₀ LinearMap.id) LinearMap.id) ∘ₗ
      (TensorProduct.map Δ₁ LinearMap.id) ∘ₗ Δ₂)
        (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T) =
      ∑ s₂, ∑ s₁, ∑ s₀, ((((cc (StatedTangle.ofParam h (rel s₀ s₁ s₂))) •
        ChekhovFock.monomial w τ.side fun e =>
          (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet e)) ⊗ₜ[R]
        OqSL2.signWord s₀ (edgeLetters (τ.edgeSet 0) a σ)) ⊗ₜ[R]
        OqSL2.signWord s₁ (edgeLetters (τ.edgeSet 1) a σ)) ⊗ₜ[R]
        OqSL2.signWord s₂ (edgeLetters (τ.edgeSet 2) a σ) := by
    rw [hT]
    simp only [LinearMap.comp_apply]
    rw [StatedSkein.edgeCoaction_ofParam hΔ₂ h σ]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      StatedSkein.edgeCoaction_ofParam hΔ₁ h, TensorProduct.sum_tmul,
      StatedSkein.edgeCoaction_ofParam hΔ₀ h, hcc]
    refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun s₀ _ => ?_
    rw [edgeLetters_relabelAt_of_disjoint hd12.symm,
      edgeLetters_relabelAt_of_disjoint hd01.symm, edgeLetters_relabelAt_of_disjoint hd02.symm]
  -- the coordinates of `Ξ [T]`
  have hrepr : ∀ z j₀ j₁ j₂, (edgeTraceBasis.{u} w).repr
      (((TensorProduct.map (TensorProduct.map (TensorProduct.map (triangleTrace w ψ)
      LinearMap.id) LinearMap.id) LinearMap.id) ∘ₗ
      (TensorProduct.map (TensorProduct.map Δ₀ LinearMap.id) LinearMap.id) ∘ₗ
      (TensorProduct.map Δ₁ LinearMap.id) ∘ₗ Δ₂)
        (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T)) (((z, j₀), j₁), j₂) =
      ∑ s₂, ∑ s₁, ∑ s₀, (cc (StatedTangle.ofParam h (rel s₀ s₁ s₂)) *
        (if (fun e => (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet e)) = z
          then 1 else 0)) *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
          (OqSL2.signWord s₀ (edgeLetters (τ.edgeSet 0) a σ)) j₀ *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
          (OqSL2.signWord s₁ (edgeLetters (τ.edgeSet 1) a σ)) j₁ *
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
          (OqSL2.signWord s₂ (edgeLetters (τ.edgeSet 2) a σ)) j₂ := by
    intro z j₀ j₁ j₂
    rw [hΞ]
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ =>
      Finset.sum_congr rfl fun s₀ _ => ?_
    rw [edgeTraceBasis_repr_tmul, map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e,
      QuantumTorus.repr_e, Finsupp.single_apply, smul_eq_mul]
  -- the numbers of the states
  refine ⟨fun e => OqSL2.plusCount (edgeLetters (τ.edgeSet e) a σ),
    fun e => OqSL2.minusCount (edgeLetters (τ.edgeSet e) a σ), fun e => ?_, fun e => ?_,
    fun z j₀ j₁ j₂ hne => ?_, fun v hv => ?_⟩
  · rw [hP, hsum]
    have h1 := OqSL2.plusCount_add_minusCount (edgeLetters (τ.edgeSet e) a σ)
    have h2 : ∀ k, ((edgeLetters (τ.edgeSet e) a (fun _ _ => (1 : ℤˣ)) k : ℤˣ) : ℤ) = 1 :=
      fun k => rfl
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast h1.symm
  · rw [hT, hsum, OqSL2.sum_eq_plusCount_sub_minusCount]
  · rw [hrepr] at hne
    obtain ⟨s₂, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨s₁, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨s₀, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hz : (fun e => (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet e)) = z := by
      by_contra hz
      rw [if_neg hz] at hne
      simp at hne
    have hj₀ : (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
        (OqSL2.signWord s₀ (edgeLetters (τ.edgeSet 0) a σ)) j₀ ≠ 0 := fun h0 => by
      rw [h0] at hne
      simp at hne
    have hj₁ : (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
        (OqSL2.signWord s₁ (edgeLetters (τ.edgeSet 1) a σ)) j₁ ≠ 0 := fun h0 => by
      rw [h0] at hne
      simp at hne
    have hj₂ : (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr
        (OqSL2.signWord s₂ (edgeLetters (τ.edgeSet 2) a σ)) j₂ ≠ 0 := fun h0 => by
      rw [h0] at hne
      simp at hne
    have hz0 : z 0 = ∑ k, ((s₀ k : ℤˣ) : ℤ) := by
      rw [← hz]
      show (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 0) = _
      rw [hsum, hl0]
    have hz1 : z 1 = ∑ k, ((s₁ k : ℤˣ) : ℤ) := by
      rw [← hz]
      show (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 1) = _
      rw [hsum, hl1]
    have hz2 : z 2 = ∑ k, ((s₂ k : ℤˣ) : ℤ) := by
      rw [← hz]
      show (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 2) = _
      rw [hsum, hl2]
    have hlen : ∀ e : Fin 3, ((edgeEndList (τ.edgeSet e) a).length : ℤ) =
        (OqSL2.plusCount (edgeLetters (τ.edgeSet e) a σ) : ℤ) +
          OqSL2.minusCount (edgeLetters (τ.edgeSet e) a σ) := fun e => by
      exact_mod_cast (OqSL2.plusCount_add_minusCount (edgeLetters (τ.edgeSet e) a σ)).symm
    have key : ∀ {N : ℕ} (s μ : Fin N → ℤˣ) (j : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)),
        (OqSL2.monomialBasis R (w⁻¹ ^ 4)).repr (OqSL2.signWord s μ) j ≠ 0 →
        ∑ k, ((s k : ℤˣ) : ℤ) = N → j = Sum.inl (0, OqSL2.plusCount μ, OqSL2.minusCount μ) := by
      intro N s μ j hj hsN
      have hs1 : s = fun _ => 1 := funext fun k => OqSL2.eq_one_of_sum_eq hsN k
      obtain ⟨v, hv⟩ := OqSL2.exists_repr_signWord_one (R := R) (q := w⁻¹ ^ 4) μ
      rw [hs1, hv, Finsupp.single_apply] at hj
      by_contra hjne
      exact hj (if_neg fun h' => hjne h'.symm)
    refine ⟨fun e => ?_, fun hall => ⟨?_, ?_, ?_⟩⟩
    · fin_cases e
      · exact (hz0.trans_le (OqSL2.sum_le_length s₀)).trans_eq (hlen 0)
      · exact (hz1.trans_le (OqSL2.sum_le_length s₁)).trans_eq (hlen 1)
      · exact (hz2.trans_le (OqSL2.sum_le_length s₂)).trans_eq (hlen 2)
    · exact key s₀ _ j₀ hj₀ (hz0.symm.trans ((hall 0).trans (hlen 0).symm))
    · exact key s₁ _ j₁ hj₁ (hz1.symm.trans ((hall 1).trans (hlen 1).symm))
    · exact key s₂ _ j₂ hj₂ (hz2.symm.trans ((hall 2).trans (hlen 2).symm))
  · have hlen : ∀ e : Fin 3, ((edgeEndList (τ.edgeSet e) a).length : ℤ) =
        (OqSL2.plusCount (edgeLetters (τ.edgeSet e) a σ) : ℤ) +
          OqSL2.minusCount (edgeLetters (τ.edgeSet e) a σ) := fun e => by
      exact_mod_cast (OqSL2.plusCount_add_minusCount (edgeLetters (τ.edgeSet e) a σ)).symm
    -- only the words of signs `+` have the largest exponents
    have hzero : ∀ s₀ s₁ s₂, ¬ (s₀ = (fun _ => 1) ∧ s₁ = (fun _ => 1) ∧ s₂ = fun _ => 1) →
        (fun e => (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet e)) ≠
          fun e => (OqSL2.plusCount (edgeLetters (τ.edgeSet e) a σ) : ℤ) +
            OqSL2.minusCount (edgeLetters (τ.edgeSet e) a σ) := by
      intro s₀ s₁ s₂ hne heq
      refine hne ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩
      · have e0 : (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 0) = _ :=
          congrFun heq 0
        rw [hsum, hl0] at e0
        exact OqSL2.eq_one_of_sum_eq (e0.trans (hlen 0).symm) k
      · have e1 : (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 1) = _ :=
          congrFun heq 1
        rw [hsum, hl1] at e1
        exact OqSL2.eq_one_of_sum_eq (e1.trans (hlen 1).symm) k
      · have e2 : (StatedTangle.ofParam h (rel s₀ s₁ s₂)).stateSum (τ.edgeSet 2) = _ :=
          congrFun heq 2
        rw [hsum, hl2] at e2
        exact OqSL2.eq_one_of_sum_eq (e2.trans (hlen 2).symm) k
    -- the words of signs `+` give the tangle `P`
    have hrel1 : rel (fun _ => 1) (fun _ => 1) (fun _ => 1) = fun _ _ => 1 := by
      funext j b
      simp only [hrel]
      rw [relabelAt_ofFn_one]
      split_ifs with h0
      · rfl
      rw [relabelAt_ofFn_one]
      split_ifs with h1
      · rfl
      rw [relabelAt_ofFn_one]
      split_ifs with h2
      · rfl
      exfalso
      obtain ⟨e, -, he⟩ := (IdealTriangulation.mem_boundary_iff (T := τ)).1 (h.end_mem (j, b))
      fin_cases e
      · exact h0 he
      · exact h1 he
      · exact h2 he
    have hone : (fun e => (StatedTangle.ofParam h (rel (fun _ => 1) (fun _ => 1)
        (fun _ => 1))).stateSum (τ.edgeSet e)) =
        fun e => (OqSL2.plusCount (edgeLetters (τ.edgeSet e) a σ) : ℤ) +
          OqSL2.minusCount (edgeLetters (τ.edgeSet e) a σ) := by
      funext e
      have h2 : ∀ k, ((edgeLetters (τ.edgeSet e) a (fun _ _ => (1 : ℤˣ)) k : ℤˣ) : ℤ) = 1 :=
        fun k => rfl
      rw [hrel1, hsum]
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hlen e
    have hccP : cc (StatedTangle.ofParam h (rel (fun _ => 1) (fun _ => 1) (fun _ => 1))) = v := by
      rw [hrel1, ← hP]
      have h1 := (hcc P).symm.trans hv
      have h2 := congrArg (fun x => (QuantumTorus.basis w (Surface.edgeForm τ.side)).repr x
        fun e => P.stateSum (τ.edgeSet e)) h1
      simp only [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, smul_eq_mul] at h2
      rw [QuantumTorus.repr_e, Finsupp.single_eq_same, mul_one, mul_one] at h2
      exact h2
    rw [hrepr, Finset.sum_eq_single (fun _ => 1) (fun s₂ _ hs₂ =>
        Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₀ _ => by
          rw [if_neg (hzero s₀ s₁ s₂ fun hh => hs₂ hh.2.2)]
          simp) (fun hh => absurd (Finset.mem_univ _) hh),
      Finset.sum_eq_single (fun _ => 1) (fun s₁ _ hs₁ => Finset.sum_eq_zero fun s₀ _ => by
          rw [if_neg (hzero s₀ s₁ _ fun hh => hs₁ hh.2.1)]
          simp) (fun hh => absurd (Finset.mem_univ _) hh),
      Finset.sum_eq_single (fun _ => 1) (fun s₀ _ hs₀ => by
          rw [if_neg (hzero s₀ _ _ fun hh => hs₀ hh.1)]
          simp) (fun hh => absurd (Finset.mem_univ _) hh),
      if_pos hone, hccP]
    obtain ⟨v₀, hv₀⟩ := OqSL2.exists_repr_signWord_one (R := R) (q := w⁻¹ ^ 4)
      (edgeLetters (τ.edgeSet 0) a σ)
    obtain ⟨v₁, hv₁⟩ := OqSL2.exists_repr_signWord_one (R := R) (q := w⁻¹ ^ 4)
      (edgeLetters (τ.edgeSet 1) a σ)
    obtain ⟨v₂, hv₂⟩ := OqSL2.exists_repr_signWord_one (R := R) (q := w⁻¹ ^ 4)
      (edgeLetters (τ.edgeSet 2) a σ)
    rw [hv₀, hv₁, hv₂, Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same,
      mul_one]
    exact ((v.isUnit.mul v₀.isUnit).mul v₁.isUnit).mul v₂.isUnit

end Skein
