/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.ProductImage

/-!
# A stabilisation times a negative crossing

The general step with the left factor any stabilisation with a torus character for its bottom and
the right one a negative crossing: the character of the fixed forms is the bottom of the left
factor, `μ λ` of the last pair and the inverse of the character of the pair.

## Main results

* `OblomkovRozansky.crossingTop_crossingBottom`.
* `OblomkovRozansky.exists_isResolvedBy_image_of_stabilisation`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

/-- The crossing roots are those of `X̃` and the root of the crossing. -/
theorem crossingRoots_eq_insert (j : Fin (n - 1)) :
    crossingRoots j = insert (crossingRoot j) (framedRoots n) := by
  ext a
  rw [mem_crossingRoots, Finset.mem_insert, mem_framedRoots]
  exact or_comm

/-- The product of the weights of the rows of `X̃` cancels the bottom of the unit. -/
theorem unitBottom_mul_prod_unitRowWeight (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    unitBottom s * ∏ a ∈ framedRoots n, unitRowWeight a s = 1 := by
  let f : Root n 1 → Root n 2 := fun a => ⟨0, a.row, a.col, a.row_lt_col⟩
  have hf : Function.Injective f := fun a b h => by
    obtain ⟨-, h₁, h₂⟩ := Root.ext_iff.1 h
    exact Root.ext (Subsingleton.elim _ _) h₁ h₂
  have h0 : framedRoots n = Finset.univ.image f := by
    ext a
    simp only [mem_framedRoots, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ha => ⟨⟨0, a.row, a.col, a.row_lt_col⟩, Root.ext ha.symm rfl rfl⟩,
      fun ⟨b, hb⟩ => hb ▸ rfl⟩
  have hN : Fintype.card (Root n 1) = lowerCount n := by
    rw [← card_framedRoots (n := n), h0, Finset.card_image_of_injective _ hf, Finset.card_univ]
  have e : ∀ a : Root n 1, unitRowWeight (f a) s =
      s.2.2.2 * s.2.2.1 ^ 2 * (s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹) := fun a => by
    rw [unitRowWeight, if_pos rfl, mul_assoc]
  rw [h0, Finset.prod_image fun a _ b _ h => hf h, unitBottom, Finset.prod_congr rfl fun a _ => e a]
  have h1 : (∏ a : Root n 1, s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹) *
      ∏ a : Root n 1, s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by group
  have h2 : ∏ a : Root n 1, s.2.2.2 * s.2.2.1 ^ 2 * (s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹) =
      s.2.2.2 ^ lowerCount n * s.2.2.1 ^ (2 * lowerCount n) *
        ∏ a : Root n 1, s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹ := by
    rw [← hN, pow_mul, ← mul_pow, ← Finset.card_univ, Finset.pow_card_mul_prod]
  rw [h2, inv_pow, inv_pow]
  set A := ∏ a : Root n 1, s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹
  set B := ∏ a : Root n 1, s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹
  calc _ = A * B * ((s.2.2.1 ^ (2 * lowerCount n))⁻¹ * s.2.2.1 ^ (2 * lowerCount n)) *
        ((s.2.2.2 ^ lowerCount n)⁻¹ * s.2.2.2 ^ lowerCount n) := by ac_rfl
    _ = 1 := by rw [h1, inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]

/-- A negative crossing leaves `μ λ` on its last bottom. -/
theorem crossingTop_crossingBottom (j : Fin (n - 1)) (s : ScaledTorus n 2) :
    crossingTop j (crossingBottom j) s = s.2.2 * s.2.1 := by
  have hne : crossingRoot j ∉ framedRoots n := by simp [mem_framedRoots, crossingRoot]
  rw [crossingTop, crossingRoots_eq_insert, Finset.prod_insert hne,
    Finset.prod_congr rfl fun a ha => show crossingRowWeight j a (1, s) = unitRowWeight a (1, s) by
      rw [crossingRowWeight, if_neg fun e : a = crossingRoot j => hne (e ▸ ha)],
    crossingBottom, crossingRowWeight, if_pos rfl]
  have h := unitBottom_mul_prod_unitRowWeight (n := n) ((1 : GL (Fin n) ℂ), s)
  set U := unitBottom ((1 : GL (Fin n) ℂ), s)
  set V := ∏ a ∈ framedRoots n, unitRowWeight a ((1 : GL (Fin n) ℂ), s)
  set a := s.1 0 (leftStrand j)
  set b := s.1 1 (leftStrand j)
  show U * (a * b⁻¹ * s.2.1⁻¹) * (s.2.2 * s.2.1 ^ 2 * b * a⁻¹ * V) = s.2.2 * s.2.1
  calc _ = U * V * (a * a⁻¹) * (b * b⁻¹) * (s.2.1⁻¹ * s.2.1 ^ 2 * s.2.2) := by ac_rfl
    _ = s.2.1⁻¹ * s.2.1 ^ 2 * s.2.2 := by rw [h, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul,
      one_mul]
    _ = _ := by rw [pow_two, inv_mul_cancel_left, mul_comm]

/-- **A stabilisation times a negative crossing resolves the forms on the image**, given a
transfer of these to the fixed forms on the fibre. -/
theorem exists_isResolvedBy_image_of_stabilisation {j : Fin (n - 1)}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)} {ι : Type} [Fintype ι]
    [LinearOrder ι] {row : ι → (configurationSpace n 2).leftInvariants}
    {χ : ι → StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {p₀ : ℕ}
    (hX : IsKoszulStabilisation (fun a => (row a : (configurationSpace n 2).Point → ℂ)) χ
      (fun s => χ₀ s) p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n 2 μ) = μ) (hχG : ∀ a g, χ a (g, 1, 1) = 1)
    (hχ₀G : ∀ g, χ₀ (g, 1, 1) = 1) (hY : IsNegativeCrossing j Y)
    {Z W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hP : IsRelativePresentation (configurationSpace n 3)
      ((proj23 n).preimageLocus (parabolicGraph j)) (fibreProduct Z j)
      fun a => pullInvariant (proj12 n) (row a).2)
    (hPd : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (dualLocus Z j)
      fun _ : Fin 1 => fibreDual j)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j)
    (hW : ∀ w ∈ W, potential n w = 0) {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
    (htransfer : ∀ ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ,
      (∀ x v, ρ x v =
        (χ₀ ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
          ((x.2 : ℤ) : ℂ) ^ p₀ * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
          (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v) →
      ∃ f : (configurationSpace n 2).LocusForms W ℂ →ₗ[ℂ]
          (proj13 n).locusInvariants (equationLocus Z j) ρ,
        IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
          ((proj13 n).locusInvariantsAction (equationLocus Z j) ρ)
          ((configurationSpace n 2).locusOperator W 0)
          ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj X Y) ∧
      C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
        ((configurationSpace n 2).locusOperator W 0) := by
  obtain ⟨hT, Φ, hM, hb, hD⟩ := hX.exists_isKoszulModel hχ hχ₀G hχG
  refine exists_isResolvedBy_image_mul_crossing hZY hX₀ hX₁ hM hD hY (fun g => ?_) hP hPd hPe hW
    fun ρ hρ => htransfer ρ fun x v => ?_
  · exact (congrFun (coe_crossingBottomCharacter j) _).symm.trans
      ((crossingBottomCharacter_mem j).1 g)
  · rw [hρ, hb, crossingTop_crossingBottom, mul_one]
    rfl

end OblomkovRozansky
