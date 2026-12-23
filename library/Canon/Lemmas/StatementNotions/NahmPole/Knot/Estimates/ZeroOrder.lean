/-
The term of order zero of the linearised equations for fields without normal one-form.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pointwise

/-!
# The term of order zero of a model

In the standard coframe the linearised equations at fields `(A, Φ)` with `Φ₃ = 0` have as term of
order zero the pole of `ad Φ` plus, for each direction, the symbol after the componentwise action
of `ad A`.  So it is symmetric when only `A₁`, `A₂` are non-zero, anticommutes with the symbol
along `x⁰`, and its product with the radial symbol is symmetric when `x¹ A₁ + x² A₂ = 0`.

## Main definitions

* `KapustinWitten.KnotEstimate.blockDiag f`: a map applied to the eight components.
* `KapustinWitten.KnotEstimate.zeroTerm cA cΦ`: the term of order zero.

## Main results

* `KapustinWitten.KnotEstimate.remainderMap_eq_zeroTerm`: it is that term.
* `KapustinWitten.KnotEstimate.zeroTerm_symm`, `zeroTerm_anticomm`, `zeroTerm_radial`.
-/

open Matrix NahmPole
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map applied to each of the eight components. -/
def blockDiag (f : V →ₗ[ℝ] V) : Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap
    ((blockEquiv V).symm.toLinearMap ∘ₗ mapPair f ∘ₗ (blockEquiv V).toLinearMap)

/-- Its components. -/
theorem blockEquiv_blockDiag (f : V →ₗ[ℝ] V) (x : Blocks V) :
    blockEquiv V (blockDiag f x) = mapPair f (blockEquiv V x) :=
  (blockEquiv V).apply_symm_apply _

/-- It commutes with the symbols. -/
theorem blockDiag_symbolMap (f : V →ₗ[ℝ] V) (ξ : Fin 4 → ℝ) (x : Blocks V) :
    blockDiag f (symbolMap ξ x) = symbolMap ξ (blockDiag f x) := by
  refine (blockEquiv V).injective ?_
  simp only [blockEquiv_blockDiag, blockEquiv_symbolMap, map_add, map_smul]
  refine congrArg (ξ 3 • mapPair f (blockEquiv V x) + ·) ?_
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [mapPair, modelSymbol, blockSymbol, map_add, map_sub, map_smul, map_neg]

/-- A skew map gives a skew map. -/
theorem blockDiag_skew {f : V →ₗ[ℝ] V} (hf : ∀ p q, ⟪f p, q⟫ = -⟪p, f q⟫) (x y : Blocks V) :
    ⟪blockDiag f x, y⟫ = -⟪x, blockDiag f y⟫ := by
  simp only [inner_eq_modelInner, blockEquiv_blockDiag, modelInner, blockInner, mapPair,
    LinearMap.prodMap_apply, LinearMap.compLeft_apply, Function.comp_apply, hf,
    Finset.sum_neg_distrib, neg_add]

/-- The pole of `cΦ` plus the symbols after the componentwise `cA`. -/
def zeroTerm (cA : Fin 4 → V →ₗ[ℝ] V) (cΦ : Fin 3 → V →ₗ[ℝ] V) : Blocks V →L[ℝ] Blocks V :=
  poleMap cΦ + ∑ μ, symbolMap (Pi.single μ 1) ∘L blockDiag (cA μ)

/-- Its value. -/
theorem zeroTerm_apply (cA : Fin 4 → V →ₗ[ℝ] V) (cΦ : Fin 3 → V →ₗ[ℝ] V) (x : Blocks V) :
    zeroTerm cA cΦ x = poleMap cΦ x + ∑ μ, symbolMap (Pi.single μ 1) (blockDiag (cA μ) x) := by
  simp [zeroTerm]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- **The term of order zero**, for fields whose commutators on the image of `inc` are the images
of `cA` and `cΦ`. -/
theorem remainderMap_eq_zeroTerm {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hproj : ∀ X, proj (inc X) = X) {A Φ : Fin 4 → 𝔸} (hΦ : Φ 3 = 0)
    {cA : Fin 4 → V →ₗ[ℝ] V} {cΦ : Fin 3 → V →ₗ[ℝ] V}
    (hA : ∀ μ X, inc (cA μ X) = A μ * inc X - inc X * A μ)
    (hΦ' : ∀ a : Fin 3, ∀ X, inc (cΦ a X) = Φ a.castSucc * inc X - inc X * Φ a.castSucc)
    (w : Blocks V) : remainderMap inc proj (0, A, Φ) w = zeroTerm cA cΦ w := by
  have hsplit : ((0 : Fin 4 → ℝ), A, Φ) = (0, A, 0) + (0, 0, Φ) := by simp
  rw [hsplit, map_add, LinearMap.add_apply, zeroTerm_apply, add_comm (poleMap cΦ w)]
  congr 1
  · set z := unblock inc w with hz
    set d : Fin 4 → Blocks V := fun μ => blockDiag (cA μ) w
    have hd : ∀ μ, fieldMap 1 LinearMap.id inc (d μ) =
        ((fun ν => A μ * z.1 ν - z.1 ν * A μ), fun ν => A μ * z.2 ν - z.2 ν * A μ) := fun μ => by
      refine Prod.ext ?_ ?_ <;> funext ν <;> fin_cases ν <;>
        simp [d, hz, fieldMap, formChange, unblock, pullOne_one, mapPair, blocks,
          blockEquiv_blockDiag, hA]
    have h := linearization_fieldMap_deriv (g := 1) (J := 1) (K := 1) (σ := LinearMap.id)
      (inc := inc) (by simp) (by simp) (by simp) (fun _ _ => rfl) d
    have hl : zeroOrderMap (1 : Matrix (Fin 4) (Fin 4) ℝ) (0, A, 0) z =
        valueMap 1 LinearMap.id inc (∑ μ, symbolMap (Pi.single μ 1) (d μ)) := by
      rw [zeroOrderMap_apply, show (fun μ => symbolMap (Pi.single μ 1) (d μ)) =
        fun μ => symbolMap ((1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ μ) (d μ) from funext fun μ => by
          congr 2; funext ν; simp [Matrix.one_apply, Pi.single_apply, eq_comm], ← h]
      simp only [jetLinearization, divergence, derivJet, hd, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.zero_apply, zero_smul, smul_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        Finset.sum_const_zero]
    show (blockEquiv V).symm (mapPair proj (valueBlock (zeroOrderMap 1 (0, A, 0) z))) = _
    rw [hl]
    have hv := valueInv_valueMap (K := 1) (J := (1 : Matrix (Fin 4) (Fin 4) ℝ))
      (σ := LinearMap.id) (σ' := LinearMap.id) (inc := inc) (proj := proj) (by simp) rfl hproj
      (∑ μ, symbolMap (Pi.single μ 1) (d μ))
    rw [valueInv] at hv
    simp only [LinearMap.comp_apply, valueChange_one, LinearEquiv.coe_coe] at hv
    exact hv
  · have hmod := valueBlock_linearization_pole inc (c := cΦ) (t := fun a => Φ a.castSucc) hΦ' 1
      (blocks (blockEquiv V w).1 (blockEquiv V w).2).1
      (blocks (blockEquiv V w).1 (blockEquiv V w).2).2 0 0
    have hm0 := modelSystem_eq_sum_symbolMap cΦ 1 0 w 0
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply, map_zero,
      add_zero, one_smul] at hm0
    have hb0 : (fun μ => blocks ((0 : Fin 4 → Fin 4 → V) μ) ((0 : Fin 4 → Fin 4 → V) μ)) = 0 := by
      funext μ
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
    rw [blocks_blocks, hb0, show (0 : Fin 4 → (Fin 4 → V) × (Fin 4 → V)) = fun _ => 0 from rfl,
      hm0] at hmod
    have e : (1 : ℝ) • (![Φ (Fin.castSucc 0), Φ (Fin.castSucc 1), Φ (Fin.castSucc 2), 0] :
        Fin 4 → 𝔸) = Φ := by
      rw [one_smul]; funext μ; fin_cases μ <;> simp [hΦ]
    rw [e] at hmod
    show (blockEquiv V).symm (mapPair proj (valueBlock (zeroOrderMap 1 (0, 0, Φ)
      (unblock inc w)))) = _
    rw [zeroOrderMap_apply]
    refine (blockEquiv V).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    refine (congrArg (mapPair proj) ?_).trans (?_ : mapPair proj (mapPair inc
      (blockEquiv V (poleMap cΦ w))) = _)
    · refine Eq.trans (congrArg valueBlock ?_) hmod
      congr 1
      simp [unblock, mapPair, Pi.zero_def, Function.comp_def]
      exact ⟨rfl, rfl⟩
    · refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair, hproj]

variable {cA : Fin 4 → V →ₗ[ℝ] V} {cΦ : Fin 3 → V →ₗ[ℝ] V}

/-- The symbols of two coordinate directions along the boundary. -/
theorem symbolMap_clifford_single {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (x : Blocks V) :
    symbolMap (Pi.single i 1) (symbolMap (Pi.single j 1) x) +
        symbolMap (Pi.single j 1) (symbolMap (Pi.single i 1) x) =
      if i = j then (-2 : ℝ) • x else 0 := by
  rw [symbolMap_clifford (by simp [Pi.single_eq_of_ne hi.symm])
    (by simp [Pi.single_eq_of_ne hj.symm])]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

/-- With only `A₁`, `A₂` the term has two summands beyond the pole. -/
theorem zeroTerm_apply_two (h0 : cA 0 = 0) (h3 : cA 3 = 0) (x : Blocks V) :
    zeroTerm cA cΦ x = poleMap cΦ x + symbolMap (Pi.single 1 1) (blockDiag (cA 1) x) +
      symbolMap (Pi.single 2 1) (blockDiag (cA 2) x) := by
  have h : blockDiag (0 : V →ₗ[ℝ] V) x = 0 := (blockEquiv V).injective (by
    rw [blockEquiv_blockDiag, map_zero]
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair])
  simp [zeroTerm_apply, Fin.sum_univ_four, h0, h3, h, add_assoc]

/-- The term is symmetric. -/
theorem zeroTerm_symm (hA : ∀ μ p q, ⟪cA μ p, q⟫ = -⟪p, cA μ q⟫)
    (hΦ : ∀ a p q, ⟪cΦ a p, q⟫ = -⟪p, cΦ a q⟫) (h0 : cA 0 = 0) (h3 : cA 3 = 0)
    (x y : Blocks V) : ⟪zeroTerm cA cΦ x, y⟫ = ⟪x, zeroTerm cA cΦ y⟫ := by
  have h : ∀ μ : Fin 4, μ ≠ 3 → ⟪symbolMap (Pi.single μ 1) (blockDiag (cA μ) x), y⟫ =
      ⟪x, symbolMap (Pi.single μ 1) (blockDiag (cA μ) y)⟫ := fun μ hμ => by
    rw [symbolMap_skew (by simp [Pi.single_eq_of_ne hμ.symm]), blockDiag_skew (hA μ), neg_neg,
      blockDiag_symbolMap]
  simp only [zeroTerm_apply_two h0 h3, inner_add_left, inner_add_right, poleMap_symm hΦ,
    h 1 (by decide), h 2 (by decide)]

/-- The term anticommutes with the symbol along `x⁰`. -/
theorem zeroTerm_anticomm (h0 : cA 0 = 0) (h3 : cA 3 = 0) (x : Blocks V) :
    symbolMap (Pi.single 0 1) (zeroTerm cA cΦ x) =
      -zeroTerm cA cΦ (symbolMap (Pi.single 0 1) x) := by
  have h : ∀ μ : Fin 4, μ ≠ 3 → μ ≠ 0 →
      symbolMap (Pi.single 0 1) (symbolMap (Pi.single μ 1) (blockDiag (cA μ) x)) =
        -symbolMap (Pi.single μ 1) (blockDiag (cA μ) (symbolMap (Pi.single 0 1) x)) :=
      fun μ hμ hμ0 => by
    rw [blockDiag_symbolMap, eq_neg_iff_add_eq_zero, symbolMap_clifford_single (by decide) hμ,
      if_neg hμ0.symm]
  simp only [zeroTerm_apply_two h0 h3, map_add, h 1 (by decide) (by decide),
    h 2 (by decide) (by decide), poleMap_symbolMap cΦ (show (Pi.single 0 1 : Fin 4 → ℝ) 3 = 0 by
      simp)]
  abel

/-- The product with the radial symbol is symmetric where `x¹ A₁ + x² A₂` vanishes. -/
theorem zeroTerm_radial (hA : ∀ μ p q, ⟪cA μ p, q⟫ = -⟪p, cA μ q⟫)
    (hΦ : ∀ a p q, ⟪cΦ a p, q⟫ = -⟪p, cΦ a q⟫) (h0 : cA 0 = 0) (h3 : cA 3 = 0) {x₁ x₂ y : ℝ}
    (hrot : x₁ • cA 1 + x₂ • cA 2 = 0) (p q : Blocks V) :
    ⟪y • zeroTerm cA cΦ p - x₁ • symbolMap (Pi.single 1 1) (zeroTerm cA cΦ p) -
        x₂ • symbolMap (Pi.single 2 1) (zeroTerm cA cΦ p), q⟫ =
      ⟪p, y • zeroTerm cA cΦ q - x₁ • symbolMap (Pi.single 1 1) (zeroTerm cA cΦ q) -
        x₂ • symbolMap (Pi.single 2 1) (zeroTerm cA cΦ q)⟫ := by
  set B := zeroTerm cA cΦ
  set s : Fin 4 → Blocks V →L[ℝ] Blocks V := fun μ => symbolMap (Pi.single μ 1)
  have hs : ∀ μ : Fin 4, μ ≠ 3 → ⟪s μ (B p), q⟫ = -⟪p, B (s μ q)⟫ := fun μ hμ => by
    rw [symbolMap_skew (by simp [Pi.single_eq_of_ne hμ.symm]), zeroTerm_symm hA hΦ h0 h3]
  have hc : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 →
      s i (s j (blockDiag (cA j) q)) + s j (blockDiag (cA j) (s i q)) =
        if i = j then (-2 : ℝ) • blockDiag (cA j) q else 0 := fun i j hi hj => by
    rw [blockDiag_symbolMap, symbolMap_clifford_single hi hj]
  have hB : ∀ i : Fin 4, i = 1 ∨ i = 2 → s i (B q) + B (s i q) =
      (-2 : ℝ) • blockDiag (cA i) q := fun i hi => by
    have hi3 : i ≠ 3 := by rcases hi with rfl | rfl <;> decide
    simp only [B, zeroTerm_apply_two h0 h3, map_add, s,
      poleMap_symbolMap cΦ (show (Pi.single i 1 : Fin 4 → ℝ) 3 = 0 by
        simp [Pi.single_eq_of_ne hi3.symm])]
    have h1 := hc i 1 hi3 (by decide)
    have h2 := hc i 2 hi3 (by decide)
    rcases hi with rfl | rfl
    · rw [if_pos rfl] at h1; rw [if_neg (by decide)] at h2
      linear_combination (norm := (simp only [s]; module)) h1 + h2
    · rw [if_pos rfl] at h2; rw [if_neg (by decide)] at h1
      linear_combination (norm := (simp only [s]; module)) h1 + h2
  have hd : x₁ • blockDiag (cA 1) q + x₂ • blockDiag (cA 2) q = 0 := by
    refine (blockEquiv V).injective ?_
    simp only [map_add, map_smul, blockEquiv_blockDiag, map_zero]
    refine Prod.ext ?_ ?_ <;> funext i <;>
      simpa [mapPair] using LinearMap.congr_fun hrot _
  have key : x₁ • B (s 1 q) + x₂ • B (s 2 q) = -(x₁ • s 1 (B q) + x₂ • s 2 (B q)) := by
    have e1 := hB 1 (Or.inl rfl)
    have e2 := hB 2 (Or.inr rfl)
    linear_combination (norm := module) x₁ • e1 + x₂ • e2 + (-2 : ℝ) • hd
  have k := congrArg (fun v => ⟪p, v⟫) key
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_add_right, inner_neg_right, hs 1 (by decide), hs 2 (by decide), B,
    zeroTerm_symm hA hΦ h0 h3 p q, s] at k ⊢
  linarith

end KapustinWitten.KnotEstimate

end
