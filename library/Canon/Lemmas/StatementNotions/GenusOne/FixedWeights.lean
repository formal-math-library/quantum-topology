import Canon.Lemmas.ShortProofs.CharacterVariety.BraidingCharacters
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate
import Canon.Lemmas.StatementNotions.GenusOne.FixedRegularRoot

/-!
# Dominant weights that an element of the Weyl group fixes

Let an element of the Weyl group fix a point of the torus and regular points near it.  Its order `N`
is prime to that of the parameter `q`, so a character of the weights that it fixes and whose order
divides that of `q` is the double braiding with a weight that it fixes: a multiple of the sum over
the orbit of a weight with this double braiding.

## Main result

* `StatementNotions.GenusOne.FixesRegular.exists_weight`
-/

open QuantumGroup ShortProofs FurtherNotions.QuantumGroup.ReductiveDatum ChainFactorization

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The form of the data of a braiding on a root is a multiple of the coroot. -/
private theorem two_mul_form_root [DecidableEq I] (D : RibbonDatum G ℂ q) (β : G.cartan.roots)
    (x : Λ) : 2 * D.form x ((rootDatum G).root β) =
      D.denom * G.cartan.rootNorm β * (rootDatum G).coroot' β x := by
  have h₁ : (rootDatum G).coroot' β x = G.cartan.corootPairing β fun j => G.coroot j x := by
    rw [rootDatum_coroot'_apply, G.cartan.corootPairing_eq_sum_of_mem_roots β.2]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h₂ : D.form x ((rootDatum G).root β) =
      D.denom * G.cartan.form β fun j => G.coroot j x := by
    change D.form x (∑ i, (β : I → ℤ) i • G.root i) = _
    rw [map_sum, CartanDatum.form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, D.form_root, smul_eq_mul, mul_left_comm]
    rfl
  rw [h₁, h₂, mul_assoc, mul_comm (G.cartan.rootNorm β), G.cartan.corootPairing_mul_rootNorm β.2]
  ring

/-- The form of the data of a braiding is invariant under the Weyl group. -/
private theorem form_apply_apply [DecidableEq I] (D : RibbonDatum G ℂ q) {v : Λ ≃ₗ[ℤ] Λ}
    (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection)) (x y : Λ) :
    D.form (v x) (v y) = D.form x y := by
  induction hv using Subgroup.closure_induction generalizing x y with
  | one => rfl
  | mul u v _ _ hu hv => exact (hu _ _).trans (hv x y)
  | inv u _ hu =>
    rw [← hu]
    exact congrArg₂ (fun x y => D.form x y) (u.apply_symm_apply x) (u.apply_symm_apply y)
  | mem u hu =>
    obtain ⟨β, rfl⟩ := hu
    have h₁ := two_mul_form_root D β x
    have h₂ := two_mul_form_root D β y
    have h₃ := two_mul_form_root D β ((rootDatum G).root β)
    rw [RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same] at h₃
    simp only [RootPairing.reflection_apply, map_sub, AddMonoidHom.sub_apply, map_zsmul,
      AddMonoidHom.zsmul_apply, smul_eq_mul]
    rw [D.form_symm ((rootDatum G).root β) y]
    refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
    linear_combination (-(rootDatum G).coroot' β x) * h₂ - (rootDatum G).coroot' β y * h₁ +
      (rootDatum G).coroot' β x * (rootDatum G).coroot' β y * h₃

/-- **Characters of order `l`** that the element fixes come from dominant weights that it fixes. -/
theorem FixesRegular.exists_weight [DecidableEq I] (hD : IsFactorisableBraiding D)
    (hGq : SatisfiesRootOfUnityAssumption G q) (hq : Odd (orderOf q)) {s : Multiplicative Λ →* ℂˣ}
    {v : Λ ≃ₗ[ℤ] Λ} (h : FixesRegular G s v) {y : Λ} (hy : v y = y)
    (hy0 : ∀ i, 0 ≤ G.coroot i y) (hy' : ∀ i, G.coroot i y = 0 → ∀ m, v m = m → G.coroot i m = 0)
    {ε : Multiplicative Λ →* ℂˣ} (hε : ∀ x, ε x ^ orderOf q = 1)
    (hεv : ∀ x, ε (.ofAdd (v x)) = ε (.ofAdd x)) :
    ∃ μ : Λ, v μ = μ ∧ (∀ i, 0 ≤ G.coroot i μ) ∧ ∀ x, D.bicharacter (2 • x) μ = ε (.ofAdd x) := by
  obtain ⟨x₁, hx₁⟩ := hD.exists_bicharacter_eq hGq.isFrobeniusOrder hε
  obtain ⟨N, -, hN, hvN⟩ := h.exists_pow_eq_one hGq
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hN
  -- the double braidings with a weight, as a character
  let χ (x : Λ) : Λ →+ Additive ℂˣ :=
    (zmultiplesHom (Additive ℂˣ) (.ofMul D.qRoot)).comp (D.form (2 • x))
  have hχ (x m) : χ x m = .ofMul (D.bicharacter (2 • x) m) := rfl
  have hχ₁ (x) : χ x x₁ = .ofMul (ε (.ofAdd x)) := by
    rw [hχ, ← hx₁, RibbonDatum.bicharacter, RibbonDatum.bicharacter, RibbonDatum.bicharacter,
      D.form_symm x₁ x, map_nsmul, AddMonoidHom.nsmul_apply, two_nsmul, zpow_add]
  have hvk (k : ℕ) (x) : χ x ((v ^ k) x₁) = .ofMul (ε (.ofAdd x)) := by
    induction k generalizing x with
    | zero => exact hχ₁ x
    | succ k ih =>
      obtain ⟨x, rfl⟩ := v.surjective x
      rw [pow_succ', LinearEquiv.mul_apply, hεv, ← ih, hχ, hχ, RibbonDatum.bicharacter,
        RibbonDatum.bicharacter, ← map_nsmul, form_apply_apply D h.mem]
  have hl (x m) : χ x (orderOf q • m) = 0 :=
    congrArg Additive.ofMul <| (congrArg (D.qRoot ^ ·) (D.form_symm _ _)).trans
      (hD.bicharacter_nsmul_left hGq.isFrobeniusOrder m (2 • x))
  let μ₀ := a • ∑ k ∈ Finset.range N, (v ^ k) x₁
  have hμ₀ : v μ₀ = μ₀ := by
    have h : v (∑ k ∈ Finset.range N, (v ^ k) x₁) + x₁ = ∑ k ∈ Finset.range N, (v ^ k) x₁ + x₁ := by
      calc
        _ = ∑ k ∈ Finset.range (N + 1), (v ^ k) x₁ := by
          rw [Finset.sum_range_succ', map_sum]
          simp [pow_succ']
        _ = _ := by rw [Finset.sum_range_succ, hvN, LinearEquiv.coe_one, id]
    rw [map_zsmul, add_right_cancel h]
  have hχ₀ (x) : χ x μ₀ = .ofMul (ε (.ofAdd x)) := by
    have h : orderOf q • Additive.ofMul (ε (.ofAdd x)) = 0 := congrArg Additive.ofMul (hε _)
    rw [map_zsmul, map_sum, Finset.sum_congr rfl fun k _ => hvk k x, Finset.sum_const,
      Finset.card_range, ← natCast_zsmul, smul_smul, eq_sub_of_add_eq hab, sub_smul, one_smul,
      mul_smul, natCast_zsmul, h, smul_zero, sub_zero]
  let n := ∑ i, (G.coroot i μ₀).natAbs
  refine ⟨μ₀ + orderOf q • n • y, ?_, fun i => ?_, fun x => ?_⟩
  · rw [map_add, map_nsmul, map_nsmul, hμ₀, hy]
  · rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    rcases (hy0 i).eq_or_lt with hi | hi
    · rw [← hi, hy' i hi.symm _ hμ₀, mul_zero, mul_zero, add_zero]
    · have h₁ : (G.coroot i μ₀).natAbs ≤ n := Finset.single_le_sum
        (f := fun i => (G.coroot i μ₀).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h₂ : (n : ℤ) ≤ orderOf q * (n * G.coroot i y) := by
        rw [mul_left_comm]
        exact le_mul_of_one_le_right (Nat.cast_nonneg n) <|
          one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hq.pos) hi
      omega
  · refine Additive.ofMul.injective ?_
    rw [← hχ, map_add, hl, add_zero, hχ₀]

end StatementNotions.GenusOne
