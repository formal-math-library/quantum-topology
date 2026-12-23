import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Abel

/-!
# Cycles of the total complex of a first-quadrant double complex

A cycle of the total complex of a first-quadrant double complex, times the product of numbers
`e q`, is a boundary when in the `q`-th row `e q` kills the homology in the first direction of the
homology in the second one. This replaces the spectral sequence of the double complex.

## Main definitions

* `Canon.DoubleChains`: the two anticommuting differentials of a double complex.
* `Canon.DoubleChains.total`: their sum.

## Main results

* `Canon.DoubleChains.exists_total_eq_smul`
-/

namespace Canon

universe u

/-- A first-quadrant double complex: two anticommuting differentials. -/
structure DoubleChains (A : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (A p q)] where
  /-- The differential lowering the first degree. -/
  d₁ : ∀ p q, A (p + 1) q →+ A p q
  /-- The differential lowering the second degree. -/
  d₂ : ∀ p q, A p (q + 1) →+ A p q
  d₁_d₁ : ∀ p q x, d₁ p q (d₁ (p + 1) q x) = 0
  d₂_d₂ : ∀ p q x, d₂ p q (d₂ p (q + 1) x) = 0
  anticomm : ∀ p q x, d₁ p q (d₂ (p + 1) q x) + d₂ p q (d₁ p (q + 1) x) = 0

namespace DoubleChains

variable {A : ℕ → ℕ → Type u} [∀ p q, AddCommGroup (A p q)] (c : DoubleChains A)

/-- The sum of the two differentials, on families of all bidegrees. -/
def total : (∀ p q, A p q) →+ ∀ p q, A p q where
  toFun x p q := c.d₁ p q (x (p + 1) q) + c.d₂ p q (x p (q + 1))
  map_zero' := by ext; simp
  map_add' x y := by
    ext
    simp only [Pi.add_apply, map_add]
    abel

theorem total_apply (x : ∀ p q, A p q) (p q : ℕ) :
    c.total x p q = c.d₁ p q (x (p + 1) q) + c.d₂ p q (x p (q + 1)) :=
  rfl

theorem total_total (x : ∀ p q, A p q) : c.total (c.total x) = 0 := by
  funext p q
  simp only [total_apply, map_add, c.d₁_d₁, c.d₂_d₂, zero_add, add_zero, Pi.zero_apply]
  exact c.anticomm p q _

/-- The exchange of the two directions. -/
def flip : DoubleChains fun p q ↦ A q p where
  d₁ p q := c.d₂ q p
  d₂ p q := c.d₁ q p
  d₁_d₁ p q := c.d₂_d₂ q p
  d₂_d₂ p q := c.d₁_d₁ q p
  anticomm p q x := by
    rw [add_comm]
    exact c.anticomm q p x

theorem flip_total (x : ∀ p q, A p q) (p q : ℕ) :
    c.flip.total (fun p q ↦ x q p) p q = c.total x q p :=
  add_comm _ _

/-- The double complex of subgroups which both differentials preserve. -/
def restrict (S : ∀ p q, AddSubgroup (A p q))
    (h₁ : ∀ p q, ∀ x ∈ S (p + 1) q, c.d₁ p q x ∈ S p q)
    (h₂ : ∀ p q, ∀ x ∈ S p (q + 1), c.d₂ p q x ∈ S p q) : DoubleChains fun p q ↦ ↥(S p q) where
  d₁ p q := ((c.d₁ p q).comp (S (p + 1) q).subtype).codRestrict (S p q) fun x ↦ h₁ p q x x.2
  d₂ p q := ((c.d₂ p q).comp (S p (q + 1)).subtype).codRestrict (S p q) fun x ↦ h₂ p q x x.2
  d₁_d₁ p q x := Subtype.ext (c.d₁_d₁ p q x)
  d₂_d₂ p q x := Subtype.ext (c.d₂_d₂ p q x)
  anticomm p q x := Subtype.ext (c.anticomm p q x)

/-- The cycles of the second differential. -/
def cycles₂ : ∀ p q, AddSubgroup (A p q)
  | _, 0 => ⊤
  | p, q + 1 => (c.d₂ p q).ker

/-- The elements with first differential a boundary of the second. -/
def relativeCycles : ∀ p q, AddSubgroup (A p q)
  | 0, _ => ⊤
  | p + 1, q => (c.d₂ p q).range.comap (c.d₁ p q)

/-- A cycle of the total complex of degree `n` vanishing below the row `k`, times the product of
the numbers `e q`, bounds a family vanishing below the row `k`, if in every row from `k` on `e q`
kills the homology in the first direction of the homology in the second one. -/
theorem exists_total_eq_smul (n k : ℕ) (e : ℕ → ℤ)
    (he : ∀ p q, p + q = n → k ≤ q → ∀ z : A p q, z ∈ c.cycles₂ p q → z ∈ c.relativeCycles p q →
      ∃ (w : A (p + 1) q) (v : A p (q + 1)),
        w ∈ c.cycles₂ (p + 1) q ∧ e q • z = c.d₁ p q w + c.d₂ p q v)
    (x : ∀ p q, A p q) (hdeg : ∀ p q, p + q ≠ n → x p q = 0) (hlow : ∀ p q, q < k → x p q = 0)
    (hx : c.total x = 0) :
    ∃ w : ∀ p q, A p q, (∀ p q, p + q ≠ n + 1 → w p q = 0) ∧ (∀ p q, q < k → w p q = 0) ∧
      c.total w = (∏ q ∈ Finset.Ico k (n + 1), e q) • x := by
  induction hd : n + 1 - k generalizing k x with
  | zero =>
    refine ⟨0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
    rw [show x = 0 from funext fun p ↦ funext fun q ↦ ?_, map_zero, smul_zero]
    by_cases hq : q < k
    · exact hlow p q hq
    · exact hdeg p q (by omega)
  | succ d ih =>
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ + k = n := ⟨n - k, by omega⟩
    have hz₂ : x p₀ k ∈ c.cycles₂ p₀ k := by
      cases k with
      | zero => trivial
      | succ k =>
        have h := congrFun (congrFun hx p₀) k
        rwa [total_apply, hlow (p₀ + 1) k k.lt_succ_self, map_zero, zero_add] at h
    have hz₁ : x p₀ k ∈ c.relativeCycles p₀ k := by
      cases p₀ with
      | zero => trivial
      | succ p =>
        refine ⟨-x p (k + 1), ?_⟩
        rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
        exact congrFun (congrFun hx p) k
    obtain ⟨w₀, v₀, hw₀, hwv⟩ := he p₀ k hp₀ le_rfl _ hz₂ hz₁
    let W : ∀ p q, A p q :=
      Pi.single (p₀ + 1) (Pi.single k w₀) + Pi.single p₀ (Pi.single (k + 1) v₀)
    have hW₁ : W (p₀ + 1) k = w₀ := by simp [W]
    have hW₂ : W p₀ (k + 1) = v₀ := by simp [W]
    have hW : ∀ p q, (p = p₀ + 1 ∧ q = k) ∨ (p = p₀ ∧ q = k + 1) ∨ W p q = 0 := fun p q ↦ by
      by_cases h₁ : p = p₀ + 1
      · by_cases h₁' : q = k
        · exact .inl ⟨h₁, h₁'⟩
        · subst h₁
          exact .inr (.inr (by simp [W, h₁']))
      · by_cases h₂ : p = p₀
        · by_cases h₂' : q = k + 1
          · exact .inr (.inl ⟨h₂, h₂'⟩)
          · subst h₂
            exact .inr (.inr (by simp [W, h₂']))
        · exact .inr (.inr (by simp [W, h₁, h₂]))
    have hWdeg : ∀ p q, p + q ≠ n + 1 → W p q = 0 := fun p q h ↦ by
      rcases hW p q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
      · omega
      · omega
      · exact h'
    have hWlow : ∀ p q, q < k → W p q = 0 := fun p q h ↦ by
      rcases hW p q with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h'
      · omega
      · omega
      · exact h'
    have hTlow : ∀ p q, q < k → c.total W p q = 0 := fun p q h ↦ by
      rw [total_apply, hWlow (p + 1) q h, map_zero, zero_add]
      rcases hW p (q + 1) with ⟨rfl, rfl⟩ | ⟨-, h'⟩ | h'
      · rw [hW₁]
        exact hw₀
      · omega
      · rw [h', map_zero]
    obtain ⟨w, hwdeg, hwlow, hw⟩ := ih (k + 1)
      (fun p q h h' ↦ he p q h (by omega)) (e k • x - c.total W)
      (fun p q h ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, hdeg p q h, smul_zero, zero_sub, neg_eq_zero,
          total_apply]
        rw [hWdeg (p + 1) q (by omega), hWdeg p (q + 1) (by omega), map_zero, map_zero, add_zero])
      (fun p q h ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
        · rw [hlow p q h, smul_zero, hTlow p q h, sub_zero]
        by_cases hp : p = p₀
        · subst hp
          rw [total_apply, hW₁, hW₂, hwv, sub_self]
        · rw [hdeg p q (by omega), total_apply, hWdeg (p + 1) q (by omega),
            hWdeg p (q + 1) (by omega), smul_zero, map_zero, map_zero, add_zero, sub_zero])
      (by rw [map_sub, map_zsmul, hx, total_total, smul_zero, sub_zero]) (by omega)
    refine ⟨w + (∏ q ∈ Finset.Ico (k + 1) (n + 1), e q) • W, fun p q h ↦ ?_, fun p q h ↦ ?_, ?_⟩
    · simp [hwdeg p q h, hWdeg p q h]
    · simp [hwlow p q (by omega), hWlow p q h]
    · rw [map_add, map_zsmul, hw, Finset.prod_eq_prod_Ico_succ_bot (by omega : k < n + 1),
        mul_comm, mul_smul, smul_sub]
      abel

end DoubleChains

end Canon
