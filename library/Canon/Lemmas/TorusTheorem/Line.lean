/-
A torsion-free group that is virtually free abelian of rank two has a central line.
-/
import Canon.Lemmas.TorusTheorem.Frame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The line fixed by a torsion-free virtually abelian group of rank two

Let a torsion-free group `S` contain a free abelian subgroup `A` of rank two with finite index.
Conjugation gives each element of `S` a rational matrix of finite order on the coordinates of
`A`, and the matrix fixes a nonzero vector, a power of the element. So a matrix of determinant
one is the identity, all others are one and the same reflection, and some nonzero element of `A`
commutes with all of `S`.

## Main results

* `TorusTheorem.exists_conj_eq_or_eq_inv_of_relIndex`
-/

open Matrix

namespace TorusTheorem

variable {G : Type*} [Group G]

/-- A rational matrix of size two and finite order that fixes a nonzero vector is the identity
when its determinant is one. -/
theorem matrix_eq_one_of_fixed {M : Matrix (Fin 2) (Fin 2) ℚ} {v : Fin 2 → ℚ} (hv : v ≠ 0)
    (hMv : M *ᵥ v = v) (hdet : M.det = 1) {n : ℕ} (hn : n ≠ 0) (hM : M ^ n = 1) : M = 1 := by
  have hker : (M - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, hMv, one_mulVec, sub_self]⟩
  rw [det_fin_two] at hdet hker
  simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero] at hker
  have htr : M 0 0 + M 1 1 = 2 := by linear_combination hdet - hker
  have hsq : (M - 1) * (M - 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · linear_combination (M 0 0 - 1) * htr - hker
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination (M 1 1 - 1) * htr - hker
  have hpow : ∀ k : ℕ, M ^ k = 1 + (k : ℚ) • (M - 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc M ^ (k + 1) = M ^ k * (1 + (M - 1)) := by rw [pow_succ]; simp
        _ = 1 + (k : ℚ) • (M - 1) + (M - 1) := by
          rw [ih, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hsq, smul_zero, add_zero]
        _ = _ := by push_cast; rw [add_smul, one_smul, add_assoc]
  have h := hpow n
  rw [hM, left_eq_add, smul_eq_zero, sub_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.2 hn)

/-- A torsion-free group with a framed subgroup of finite index has an element of infinite order
that is carried to itself or its inverse by every element. -/
theorem exists_conj_eq_or_eq_inv_of_relIndex {A S : Subgroup G}
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (F : Frame A) (hAS : A ≤ S)
    (hi : A.relIndex S ≠ 0) :
    ∃ c : G, ¬ IsOfFinOrder c ∧ ∀ g ∈ S, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  have : (A.subgroupOf S).FiniteIndex := ⟨hi⟩
  set K := (A.subgroupOf S).normalCore
  set n := K.index with hn
  have hn0 : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hpowK : ∀ g : S, g ^ n ∈ K := fun g => K.pow_index_mem g
  have hKA : ∀ y : S, y ∈ K → (y : G) ∈ A := fun y hy =>
    (A.subgroupOf S).normalCore_le hy
  have hpowA : ∀ g : S, (g : G) ^ n ∈ A := fun g => hKA _ (hpowK g)
  -- conjugates of `n`-th powers of `A` lie in `A`
  have hconj : ∀ (g : S) (x : G), x ∈ A → (g : G) * x ^ n * (g : G)⁻¹ ∈ A := fun g x hx =>
    hKA _ (Subgroup.normalCore_normal _ |>.conj_mem _ (hpowK ⟨x, hAS hx⟩) g)
  choose pa qa hpa using fun g : S => F.exists_elt (hconj g _ F.a_mem)
  choose pb qb hpb using fun g : S => F.exists_elt (hconj g _ F.b_mem)
  let M : S → Matrix (Fin 2) (Fin 2) ℚ := fun g =>
    !![(pa g : ℚ) / n, pb g / n; qa g / n, qb g / n]
  -- the matrix gives the coordinates of the conjugates that lie in `A`
  have hM : ∀ (g : S) (i j i' j' : ℤ), (g : G) * F.elt i j * (g : G)⁻¹ = F.elt i' j' →
      M g *ᵥ ![(i : ℚ), j] = ![(i' : ℚ), j'] := fun g i j i' j' h => by
    have e : F.elt (i' * n) (j' * n) = F.elt (pa g * i + pb g * j) (qa g * i + qb g * j) := by
      rw [← F.elt_zpow, ← h, conj_zpow, F.elt_zpow, mul_comm i, mul_comm j, ← F.elt_mul,
        ← F.elt_zpow (pa g), ← F.elt_zpow (pb g), ← hpa g, ← hpb g, conj_zpow, conj_zpow,
        conj_mul]
      congr 2
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, Frame.elt]
    obtain ⟨e₁, e₂⟩ := F.elt_injective e
    have e₁' : ((pa g : ℚ) * i + pb g * j) = i' * n := by exact_mod_cast e₁.symm
    have e₂' : ((qa g : ℚ) * i + qb g * j) = j' * n := by exact_mod_cast e₂.symm
    ext k
    fin_cases k <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> linarith
  have ha : F.a ^ n = F.elt n 0 := by rw [← F.a_zpow, zpow_natCast]
  have hb : F.b ^ n = F.elt 0 n := by rw [← F.b_zpow, zpow_natCast]
  -- a matrix is determined by two vectors
  have hext : ∀ P Q : Matrix (Fin 2) (Fin 2) ℚ, P *ᵥ ![(n : ℚ), 0] = Q *ᵥ ![(n : ℚ), 0] →
      P *ᵥ ![0, (n : ℚ)] = Q *ᵥ ![0, (n : ℚ)] → P = Q := fun P Q h₀ h₁ => by
    ext i j
    have h₀' := congrFun h₀ i
    have h₁' := congrFun h₁ i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hn0] at h₀' h₁'
    fin_cases j <;> assumption
  have hMA : ∀ g : S, (∀ x ∈ A, Commute (g : G) x) → M g = 1 := fun g hg => by
    have key : ∀ i j : ℤ, M g *ᵥ ![(i : ℚ), j] = ![(i : ℚ), j] := fun i j => hM g i j i j (by
      rw [(hg _ (F.elt_mem i j)).eq, mul_inv_cancel_right])
    exact hext _ _ (by simpa using key n 0) (by simpa using key 0 n)
  let φ : S →* Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := M
      map_one' := hMA 1 fun x _ => Commute.one_left x
      map_mul' := fun g h => by
        have key : ∀ i j : ℤ, (h : G) * F.elt i j * (h : G)⁻¹ ∈ A →
            (∀ i' j', (h : G) * F.elt i j * (h : G)⁻¹ = F.elt i' j' →
              (g : G) * F.elt i' j' * (g : G)⁻¹ ∈ A) →
            M (g * h) *ᵥ ![(i : ℚ), j] = (M g * M h) *ᵥ ![(i : ℚ), j] := fun i j hh hg => by
          obtain ⟨i', j', e⟩ := F.exists_elt hh
          obtain ⟨i'', j'', e'⟩ := F.exists_elt (hg i' j' e)
          rw [← mulVec_mulVec, hM h i j i' j' e, hM g i' j' i'' j'' e']
          refine hM (g * h) i j i'' j'' ?_
          rw [← e', ← e, Subgroup.coe_mul]
          group
        have hin : ∀ x ∈ A, ∀ i' j', (h : G) * x ^ n * (h : G)⁻¹ = F.elt i' j' →
            (g : G) * F.elt i' j' * (g : G)⁻¹ ∈ A := fun x hx i' j' e => by
          have := hconj (g * h) x hx
          rw [← e]
          simpa [mul_assoc] using this
        refine hext _ _ ?_ ?_
        · simpa using key n 0 (ha ▸ hconj h _ F.a_mem) (ha ▸ hin _ F.a_mem)
        · simpa using key 0 n (hb ▸ hconj h _ F.b_mem) (hb ▸ hin _ F.b_mem) }
  have hφn : ∀ g : S, φ g ^ n = 1 := fun g => by
    rw [← map_pow]
    exact hMA _ fun x hx => F.commute (by simpa using hpowA g) hx
  have hdet : ∀ g : S, (φ g).det = 1 ∨ (φ g).det = -1 := fun g => by
    refine (abs_eq zero_le_one).1 ((pow_eq_one_iff_of_nonneg (abs_nonneg _) hn0).1 ?_)
    rw [← abs_pow, ← det_pow, hφn, det_one, abs_one]
  -- each element fixes the power of itself
  have hfix : ∀ g : S, φ g ≠ 1 → ∃ i j : ℤ, (g : G) ^ n = F.elt i j ∧
      ![(i : ℚ), j] ≠ 0 ∧ φ g *ᵥ ![(i : ℚ), j] = ![(i : ℚ), j] := fun g hg => by
    obtain ⟨i, j, e⟩ := F.exists_elt (hpowA g)
    refine ⟨i, j, e, fun h0 => hg ?_, hM g i j i j ?_⟩
    · have h1 : i = 0 := by simpa using congrFun h0 0
      have h2 : j = 0 := by simpa using congrFun h0 1
      rw [h1, h2, F.elt_zero] at e
      have hg1 : (g : G) = 1 := by_contra fun hne => htf _ hne
        (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn0, e⟩)
      rw [show g = 1 from Subtype.ext hg1, map_one]
    · rw [← e, (Commute.self_pow (g : G) n).eq, mul_inv_cancel_right]
  have hone : ∀ g : S, (φ g).det = 1 → φ g = 1 := fun g hg => by
    by_contra hne
    obtain ⟨i, j, -, hv, hgv⟩ := hfix g hne
    exact hne (matrix_eq_one_of_fixed hv hgv hg hn0 (hφn g))
  -- a vector fixed by all matrices gives an element commuting with everything
  suffices key : ∃ c : S, ((c : G) ^ n ≠ 1) ∧ ∃ i j : ℤ, (c : G) ^ n = F.elt i j ∧
      ∀ g : S, φ g *ᵥ ![(i : ℚ), j] = ![(i : ℚ), j] by
    obtain ⟨c, hc, i, j, e, hall⟩ := key
    refine ⟨(c : G) ^ n, htf _ hc, fun g hg => .inl ?_⟩
    have hmem : g * (c : G) ^ n * g⁻¹ ∈ A :=
      hKA _ (Subgroup.normalCore_normal _ |>.conj_mem _ (hpowK c) ⟨g, hg⟩)
    obtain ⟨i', j', e'⟩ := F.exists_elt hmem
    have hv := (hM ⟨g, hg⟩ i j i' j' (e ▸ e')).symm.trans (hall ⟨g, hg⟩)
    have h1 : i' = i := by simpa using congrFun hv 0
    have h2 : j' = j := by simpa using congrFun hv 1
    rw [e', e, h1, h2]
  by_cases hall : ∀ g : S, (φ g).det = 1
  · have ha1 : F.a ^ n ≠ 1 := fun h => by
      rw [ha, ← F.elt_zero] at h
      exact hn0 (Int.ofNat_eq_zero.1 (F.elt_injective h).1)
    exact ⟨⟨F.a, hAS F.a_mem⟩, ha1, n, 0, ha, fun g => by rw [hone g (hall g), one_mulVec]⟩
  push Not at hall
  obtain ⟨g₀, hg₀⟩ := hall
  have hg₀' := (hdet g₀).resolve_left hg₀
  obtain ⟨i, j, e, hv, hfix₀⟩ := hfix g₀ fun h => hg₀ (by rw [h, det_one])
  refine ⟨g₀, fun h => hv ?_, i, j, e, fun g => ?_⟩
  · rw [e, ← F.elt_zero] at h
    obtain ⟨rfl, rfl⟩ := F.elt_injective h
    simp
  rcases hdet g with hg | hg
  · rw [hone g hg, one_mulVec]
  · have h := hone (g₀ * g) (by rw [map_mul, det_mul, hg₀', hg]; norm_num)
    rw [map_mul] at h
    conv_lhs => rw [← hfix₀]
    rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]

end TorusTheorem
