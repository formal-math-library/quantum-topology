/-
The twisted homology of a complex of free modules over the group ring of a group of order two
whose homology is that of the three-sphere.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The sign twist of a complex with an involution and the homology of the three-sphere

Let `a` and `b` be elements of a commutative ring `R` with `a + b = 2` and `a * b = 0`: for
`R = ℤ[σ] / (σ² - 1)` they are `1 + σ` and `1 - σ`.  Let `C` be a complex of `R`-modules which
vanishes above some degree, on which the kernel of each of `a` and `b` is the image of the other
(as on free modules), on whose cokernel of `∂₁` the element `b` is zero, and whose homology is
infinite cyclic in the degrees `0` and `3` and zero in the other ones.  These are the properties
of the cellular complex of a free involution of the three-sphere.

The complex `C / a C`, the twist of `C` by `σ ↦ -1`, then has the homology `ℤ / 2`, `0`, `ℤ / 2`
in the degrees `0`, `1`, `2` and none in the degrees at least `3`, and the classes and the
relations are given by chains of `C`.

## Main results

* `Torsion.exists_twisted_generators_of_involution`: generators and relations of the homology of
  `C / a C`.
-/

open CategoryTheory

namespace Torsion

variable {R : Type*} [CommRing R] {C : ChainComplex (ModuleCat R) ℕ}

/-- Every chain of degree `n + 1` whose boundary is divisible by `r` is a boundary plus a
multiple of `r`: the complex `C / r C` has no homology in degree `n + 1`. -/
def ExactModulo (C : ChainComplex (ModuleCat R) ℕ) (r : R) (n : ℕ) : Prop :=
  ∀ (x : C.X (n + 1)) (y : C.X n), (C.d (n + 1) n).hom x = r • y →
    ∃ (w : C.X (n + 2)) (u : C.X (n + 1)), x = (C.d (n + 2) (n + 1)).hom w + r • u

/-- The boundary of a boundary is zero, on chains. -/
theorem d_d_apply (C : ChainComplex (ModuleCat R) ℕ) (n : ℕ) (x : C.X (n + 2)) :
    (C.d (n + 1) n).hom ((C.d (n + 2) (n + 1)).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
  rfl

variable {a b : R}

/-- Exactness modulo `b` in degree `n + 1` gives exactness modulo `a` in degree `n + 2`, if
every cycle of degree `n + 2` is a boundary. -/
theorem ExactModulo.succ {n : ℕ} (hab : a * b = 0)
    (hker : ∀ y : C.X n, a • y = 0 → ∃ u, y = b • u)
    (hex : ∀ z : C.X (n + 2), (C.d (n + 2) (n + 1)).hom z = 0 →
      ∃ w, (C.d (n + 3) (n + 2)).hom w = z)
    (h : ExactModulo C b n) : ExactModulo C a (n + 1) := by
  intro x y hxy
  obtain ⟨t, ht⟩ := hker ((C.d (n + 1) n).hom y) (by rw [← map_smul, ← hxy, d_d_apply])
  obtain ⟨w, u, rfl⟩ := h y t ht
  obtain ⟨v, hv⟩ := hex (x - a • w) (by
    rw [map_sub, map_smul, hxy, smul_add, smul_smul, hab, zero_smul, add_zero, sub_self])
  exact ⟨v, w, by rw [hv, sub_add_cancel]⟩

/-- Exactness modulo `b` in degree `n + 2` gives exactness modulo `a` in degree `n + 1`, if
every cycle of degree `n + 1` is a boundary. -/
theorem ExactModulo.pred {n : ℕ} (hba : b * a = 0)
    (hker : ∀ y : C.X (n + 1), b • y = 0 → ∃ u, y = a • u)
    (hex : ∀ z : C.X (n + 1), (C.d (n + 1) n).hom z = 0 →
      ∃ w, (C.d (n + 2) (n + 1)).hom w = z)
    (h : ExactModulo C b (n + 1)) : ExactModulo C a n := by
  intro x y hxy
  obtain ⟨w, hw⟩ := hex (b • x) (by rw [map_smul, hxy, smul_smul, hba, zero_smul])
  obtain ⟨v, u, rfl⟩ := h w x hw
  obtain ⟨r, hr⟩ := hker (x - (C.d (n + 2) (n + 1)).hom u) (by
    rw [smul_sub, ← hw, map_add, d_d_apply, zero_add, map_smul, sub_self])
  exact ⟨u, r, by rw [← hr, add_sub_cancel]⟩

/-- **Generators and relations of the twisted homology.**  For a complex `C` with an involution
and the homology of the three-sphere as in the introduction, there are a generator `c₀` of `H₀`
and chains `w₁`, `w₂`, `w₃` with `∂w₁ = b c₀`, `∂w₂ = a w₁` and `∂w₃ = b w₂` such that, modulo
`a`, the class of `c₀` generates the homology in degree `0` and that of `w₂` in degree `2`, each
of order two, and there is no homology in the other degrees. -/
theorem exists_twisted_generators_of_involution (hadd : a + b = 2) (hab : a * b = 0)
    (hkera : ∀ n (x : C.X n), a • x = 0 → ∃ u, x = b • u)
    (hkerb : ∀ n (x : C.X n), b • x = 0 → ∃ u, x = a • u)
    {m : ℕ} (hm : ∀ n, m < n → Subsingleton (C.X n))
    (hb0 : ∀ y : C.X 0, ∃ w, (C.d 1 0).hom w = b • y)
    (hex : ∀ n, n + 1 ≠ 3 → ∀ z : C.X (n + 1), (C.d (n + 1) n).hom z = 0 →
      ∃ w, (C.d (n + 2) (n + 1)).hom w = z)
    (h0 : ∃ c : C.X 0, (∀ y, ∃ (k : ℤ) (w : C.X 1), y = (k : R) • c + (C.d 1 0).hom w) ∧
      ∀ (k : ℤ) (w : C.X 1), (k : R) • c = (C.d 1 0).hom w → k = 0)
    (h3 : ∃ c : C.X 3, (C.d 3 2).hom c = 0 ∧
      (∀ z, (C.d 3 2).hom z = 0 →
        ∃ (k : ℤ) (w : C.X 4), z = (k : R) • c + (C.d 4 3).hom w) ∧
      ∀ (k : ℤ) (w : C.X 4), (k : R) • c = (C.d 4 3).hom w → k = 0) :
    ∃ (c₀ : C.X 0) (w₁ : C.X 1) (w₂ : C.X 2) (w₃ : C.X 3),
      (C.d 1 0).hom w₁ = b • c₀ ∧ (C.d 2 1).hom w₂ = a • w₁ ∧ (C.d 3 2).hom w₃ = b • w₂ ∧
      (∀ x : C.X 0, ∃ (k : ℤ) (w : C.X 1), x = (k : R) • c₀ + (C.d 1 0).hom w) ∧
      (∀ (k : ℤ) (w : C.X 1) (u : C.X 0),
        (k : R) • c₀ = (C.d 1 0).hom w + a • u → Even k) ∧
      ExactModulo C a 0 ∧
      (∀ (x : C.X 2) (y : C.X 1), (C.d 2 1).hom x = a • y →
        ∃ (k : ℤ) (w : C.X 3) (u : C.X 2), x = (k : R) • w₂ + (C.d 3 2).hom w + a • u) ∧
      (∀ (k : ℤ) (w : C.X 3) (u : C.X 2),
        (k : R) • w₂ = (C.d 3 2).hom w + a • u → Even k) ∧
      ∀ n, 2 ≤ n → ExactModulo C a n := by
  obtain ⟨c₀, hgen₀, hind₀⟩ := h0
  obtain ⟨c₃, hc₃, hgen₃, hind₃⟩ := h3
  have hba : b * a = 0 := by rw [mul_comm, hab]
  have ha : ∀ {n : ℕ} (x : C.X n), a • x = (2 : R) • x - b • x := fun x => by
    rw [eq_sub_iff_add_eq, ← add_smul, hadd]
  -- the relation in degree `0`
  have heven₀ : ∀ (k : ℤ) (w : C.X 1) (u : C.X 0),
      (k : R) • c₀ = (C.d 1 0).hom w + a • u → Even k := by
    intro k w u h
    obtain ⟨l, r, rfl⟩ := hgen₀ u
    obtain ⟨w', hw'⟩ := hb0 c₀
    have hz : ((k - 2 * l : ℤ) : R) • c₀ =
        (C.d 1 0).hom (w + a • r - (l : R) • w') := by
      rw [map_sub, map_add, map_smul, map_smul, hw', Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        sub_smul, h, smul_add, smul_comm a (l : R), ha c₀]
      module
    exact ⟨l, by linear_combination hind₀ _ _ hz⟩
  -- no homology modulo `a` in degree `1`
  have hA0 : ExactModulo C a 0 := by
    intro x y hxy
    obtain ⟨k, w, rfl⟩ := hgen₀ y
    obtain ⟨w', hw'⟩ := hb0 c₀
    have hz : ((2 * k : ℤ) : R) • c₀ =
        (C.d 1 0).hom (x - a • w + (k : R) • w') := by
      rw [map_add, map_sub, map_smul, map_smul, hw', hxy, smul_add, smul_comm a (k : R), ha c₀,
        Int.cast_mul, Int.cast_ofNat]
      module
    have hk : k = 0 := by have := hind₀ _ _ hz; omega
    subst hk
    obtain ⟨v, hv⟩ := hex 0 (by omega) (x - a • w) (by
      rw [map_sub, map_smul, hxy, Int.cast_zero, zero_smul, zero_add, sub_self])
    exact ⟨v, w, by rw [hv, sub_add_cancel]⟩
  have hB1 : ExactModulo C b 1 := hA0.succ hba (hkerb 0) (hex 1 (by omega))
  -- the chains
  obtain ⟨w₁, hw₁⟩ := hb0 c₀
  obtain ⟨w₂, hw₂⟩ := hex 0 (by omega) (a • w₁) (by rw [map_smul, hw₁, smul_smul, hab, zero_smul])
  obtain ⟨w₃, hw₃⟩ := hex 1 (by omega) (b • w₂) (by rw [map_smul, hw₂, smul_smul, hba, zero_smul])
  -- the high degrees
  have hhigh : ∀ j n, 3 ≤ n → m ≤ n + j → ExactModulo C a n ∧ ExactModulo C b n := by
    intro j
    induction j with
    | zero =>
      intro n _ hn
      have := hm (n + 1) (by omega)
      exact ⟨fun x _ _ => ⟨0, 0, Subsingleton.elim _ _⟩, fun x _ _ => ⟨0, 0, Subsingleton.elim _ _⟩⟩
    | succ j ih =>
      intro n h3n hn
      obtain ⟨hA, hB⟩ := ih (n + 1) (by omega) (by omega)
      exact ⟨hB.pred hba (hkerb _) (hex n (by omega)), hA.pred hab (hkera _) (hex n (by omega))⟩
  obtain ⟨hA3, hB3⟩ := hhigh m 3 le_rfl (by omega)
  -- a chain of degree `3` whose boundary is divisible by `a` is a cycle modulo `a`
  have hstep : ∀ (x : C.X 3) (y : C.X 2), (C.d 3 2).hom x = a • y →
      ∃ (z u : C.X 3), (C.d 3 2).hom z = 0 ∧ x = z + a • u := by
    intro x y hxy
    obtain ⟨t, ht⟩ := hkera 1 ((C.d 2 1).hom y) (by rw [← map_smul, ← hxy, d_d_apply])
    obtain ⟨w, u, rfl⟩ := hB1 y t ht
    refine ⟨x - a • w, w, ?_, (sub_add_cancel _ _).symm⟩
    rw [map_sub, map_smul, hxy, smul_add, smul_smul a b, hab, zero_smul, add_zero, sub_self]
  -- the generator of `H₃` is a boundary modulo `a`
  have hc₃' : ∃ (w : C.X 4) (u : C.X 3), c₃ = (C.d 4 3).hom w + a • u := by
    obtain ⟨l, v, hl⟩ := hgen₃ (b • c₃) (by rw [map_smul, hc₃, smul_zero])
    have hl2 : l * (l - 2) = 0 := by
      have hbb : b * b = 2 * b := by linear_combination b * hadd - hab
      have h2 : b • b • c₃ = (2 : R) • b • c₃ := by rw [smul_smul, hbb, ← smul_smul]
      rw [hl, smul_add, smul_comm b (l : R), hl] at h2
      refine hind₃ _ ((2 : R) • v - b • v - (l : R) • v) ?_
      rw [map_sub, map_sub, map_smul, map_smul, map_smul, Int.cast_mul, Int.cast_sub,
        Int.cast_ofNat]
      linear_combination (norm := module) h2
    rcases mul_eq_zero.1 hl2 with rfl | hl2'
    · -- the involution fixes `c₃`
      rw [Int.cast_zero, zero_smul, zero_add] at hl
      obtain ⟨w, u, rfl⟩ := hB3 v c₃ hl.symm
      obtain ⟨r, hr⟩ := hkerb 3 (c₃ - (C.d 4 3).hom u) (by
        rw [smul_sub, hl, map_add, d_d_apply, zero_add, map_smul, sub_self])
      exact ⟨u, r, by rw [← hr, add_sub_cancel]⟩
    · -- the involution cannot reverse `c₃`
      obtain rfl : l = 2 := by omega
      rw [Int.cast_ofNat] at hl
      obtain ⟨w, u, rfl⟩ := hA3 v (-c₃) (by
        rw [smul_neg, ha c₃, hl]
        module)
      rw [map_add, d_d_apply, zero_add, map_smul] at hl
      obtain ⟨r, hr⟩ := hkera 3 (c₃ + (C.d 4 3).hom u) (by
        rw [smul_add, ha c₃, hl]
        module)
      obtain ⟨t, ht⟩ := hkerb 2 ((C.d 3 2).hom r) (by
        rw [← map_smul, ← hr, map_add, hc₃, d_d_apply, zero_add])
      obtain ⟨z, q, hz, rfl⟩ := hstep r t ht
      obtain ⟨j, v', rfl⟩ := hgen₃ z hz
      rw [smul_add, smul_smul b a, hba, zero_smul, add_zero, smul_add, smul_comm b (j : R),
        hl] at hr
      have h1 := hind₃ (1 - 2 * j) ((j : R) • a • u + b • v' - u) (by
        rw [map_sub, map_add, map_smul, map_smul, map_smul, Int.cast_sub, Int.cast_one,
          Int.cast_mul, Int.cast_ofNat]
        linear_combination (norm := module) hr)
      omega
  -- the relation in degree `2`
  have heven₂ : ∀ (k : ℤ) (w : C.X 3) (u : C.X 2),
      (k : R) • w₂ = (C.d 3 2).hom w + a • u → Even k := by
    intro k w u h
    have h1 := congrArg (C.d 2 1).hom h
    rw [map_smul, hw₂, map_add, d_d_apply, zero_add, map_smul, smul_comm (k : R) a] at h1
    obtain ⟨r, hr⟩ := hkera 1 ((k : R) • w₁ - (C.d 2 1).hom u) (by
      rw [smul_sub, h1, sub_self])
    have h2 := congrArg (C.d 1 0).hom hr
    rw [map_sub, map_smul, hw₁, d_d_apply, sub_zero, map_smul, smul_comm (k : R) b] at h2
    obtain ⟨t, ht⟩ := hkerb 0 ((k : R) • c₀ - (C.d 1 0).hom r) (by
      rw [smul_sub, h2, sub_self])
    exact heven₀ k r t (by rw [← ht, add_sub_cancel])
  refine ⟨c₀, w₁, w₂, w₃, hw₁, hw₂, hw₃, hgen₀, heven₀, hA0, ?_, heven₂, ?_⟩
  · -- the generator in degree `2`
    intro x y hxy
    obtain ⟨t, ht⟩ := hkera 0 ((C.d 1 0).hom y) (by rw [← map_smul, ← hxy, d_d_apply])
    obtain ⟨k, r, rfl⟩ := hgen₀ t
    have hy : (C.d 1 0).hom (y - b • r - (k : R) • w₁) = 0 := by
      rw [map_sub, map_sub, map_smul, map_smul, hw₁, ht]
      module
    obtain ⟨q, hq⟩ := hex 0 (by omega) _ hy
    obtain ⟨v, hv⟩ := hex 1 (by omega) (x - (k : R) • w₂ - a • q) (by
      rw [map_sub, map_sub, map_smul, map_smul, hw₂, hxy, hq]
      have h0 : a • b • r = 0 := by rw [smul_smul, hab, zero_smul]
      linear_combination (norm := module) h0)
    exact ⟨k, v, q, by rw [hv]; module⟩
  · intro n hn
    rcases hn.eq_or_lt with rfl | h3n
    · intro x y hxy
      obtain ⟨z, u, hz, rfl⟩ := hstep x y hxy
      obtain ⟨k, v, rfl⟩ := hgen₃ z hz
      obtain ⟨w, r, hc⟩ := hc₃'
      exact ⟨(k : R) • w + v, (k : R) • r + u, by rw [hc, map_add, map_smul]; module⟩
    · exact (hhigh m n h3n (by omega)).1

end Torsion
