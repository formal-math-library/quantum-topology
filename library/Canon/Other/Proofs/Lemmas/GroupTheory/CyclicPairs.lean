import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairs in one cyclic subgroup

In a torsion-free group in which two elements that do not commute generate a free group, like
the fundamental group of an oriented surface, a pair `a`, `b` which lies in no cyclic subgroup
generates strictly more than the pair `a * b⁻¹`, `b * b`, which lies in no cyclic subgroup either.

## Main results

* `Canon.exists_zpowers_of_mem_zpowers`: elements related to one element other than `1` lie in one
  cyclic subgroup;
* `Canon.not_mem_closure_descent`, `Canon.not_inCyclic_descent`.
-/

namespace Canon

variable {G : Type*} [Group G]

/-- The two elements lie in one cyclic subgroup. -/
def InCyclic (a b : G) : Prop := ∃ c : G, a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c

/-- Two elements that do not commute generate a free group on them. -/
def NoncommutingPairsFree (G : Type*) [Group G] : Prop :=
  ∀ a b : G, ¬Commute a b → Function.Injective (FreeGroup.lift ![a, b])

lemma InCyclic.symm {a b : G} (h : InCyclic a b) : InCyclic b a :=
  h.imp fun _ h => h.symm

variable [IsMulTorsionFree G]

/-- Commuting elements with a common non-trivial power lie in one cyclic subgroup. -/
lemma inCyclic_of_zpow_eq {a b : G} (hab : Commute a b) {m n : ℤ} (hm : m ≠ 0)
    (h : a ^ m = b ^ n) : InCyclic a b := by
  obtain ⟨d, m', n', hd, hcop, rfl, rfl⟩ :
      ∃ (d m' n' : ℤ), d ≠ 0 ∧ IsCoprime m' n' ∧ m = m' * d ∧ n = n' * d := by
    have hg : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n hm
    obtain ⟨m', n', hcop, e₁, e₂⟩ := Int.exists_gcd_one hg
    exact ⟨_, m', n', Int.natCast_ne_zero.2 hg.ne', Int.isCoprime_iff_gcd_eq_one.2 hcop, e₁, e₂⟩
  rw [zpow_mul, zpow_mul] at h
  have h' : a ^ m' = b ^ n' := zpow_left_injective hd h
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨a ^ y * b ^ x, ⟨n', ?_⟩, ⟨m', ?_⟩⟩
  · show (a ^ y * b ^ x) ^ n' = a
    rw [(hab.zpow_zpow y x).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm x n', zpow_mul b n' x, ← h',
      ← zpow_mul, ← zpow_add]
    rw [show y * n' + m' * x = 1 by linear_combination hxy, zpow_one]
  · show (a ^ y * b ^ x) ^ m' = b
    rw [(hab.zpow_zpow y x).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm y m', zpow_mul a m' y, h',
      ← zpow_mul, ← zpow_add]
    rw [show n' * y + x * m' = 1 by linear_combination hxy, zpow_one]

/-- Two elements which each lie in a cyclic subgroup with `g ≠ 1` lie in one with it. -/
theorem exists_zpowers_of_mem_zpowers {a b g : G} (hg : g ≠ 1) (ha : InCyclic a g)
    (hb : InCyclic b g) :
    ∃ c, a ∈ Subgroup.zpowers c ∧ b ∈ Subgroup.zpowers c ∧ g ∈ Subgroup.zpowers c := by
  obtain ⟨p, ⟨i, rfl⟩, ⟨k, hk⟩⟩ := ha
  obtain ⟨q, ⟨j, rfl⟩, ⟨l, hl⟩⟩ := hb
  simp only at hk hl
  have hk0 : k ≠ 0 := by rintro rfl; exact hg (by simpa using hk.symm)
  have hl0 : l ≠ 0 := by rintro rfl; exact hg (by simpa using hl.symm)
  -- the two roots commute, as roots are unique
  have hpq : Commute p q := by
    have h₁ : Commute p (q ^ l) := by rw [hl, ← hk]; exact Commute.self_zpow p k
    have h₂ : (p * q * p⁻¹) ^ l = q ^ l := by
      rw [conj_zpow, h₁.eq, mul_assoc, mul_inv_cancel, mul_one]
    exact mul_inv_eq_iff_eq_mul.1 (zpow_left_injective hl0 h₂)
  obtain ⟨c, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := inCyclic_of_zpow_eq hpq hk0 (hk.trans hl.symm)
  refine ⟨c, ⟨u * i, ?_⟩, ⟨v * j, ?_⟩, ⟨u * k, ?_⟩⟩ <;> simp only [zpow_mul]
  exact hk

/-- A pair in no cyclic subgroup is the image of a pair of basis elements under an injective
homomorphism of a group which has a character taking the value `1` on both. -/
lemma exists_model {a b : G} (hG : NoncommutingPairsFree G) (h : ¬InCyclic a b) :
    ∃ (F : Type) (_ : Group F) (f : F →* G) (A B : F) (χ : F →* Multiplicative (ZMod 2)),
      Function.Injective f ∧ f A = a ∧ f B = b ∧
        χ A = Multiplicative.ofAdd 1 ∧ χ B = Multiplicative.ofAdd 1 := by
  by_cases hab : Commute a b
  · let f : Multiplicative (ℤ × ℤ) →* G :=
      { toFun := fun x => a ^ x.toAdd.1 * b ^ x.toAdd.2
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
          exact ((hab.zpow_zpow y.toAdd.1 x.toAdd.2).mul_mul_mul_comm _ _) }
    refine ⟨_, inferInstance, f, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
      AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod 2)).coprod (Int.castAddHom (ZMod 2))),
      (injective_iff_map_eq_one f).2 fun x hx => ?_, by simp [f], by simp [f], by simp, by simp⟩
    have hx' : a ^ x.toAdd.1 = b ^ (-x.toAdd.2) := by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hx
    have h1 : x.toAdd.1 = 0 := by_contra fun hne => h (inCyclic_of_zpow_eq hab hne hx')
    have h2 : x.toAdd.2 = 0 := by
      by_contra hne
      refine h (inCyclic_of_zpow_eq hab.symm (n := 0) (neg_ne_zero.2 hne) ?_).symm
      rw [← hx', h1]
    exact Prod.ext h1 h2
  · exact ⟨_, inferInstance, FreeGroup.lift ![a, b], FreeGroup.of 0, FreeGroup.of 1,
      FreeGroup.lift fun _ => Multiplicative.ofAdd 1, hG a b hab, by simp, by simp, by simp,
      by simp⟩

/-- The pair `a * b⁻¹`, `b * b` generates less than `a`, `b`. -/
theorem not_mem_closure_descent {a b : G} (hG : NoncommutingPairsFree G) (h : ¬InCyclic a b) :
    a ∉ Subgroup.closure {a * b⁻¹, b * b} := by
  obtain ⟨F, _, f, A, B, χ, hf, rfl, rfl, hA, hB⟩ := exists_model hG h
  intro hmem
  rw [show ({f A * (f B)⁻¹, f B * f B} : Set G) = f '' {A * B⁻¹, B * B} by
    simp [Set.image_insert_eq], ← MonoidHom.map_closure] at hmem
  obtain ⟨x, hx, hxA⟩ := hmem
  obtain rfl := hf hxA
  have hker : Subgroup.closure {x * B⁻¹, B * B} ≤ χ.ker := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · simp [MonoidHom.mem_ker, hA, hB]
    · simp [MonoidHom.mem_ker, hB]; decide
  have := hker hx
  rw [MonoidHom.mem_ker, hA] at this
  exact absurd this (by decide)

/-- The pair `a * b⁻¹`, `b * b` lies in no cyclic subgroup if `a`, `b` does not. -/
theorem not_inCyclic_descent {a b : G} (h : ¬InCyclic a b) :
    ¬InCyclic (a * b⁻¹) (b * b) := by
  intro hc
  refine h ?_
  by_cases hb : b = 1
  · exact ⟨a, Subgroup.mem_zpowers a, hb ▸ one_mem _⟩
  have hbb : b * b ≠ 1 := fun e => hb
    (pow_left_injective two_ne_zero (show b ^ 2 = (1 : G) ^ 2 by rw [pow_two, one_pow, e]))
  obtain ⟨c, hc1, hc2, -⟩ := exists_zpowers_of_mem_zpowers hbb hc
    ⟨b, Subgroup.mem_zpowers b, mul_mem (Subgroup.mem_zpowers b) (Subgroup.mem_zpowers b)⟩
  exact ⟨c, by simpa using mul_mem hc1 hc2, hc2⟩

end Canon
