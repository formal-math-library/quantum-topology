import Canon.LinearAlgebra.RootSystem.Chamber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace AntiDominantWeightWidening

open RootPairing

/-- The two units of `ℤ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
lemma units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `R × R → R` is a perfect pairing, for `R = ℚ × ℚ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
local instance prodMulIsPerfPair : (LinearMap.mul (ℚ × ℚ) (ℚ × ℚ)).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The roots `α_u = (2u, 2u)` of `prodA1`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
def prodRoot : ℤˣ ↪ ℚ × ℚ :=
  ⟨fun u => (2 * ((u : ℤ) : ℚ), 2 * ((u : ℤ) : ℚ)), fun u v h => by
    have h1 := congrArg Prod.fst h
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      first | rfl | norm_num at h1⟩

/-- The coroots `α^∨_u = (u, u)` of `prodA1`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
def prodCoroot : ℤˣ ↪ ℚ × ℚ :=
  ⟨fun u => (((u : ℤ) : ℚ), ((u : ℤ) : ℚ)), fun u v h => by
    have h1 := congrArg Prod.fst h
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      first | rfl | norm_num at h1⟩

/-- `prodRoot u = (2u, 2u)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
@[simp] lemma prodRoot_apply (u : ℤˣ) :
    prodRoot u = (2 * ((u : ℤ) : ℚ), 2 * ((u : ℤ) : ℚ)) := rfl

/-- `prodCoroot u = (u, u)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
@[simp] lemma prodCoroot_apply (u : ℤˣ) : prodCoroot u = (((u : ℤ) : ℚ), ((u : ℤ) : ℚ)) := rfl

/-- The root pairing of type `A₁` over the ring `ℚ × ℚ`, on `M = N = ℚ × ℚ` paired by
multiplication: roots `±(2, 2)`, coroots `±(1, 1)`; the reflection sends `u` to `-u`. It is the
product of two copies of `A₁` over `ℚ`, seen over the product ring.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
def prodA1 : RootPairing ℤˣ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := LinearMap.mul (ℚ × ℚ) (ℚ × ℚ)
  root := prodRoot
  coroot := prodCoroot
  root_coroot_two u := by
    rcases units_cases u with rfl | rfl <;> ext <;> norm_num
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      ext <;> norm_num
  reflectionPerm_coroot u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      ext <;> norm_num

/-- The root `α_u` of `prodA1` is `(2u, 2u)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
@[simp] lemma prodA1_root (u : ℤˣ) :
    prodA1.root u = (2 * ((u : ℤ) : ℚ), 2 * ((u : ℤ) : ℚ)) := rfl

/-- The coroot `α^∨_u` of `prodA1` is `(u, u)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
@[simp] lemma prodA1_coroot (u : ℤˣ) : prodA1.coroot u = (((u : ℤ) : ℚ), ((u : ℤ) : ℚ)) := rfl

/-- The pairing of `prodA1` is multiplication in `ℚ × ℚ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
@[simp] lemma prodA1_pairing (x y : ℚ × ℚ) : prodA1.toLinearMap x y = x * y := rfl

/-- The base `{α_1}` of `prodA1`. Linear independence of the one root `(2, 2)` holds because
`(2, 2)` is a unit of `ℚ × ℚ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.

Catalogue: rt-def-anti-dominant-weight. -/
def prodA1Base : prodA1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    refine LinearIndepOn.singleton' fun r hr => ?_
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    simp only [prodA1_root, Units.val_one, Int.cast_one, mul_one, smul_eq_mul, Prod.fst_mul,
      Prod.snd_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    ext
    · simp only [Prod.fst_zero]; linarith
    · simp only [Prod.snd_zero]; linarith
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    refine LinearIndepOn.singleton' fun r hr => ?_
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    simp only [prodA1_coroot, Units.val_one, Int.cast_one, smul_eq_mul, Prod.fst_mul,
      Prod.snd_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
    exact Prod.ext h1 h2
  root_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -prodA1.root (-1) = prodA1.root 1 := by ext <;> norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  coroot_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -prodA1.coroot (-1) = prodA1.coroot 1 := by ext <;> norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)

/-- The source's standing assumption fails at `prodA1`: its coefficient ring `ℚ × ℚ` is not a
field (`(1, 0) ≠ 0` has no inverse), whereas the source's weights live over the field `ℂ`.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.
Catalogue: rt-def-anti-dominant-weight. -/
theorem ratProd_not_isField : ¬ IsField (ℚ × ℚ) := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := ((1 : ℚ), (0 : ℚ)))
    (by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, false_and, not_false_eq_true])
  have h2 := congrArg Prod.snd hb
  simp only [Prod.snd_mul, zero_mul, Prod.snd_one, zero_ne_one] at h2

/-- In each factor `ℚ` the pairing of `λ = (1, 2)` with `α_1^∨ = (1, 1)` is a positive integer:
`1 = 0 + 1` in the first, `2 = 1 + 1` in the second.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.
Catalogue: rt-def-anti-dominant-weight. -/
theorem prodA1_pairing_one_two_coroot :
    (prodA1.toLinearMap ((1 : ℚ), (2 : ℚ)) (prodA1.coroot 1)).1 = ((0 + 1 : ℕ) : ℚ) ∧
      (prodA1.toLinearMap ((1 : ℚ), (2 : ℚ)) (prodA1.coroot 1)).2 = ((1 + 1 : ℕ) : ℚ) := by
  norm_num

/-- `RootPairing.Base.IsAntidominant` admits `prodA1` over the ring `ℚ × ℚ`, which is not a field
(`ratProd_not_isField`), and there the weight `λ = (1, 2)` is anti-dominant:
`⟨λ, α^∨⟩ = ±(1, 2)` is no `n + 1` of `ℕ`, cast into `ℚ × ℚ` as `(n + 1, n + 1)`. In each factor
the pairing is a positive integer (`prodA1_pairing_one_two_coroot`), so over a field, as in the
source, each factor's weight fails the test.
See more: frenkel-gaitsgory-local-geometric-langlands, §13.1, unnumbered.
Catalogue: rt-def-anti-dominant-weight. -/
theorem prodA1Base_isAntidominant_one_two :
    prodA1Base.IsAntidominant ((1 : ℚ), (2 : ℚ)) := by
  intro i _ n h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases units_cases i with rfl | rfl
  · norm_num at h1 h2
    subst h1
    norm_num at h2
  · norm_num at h1 h2
    linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

end AntiDominantWeightWidening
