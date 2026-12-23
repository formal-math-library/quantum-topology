import Canon.LinearAlgebra.RootSystem.Chamber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace PositiveSystemViaHWidening

open RootPairing

/-- The two units of `ℤ`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
lemma units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- The two units of `ℤ` are distinct.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
lemma neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

/-- The dot pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℚ²`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def dot : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- `dot x y = x₁ y₁ + x₂ y₂`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
lemma dot_apply (x y : ℚ × ℚ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot pairing on `ℚ²` is perfect.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
local instance dotIsPerfPair : dot.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective (fun x y h => ?_) (fun x y h => ?_)
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [LinearMap.flip_apply, dot_apply, one_mul, zero_mul, add_zero,
      zero_add] at h1 h2
    exact Prod.ext h1 h2

/-- The roots `α_u = (2u, 0)` of `glA1`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def glRoot : ℤˣ ↪ ℚ × ℚ := ⟨fun u => (2 * ((u : ℤ) : ℚ), 0), fun u v h => by
  have h1 := congrArg Prod.fst h
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h1⟩

/-- The coroots `α^∨_u = (u, 0)` of `glA1`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def glCoroot : ℤˣ ↪ ℚ × ℚ := ⟨fun u => (((u : ℤ) : ℚ), 0), fun u v h => by
  have h1 := congrArg Prod.fst h
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h1⟩

/-- `glRoot u = (2u, 0)`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
@[simp] lemma glRoot_apply (u : ℤˣ) : glRoot u = (2 * ((u : ℤ) : ℚ), 0) := rfl

/-- `glCoroot u = (u, 0)`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
@[simp] lemma glCoroot_apply (u : ℤˣ) : glCoroot u = (((u : ℤ) : ℚ), 0) := rfl

/-- The root pairing of type `A₁` beside a one-dimensional torus, over `ℚ`, on `M = N = ℚ²`:
roots `±(2, 0)`, coroots `±(1, 0)`, the dot pairing; the reflection in either root sends `u` to
`-u`. It is the rational root datum of a reductive group that is not semisimple.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
def glA1 : RootPairing ℤˣ ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := dot
  root := glRoot
  coroot := glCoroot
  root_coroot_two u := by
    rcases units_cases u with rfl | rfl <;> norm_num [dot_apply]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      ext <;> norm_num [dot_apply]
  reflectionPerm_coroot u v := by
    rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
      ext <;> norm_num [dot_apply]

/-- The root `α_u` of `glA1` is `(2u, 0)`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
@[simp] lemma glA1_root (u : ℤˣ) : glA1.root u = (2 * ((u : ℤ) : ℚ), 0) := rfl

/-- The pairing of `glA1` is the dot pairing.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.

Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
@[simp] lemma glA1_pairing (x y : ℚ × ℚ) : glA1.toLinearMap x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The roots of `glA1` do not span `M = ℚ²`: they all lie on the axis `{x | x.2 = 0}`, and
`(0, 1)` does not.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_span_root_ne_top : Submodule.span ℚ (Set.range glA1.root) ≠ ⊤ := by
  intro h
  have hle : Submodule.span ℚ (Set.range glA1.root) ≤ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply, glA1_root]
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) :=
    hle (h ▸ Submodule.mem_top)
  simp only [LinearMap.mem_ker, LinearMap.snd_apply, one_ne_zero] at h01

/-- The source's standing assumption fails at `glA1`: `G*` semisimple means that its roots span
the rational character space (`RootPairing.IsRootSystem`), and the roots of `glA1` do not.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_not_isRootSystem : ¬ glA1.IsRootSystem :=
  fun h => glA1_span_root_ne_top h.span_root_eq_top

/-- The coweight `(1, 7)` is regular for `glA1`: `⟨±(2, 0), (1, 7)⟩ = ±2 ≠ 0`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_isRegularCoweight : glA1.IsRegularCoweight ((1 : ℚ), (7 : ℚ)) := by
  intro u
  rcases units_cases u with rfl | rfl <;> norm_num

/-- The coweight `(1, 7)` cuts out the positive system `{α_1}` of `glA1`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_positiveSystemOf : glA1.positiveSystemOf ((1 : ℚ), (7 : ℚ)) = {1} := by
  ext u
  rcases units_cases u with rfl | rfl <;>
    norm_num [positiveSystemOf, neg_one_ne_one_units]

/-- The dominant chamber of the positive system cut out by `(1, 7)` is the half-plane
`{l | 0 ≤ l.1}`.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_dominantChamber_positiveSystemOf :
    glA1.dominantChamber (glA1.positiveSystemOf ((1 : ℚ), (7 : ℚ))) = {l | 0 ≤ l.1} := by
  rw [glA1_positiveSystemOf]
  ext l
  constructor
  · intro h
    have h' := h 1 rfl
    norm_num at h'
    exact h'
  · intro h i hi
    rw [Set.mem_singleton_iff] at hi
    subst hi
    have h' : 0 ≤ l.1 := h
    norm_num
    exact h'

/-- Widening witness: the declarations admit `glA1`, which is not the root system of a
semisimple group (`glA1_not_isRootSystem`). There `(1, 7)` is regular, and the dominant chamber
of the positive system that it cuts out holds both `(0, 1) ≠ 0` and `-(0, 1)`: it contains a
line. For the source's semisimple `G*` the dominant chamber is a pointed cone: if `λ` and `-λ` lie
in it, then `⟨α, λ⟩ = 0` for every root, and `λ = 0` since the roots span.
See more: ginzburg-perverse-loop-group, eq. (3.9.4), p. 39.
Catalogue: rt-not-root-system-positive-system-defined-via-h. -/
theorem glA1_dominantChamber_contains_line :
    glA1.IsRegularCoweight ((1 : ℚ), (7 : ℚ)) ∧ ((0 : ℚ), (1 : ℚ)) ≠ 0 ∧
      ((0 : ℚ), (1 : ℚ)) ∈ glA1.dominantChamber (glA1.positiveSystemOf ((1 : ℚ), (7 : ℚ))) ∧
      -((0 : ℚ), (1 : ℚ)) ∈ glA1.dominantChamber (glA1.positiveSystemOf ((1 : ℚ), (7 : ℚ))) := by
  rw [glA1_dominantChamber_positiveSystemOf]
  refine ⟨glA1_isRegularCoweight, ?_, ?_, ?_⟩
  · simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false, not_false_eq_true]
  · simp only [Set.mem_ofPred_eq, le_refl]
  · simp only [Set.mem_ofPred_eq, Prod.fst_neg, neg_zero, le_refl]

end PositiveSystemViaHWidening
