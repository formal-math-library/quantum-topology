import Canon.LinearAlgebra.RootSystem.Chamber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace DominantChamberWidening

open RootPairing

/-- The two units of `ℤ`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
lemma units_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- The two units of `ℤ` are distinct.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
lemma neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

/-- The dot pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℚ²`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
def dot : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- `dot x y = x₁ y₁ + x₂ y₂`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
lemma dot_apply (x y : ℚ × ℚ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot pairing on `ℚ²` is perfect.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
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
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
def glRoot : ℤˣ ↪ ℚ × ℚ := ⟨fun u => (2 * ((u : ℤ) : ℚ), 0), fun u v h => by
  have h1 := congrArg Prod.fst h
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h1⟩

/-- The coroots `α^∨_u = (u, 0)` of `glA1`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
def glCoroot : ℤˣ ↪ ℚ × ℚ := ⟨fun u => (((u : ℤ) : ℚ), 0), fun u v h => by
  have h1 := congrArg Prod.fst h
  rcases units_cases u with rfl | rfl <;> rcases units_cases v with rfl | rfl <;>
    first | rfl | norm_num at h1⟩

/-- `glRoot u = (2u, 0)`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
@[simp] lemma glRoot_apply (u : ℤˣ) : glRoot u = (2 * ((u : ℤ) : ℚ), 0) := rfl

/-- `glCoroot u = (u, 0)`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
@[simp] lemma glCoroot_apply (u : ℤˣ) : glCoroot u = (((u : ℤ) : ℚ), 0) := rfl

/-- The root pairing of type `A₁` beside a one-dimensional torus, over `ℚ`, on `M = N = ℚ²`:
roots `±(2, 0)`, coroots `±(1, 0)`, the dot pairing; the reflection in either root sends `u` to
`-u`. It is the rational root datum of a reductive group that is not semisimple.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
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
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
@[simp] lemma glA1_root (u : ℤˣ) : glA1.root u = (2 * ((u : ℤ) : ℚ), 0) := rfl

/-- The coroot `α^∨_u` of `glA1` is `(u, 0)`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
@[simp] lemma glA1_coroot (u : ℤˣ) : glA1.coroot u = (((u : ℤ) : ℚ), 0) := rfl

/-- The pairing of `glA1` is the dot pairing.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
@[simp] lemma glA1_pairing (x y : ℚ × ℚ) : glA1.toLinearMap x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The base `{α_1}` of `glA1`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
def glA1Base : glA1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    norm_num [Prod.ext_iff]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    norm_num [Prod.ext_iff]
  root_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -glA1.root (-1) = glA1.root 1 := by ext <;> norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
  coroot_mem_or_neg_mem i := by
    rcases units_cases i with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)
    · have h : -glA1.coroot (-1) = glA1.coroot 1 := by ext <;> norm_num
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨1, Finset.mem_singleton_self 1, rfl⟩)

/-- The positive roots of the base `{α_1}` of `glA1` are `{α_1}`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.

Catalogue: rt-def-dominant-chamber. -/
lemma glA1Base_setOf : {i | glA1Base.IsPos i} = {1} := by
  have h1 : glA1Base.IsPos 1 := Base.isPos_of_mem_support (Finset.mem_singleton_self _)
  have h : glA1Base.IsPos (-1) ↔ ¬ glA1Base.IsPos 1 := Base.IsPos.neg_iff_not glA1Base 1
  ext u
  rcases units_cases u with rfl | rfl
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h1]
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h, h1, not_true_eq_false,
      neg_one_ne_one_units]

/-- The roots of `glA1` do not span `M = ℚ²`: they all lie on the axis `{x | x.2 = 0}`, and
`(0, 1)` does not.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
theorem glA1_span_root_ne_top : Submodule.span ℚ (Set.range glA1.root) ≠ ⊤ := by
  intro h
  have hle : Submodule.span ℚ (Set.range glA1.root) ≤ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply, glA1_root]
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) :=
    hle (h ▸ Submodule.mem_top)
  simp only [LinearMap.mem_ker, LinearMap.snd_apply, one_ne_zero] at h01

/-- The source's standing assumption fails at `glA1`: `G` semisimple means that its roots span
the rational character space (`RootPairing.IsRootSystem`), and the roots of `glA1` do not.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
theorem glA1_not_isRootSystem : ¬ glA1.IsRootSystem :=
  fun h => glA1_span_root_ne_top h.span_root_eq_top

/-- The dominant chamber of the set `{α_1}` in `glA1` is the half-plane `{l | 0 ≤ l.1}`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
theorem glA1_dominantChamber_one : glA1.dominantChamber {1} = {l | 0 ≤ l.1} := by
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

/-- The dominant chamber of the base `{α_1}` of `glA1` is the half-plane `{l | 0 ≤ l.1}`.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
theorem glA1Base_dominantChamber : glA1Base.dominantChamber = {l : ℚ × ℚ | 0 ≤ l.1} := by
  show glA1.dominantChamber {i | glA1Base.IsPos i} = _
  rw [glA1Base_setOf, glA1_dominantChamber_one]

/-- Widening witness: the declarations admit `glA1` with its base `{α_1}`, which is not the root
system of a semisimple group (`glA1_not_isRootSystem`). There the dominant chamber of the base
holds both `(0, 1) ≠ 0` and `-(0, 1)`: it contains a line. For the source's semisimple `G` the
dominant chamber is a pointed cone: if `λ` and `-λ` lie in it, then `⟨λ, α⟩ = 0` for every root,
and `λ = 0` since the roots span.
See more: ginzburg-perverse-loop-group, §3.9, unnumbered, p. 39.
Catalogue: rt-def-dominant-chamber. -/
theorem glA1Base_dominantChamber_contains_line :
    ((0 : ℚ), (1 : ℚ)) ≠ 0 ∧ ((0 : ℚ), (1 : ℚ)) ∈ glA1Base.dominantChamber ∧
      -((0 : ℚ), (1 : ℚ)) ∈ glA1Base.dominantChamber := by
  rw [glA1Base_dominantChamber]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_false, not_false_eq_true]
  · simp only [Set.mem_ofPred_eq, le_refl]
  · simp only [Set.mem_ofPred_eq, Prod.fst_neg, neg_zero, le_refl]

end DominantChamberWidening
