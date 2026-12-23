/-
The exterior current algebra of a Lie algebra, and representations on graded modules.
-/
import Canon.LieSuper.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Exterior current algebras

For a Lie algebra `g` the exterior current algebra `g(∧) = g ⊗ R[ω]/(ω²)` is the Lie superalgebra
with even part `g ⊗ 1` and odd part `g ⊗ ω`.  It is written here on `g × g`, the pair `(a, b)`
standing for `a ⊗ 1 + b ⊗ ω`.

## Main definitions

* `LieSuperalgebraB.exteriorCurrent`: the exterior current algebra of a Lie algebra.
* `LieSuperalgebraB.IsModuleRepresentation`: representations on super vector spaces.
-/

namespace LieSuperalgebraB

variable (R : Type*) [CommRing R] (g : Type*) [LieRing g] [LieAlgebra R g]

/-- The bracket `[(a, b), (c, d)] = ([a, c], [a, d] + [b, c])` of the exterior current algebra,
that is `[x ⊗ ω^p, y ⊗ ω^q] = [x, y] ⊗ ω^(p + q)` with `ω² = 0`. -/
def currentBracket : (g × g) →ₗ[R] (g × g) →ₗ[R] (g × g) :=
  LinearMap.mk₂ R (fun x y => (⁅x.1, y.1⁆, ⁅x.1, y.2⁆ + ⁅x.2, y.1⁆))
    (fun x x' y => by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, add_lie]
      abel)
    (fun r x y => by simp [smul_add])
    (fun x y y' => by
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, lie_add]
      abel)
    (fun r x y => by simp [smul_add])

/-- The homogeneous parts of the exterior current algebra: `g ⊗ 1` in degree `0` and `g ⊗ ω` in
degree `1`. -/
def currentPart (i : ZMod 2) : Submodule R (g × g) :=
  if i = 0 then LinearMap.ker (LinearMap.snd R g g) else LinearMap.ker (LinearMap.fst R g g)

/-- A pair is homogeneous of degree `i` exactly when it is of the form `(a, 0)` and `i = 0`, or
`(0, b)` and `i = 1`. -/
theorem exists_of_mem_currentPart {i : ZMod 2} {x : g × g} (hx : x ∈ currentPart R g i) :
    (i = 0 ∧ ∃ a, x = (a, 0)) ∨ (i = 1 ∧ ∃ b, x = (0, b)) := by
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · rw [currentPart, if_pos rfl, LinearMap.mem_ker] at hx
    exact .inl ⟨rfl, x.1, Prod.ext rfl hx⟩
  · rw [currentPart, if_neg (by decide), LinearMap.mem_ker] at hx
    exact .inr ⟨rfl, x.2, Prod.ext hx rfl⟩

/-- The **exterior current algebra** `g(∧) = g ⊗ ∧[ω] = g ⊕ g[1]` of a Lie algebra `g`: the Lie
superalgebra with even part `g ⊗ 1`, odd part `g ⊗ ω` and the bracket
`[x ⊗ ω^p, y ⊗ ω^q] = [x, y] ⊗ ω^(p + q)`, where `ω² = 0`.  The pair `(a, b)` stands for
`a ⊗ 1 + b ⊗ ω`.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.4
Convention: the source's Lie algebra is sl₂ over ℂ and its algebra is also graded by the integers; here g is any Lie algebra over a commutative ring and only the parity is kept. -/
def exteriorCurrent : LieSuperalgebraB R (g × g) where
  part := currentPart R g
  isCompl := by
    have h0 : currentPart R g 0 = LinearMap.ker (LinearMap.snd R g g) := if_pos rfl
    have h1 : currentPart R g 1 = LinearMap.ker (LinearMap.fst R g g) := if_neg (by decide)
    rw [h0, h1]
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact Prod.ext hb ha
    · rw [Submodule.eq_top_iff']
      rintro ⟨a, b⟩
      exact Submodule.mem_sup.2 ⟨(a, 0), rfl, (0, b), rfl, by simp⟩
  bracket := currentBracket R g
  bracket_mem := by
    intro i j x y hx hy
    rcases exists_of_mem_currentPart R g hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases exists_of_mem_currentPart R g hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [currentPart, currentBracket, (by decide : (1 : ZMod 2) + 1 = 0)]
  bracket_skew := by
    intro i j x y hx hy
    rcases exists_of_mem_currentPart R g hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases exists_of_mem_currentPart R g hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      simp [currentBracket]
  jacobi := by
    intro i j k x y z hx hy hz
    rcases exists_of_mem_currentPart R g hx with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ <;>
      rcases exists_of_mem_currentPart R g hy with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;>
      rcases exists_of_mem_currentPart R g hz with ⟨rfl, e, rfl⟩ | ⟨rfl, e, rfl⟩ <;>
      simp [currentBracket] <;>
      rw [← lie_jacobi a c e] <;> abel

variable {R} {g} {L : Type*} [AddCommGroup L] [Module R L] {V : Type*} [AddCommGroup V]
  [Module R V]

/-- A linear map `ρ` from a Lie superalgebra to the endomorphisms of `V` is a **representation**
on the super vector space `V = P 0 ⊕ P 1`: the two parts are complementary, `ρ x` moves them by
the degree of `x`, and `ρ [x, y] = ρ x ρ y - (-1)^(i j) ρ y ρ x` for homogeneous `x`, `y` of
degrees `i`, `j`.

See more: glw-annular-khovanov-homology p.18
Convention: a representation is a homomorphism of Lie superalgebras into End(V) with the supercommutator, End(V) graded by the parts P 0 and P 1 of V; V need not be free. -/
def IsModuleRepresentation (G : LieSuperalgebraB R L) (P : ZMod 2 → Submodule R V)
    (ρ : L →ₗ[R] Module.End R V) : Prop :=
  IsCompl (P 0) (P 1) ∧
    (∀ (i a : ZMod 2) (x : L), x ∈ G.part i → ∀ v ∈ P a, ρ x v ∈ P (a + i)) ∧
    ∀ (i j : ZMod 2) (x y : L), x ∈ G.part i → y ∈ G.part j →
      ρ (G.bracket x y) = ρ x * ρ y - (-1 : R) ^ (i.val * j.val) • (ρ y * ρ x)

end LieSuperalgebraB
