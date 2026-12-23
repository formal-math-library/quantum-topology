import Canon.Lemmas.Cuntz.Graded
import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The model of the Haagerup subfactor: definitions

Let `A` be a complex star-algebra with a Cuntz family `s, t g` (`g ∈ ZMod 3`), of weights `2, 1`,
together with Izumi's endomorphism `ρ`, the action `α` of `ZMod 3` and the weight functional `ω`
(`Haagerup.IzumiSystem A`; the fields are the identities that the construction uses). For `a` of
degree `0` and `y` of degree `1` put

`Γ(a, y) = [[a, √d s⋆ ρ(y)], [y, ρ(a) + √(d - 1) t₀⋆ ρ(y)]]`,  `d = (3 + √13) / 2`.

The matrices `Γ(a, y)` form a unital star-subalgebra `bigAlg` of the 2×2 matrices over `A` (the
left regular representation of the extension of `A` by the Q-system of `id ⊕ ρ`, restricted to
degree `0`), the matrices `Γ(a, 0)` a star-subalgebra `smallAlg`, and both lie in the *twisted
core* `twistedCore` of the matrices with entries of degrees `0, -1; 1, 0`, on which
`Tr T = (ω (T 0 0) + d ω (T 1 1)) / (1 + d)` is a positive trace. For a tracial datum `D` with a
star-homomorphism `π` of the twisted core onto `D.alg` that carries `Tr` to `D.tr`, the model is
the pair of von Neumann algebras `D.subAlg (algN π) ≤ D.subAlg (algM π)`.

The file only contains the definitions; they are stated with `StarAlgebra.adjoin`, and the
explicit descriptions are lemmas of the files that use them.
-/

open Cuntz

open scoped ComplexOrder

namespace Haagerup

/-- The alphabet of the model: `none` is the letter `s`, `some g` is the letter `t g`. -/
abbrev Letter : Type := Option (ZMod 3)

/-- The weights of the letters: `2` for `s` and `1` for `t g`. -/
def letterWeight : Letter → ℕ
  | none => 2
  | some _ => 1

/-- The number `d = (3 + √13) / 2`, the positive root of `d² = 3 d + 1`. -/
noncomputable def d : ℝ := (3 + Real.sqrt 13) / 2

/-- `d` is greater than three. -/
theorem three_lt_d : 3 < d := by
  have h : (3 : ℝ) < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold d
  linarith

/-- `d` is positive. -/
theorem d_pos : 0 < d := by
  linarith [three_lt_d]

/-- `d` satisfies `d ^ 2 = 3 * d + 1`. -/
theorem d_sq : d ^ 2 = 3 * d + 1 := by
  have h : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  unfold d
  nlinarith

/-- Izumi's data for `ZMod 3` on a complex star-algebra `A`: a Cuntz family `v` indexed by the
letters, spanning `A` by its elements `v_μ v_ν⋆`; the weight functional `ω`; the endomorphism `ρ`
and the action `α`, with the identities used by the construction of the Haagerup subfactor. -/
structure IzumiSystem (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] where
  /-- The Cuntz family: `v none = s`, `v (some g) = t g`. -/
  v : Letter → A
  /-- The Cuntz relations. -/
  cuntz : IsCuntzFamily v
  /-- The elements `v_μ v_ν⋆` span the algebra. -/
  span_wordUnit : Submodule.span ℂ (Set.range (wordUnit v)) = ⊤
  /-- The weight functional. -/
  ω : A →ₗ[ℂ] ℂ
  /-- The values of the weight functional: `ω (v_μ v_ν⋆) = δ_{μν} d ^ (-weight μ)`. -/
  ω_wordUnit : ∀ p : List Letter × List Letter,
    ω (wordUnit v p) = if p.1 = p.2 then ((d : ℂ)⁻¹) ^ weight letterWeight p.1 else 0
  /-- The weight functional is positive. -/
  ω_nonneg : ∀ x : A, 0 ≤ ω (star x * x)
  /-- The weight functional has the KMS property. -/
  ω_mul_comm : ∀ (k : ℤ) (a : A), a ∈ graded v letterWeight k → ∀ b : A,
    ω (a * b) = ((d : ℂ)⁻¹) ^ k * ω (b * a)
  /-- Izumi's endomorphism. -/
  ρ : A →⋆ₐ[ℂ] A
  /-- The action of `ZMod 3`. -/
  α : ZMod 3 → A →⋆ₐ[ℂ] A
  /-- `α g` fixes `s`. -/
  α_s : ∀ g, α g (v none) = v none
  /-- `α g` sends `t h` to `t (h - g)`. -/
  α_t : ∀ g h, α g (v (some h)) = v (some (h - g))
  /-- `α 0` is the identity. -/
  α_zero : ∀ x, α 0 x = x
  /-- `α` is an action of the group `ZMod 3`. -/
  α_add : ∀ g h x, α (g + h) x = α g (α h x)
  /-- `α g` keeps degrees. -/
  α_mem_graded : ∀ (g : ZMod 3) (k : ℤ) (x : A),
    x ∈ graded v letterWeight k → α g x ∈ graded v letterWeight k
  /-- The weight functional is invariant under `α g`. -/
  ω_α : ∀ g x, ω (α g x) = ω x
  /-- `α g ∘ ρ = ρ ∘ α (-g)`. -/
  α_ρ : ∀ g x, α g (ρ x) = ρ (α (-g) x)
  /-- `ρ` keeps degrees. -/
  ρ_mem_graded : ∀ (k : ℤ) (x : A), x ∈ graded v letterWeight k → ρ x ∈ graded v letterWeight k
  /-- The weight functional is invariant under `ρ`. -/
  ω_ρ : ∀ x, ω (ρ x) = ω x
  /-- `s⋆ ρ(s) = 1 / d`. -/
  star_s_mul_ρ_s : star (v none) * ρ (v none) = ((d : ℂ)⁻¹) • (1 : A)
  /-- `t₀⋆ ρ(s) = t₀ / √d`. -/
  star_t_mul_ρ_s : star (v (some 0)) * ρ (v none) = ((Real.sqrt d : ℂ)⁻¹) • v (some 0)
  /-- `s` intertwines the identity and `ρ²`. -/
  ρ_ρ_mul_s : ∀ x, ρ (ρ x) * v none = v none * x
  /-- `t g` intertwines `α g ∘ ρ` and `ρ²`. -/
  ρ_ρ_mul_t : ∀ g x, ρ (ρ x) * v (some g) = v (some g) * α g (ρ x)
  /-- `ρ(t g) s = t (-g) s`. -/
  ρ_t_mul_s : ∀ g, ρ (v (some g)) * v none = v (some (-g)) * v none
  /-- The associativity identity of the Q-system of `id ⊕ ρ`. -/
  qsystem : (Real.sqrt d : ℂ) • ρ (v none) + ((d : ℂ) - 1) • (ρ (v (some 0)) * v (some 0)) =
    (Real.sqrt d : ℂ) • v none + ((d : ℂ) - 1) • (v (some 0) * v (some 0))

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-- The isometry `s` of weight `2`. -/
abbrev s : A := S.v none

/-- The isometries `t g` of weight `1`. -/
abbrev t (g : ZMod 3) : A := S.v (some g)

/-- The part of degree `k` of the algebra. -/
abbrev gr (k : ℤ) : Submodule ℂ A := graded S.v letterWeight k

/-- The matrix `Γ(a, y) = [[a, √d s⋆ ρ(y)], [y, ρ(a) + √(d - 1) t₀⋆ ρ(y)]]`. -/
noncomputable def Γ (a y : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a, (Real.sqrt d : ℂ) • (star S.s * S.ρ y);
     y, S.ρ a + (Real.sqrt (d - 1) : ℂ) • (star (S.t 0) * S.ρ y)]

/-- The twisted core: the star-subalgebra of the 2×2 matrices generated by the matrices whose
entries have the degrees `0, -1; 1, 0`. -/
noncomputable def twistedCore : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) A) :=
  StarAlgebra.adjoin ℂ {T | T 0 0 ∈ S.gr 0 ∧ T 0 1 ∈ S.gr (-1) ∧ T 1 0 ∈ S.gr 1 ∧ T 1 1 ∈ S.gr 0}

/-- The big algebra of the model: the star-subalgebra generated by the `Γ(a, y)` with `a` of
degree `0` and `y` of degree `1`. -/
noncomputable def bigAlg : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) A) :=
  StarAlgebra.adjoin ℂ {T | ∃ a ∈ S.gr 0, ∃ y ∈ S.gr 1, T = S.Γ a y}

/-- The small algebra of the model: the star-subalgebra generated by the `Γ(a, 0)` with `a` of
degree `0`. -/
noncomputable def smallAlg : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) A) :=
  StarAlgebra.adjoin ℂ {T | ∃ a ∈ S.gr 0, T = S.Γ a 0}

/-- The generators of the part of degree `1` as a right module over the part of degree `0`:
`t g` for the letter `some g` and `s t₀⋆` for the letter `none`. -/
def yGen : Letter → A
  | none => S.s * star (S.t 0)
  | some g => S.t g

/-- The quasi-basis of the big algebra over the small one: `1` and the matrices `Γ(0, y)` for the
four generators `y` of the part of degree `1`. -/
noncomputable def qb : Option Letter → Matrix (Fin 2) (Fin 2) A
  | none => 1
  | some l => S.Γ 0 (S.yGen l)

/-- The functional `Tr T = (ω (T 0 0) + d ω (T 1 1)) / (1 + d)` on the 2×2 matrices. -/
noncomputable def Tr : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ :=
  ((1 + d : ℂ)⁻¹) • (S.ω ∘ₗ Matrix.entryLinearMap ℂ A 0 0 +
    (d : ℂ) • (S.ω ∘ₗ Matrix.entryLinearMap ℂ A 1 1))

/-- The functional `S.Tr` on two-by-two matrices is `(ω (T 0 0) + d * ω (T 1 1)) / (1 + d)`. -/
theorem Tr_apply (T : Matrix (Fin 2) (Fin 2) A) :
    S.Tr T = (1 + d : ℂ)⁻¹ * (S.ω (T 0 0) + d * S.ω (T 1 1)) := by
  simp [Tr, mul_add]

universe u

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K}

/-- The image of the small algebra in a tracial datum that represents the twisted core. -/
noncomputable def algN (π : S.twistedCore →⋆ₐ[ℂ] D.alg) : StarSubalgebra ℂ D.alg :=
  (S.smallAlg.comap S.twistedCore.subtype).map π

/-- The image of the big algebra in a tracial datum that represents the twisted core. -/
noncomputable def algM (π : S.twistedCore →⋆ₐ[ℂ] D.alg) : StarSubalgebra ℂ D.alg :=
  (S.bigAlg.comap S.twistedCore.subtype).map π

open Classical in
/-- The operator of a matrix of the twisted core in a tracial datum that represents the twisted
core; it is zero for a matrix outside the twisted core. -/
noncomputable def op (π : S.twistedCore →⋆ₐ[ℂ] D.alg) (T : Matrix (Fin 2) (Fin 2) A) :
    D.Space →L[ℂ] D.Space :=
  if h : T ∈ S.twistedCore then D.rep (π ⟨T, h⟩) else 0

/-- On a matrix in the twisted core, `S.op π` is the operator representing its image under `π`. -/
theorem op_of_mem (π : S.twistedCore →⋆ₐ[ℂ] D.alg) {T : Matrix (Fin 2) (Fin 2) A}
    (h : T ∈ S.twistedCore) : S.op π T = D.rep (π ⟨T, h⟩) :=
  dif_pos h

end IzumiSystem

end Haagerup
