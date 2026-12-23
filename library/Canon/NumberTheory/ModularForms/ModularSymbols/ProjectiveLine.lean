import Canon.NumberTheory.ModularForms.ModularSymbols.Manin
import Canon.NumberTheory.ModularForms.ModularSymbols.Boundary
import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Canon.Data.Int.ModEq.ResidueSystem
import Mathlib.RepresentationTheory.Semisimple

open Matrix OnePoint
open scoped MatrixGroups

noncomputable section

namespace ZMod

/-- A pair `(a, b)` of residues mod `N` with `gcd(a, b, N) = 1` (on least residues; for `N = 0`,
`gcd(a, b) = 1`).
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
def IsP1Pair (N : ℕ) (p : ZMod N × ZMod N) : Prop :=
  Nat.gcd (Nat.gcd p.1.val p.2.val) N = 1

/-- `gcd(a, b, N) = 1` is decidable.
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
instance (N : ℕ) : DecidablePred (IsP1Pair N) := fun _ => by unfold IsP1Pair; infer_instance

/-- `(a : b) ~ (a' : b')` when `a = u a'`, `b = u b'` for a unit `u ∈ (ℤ/Nℤ)ˣ`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
def p1Setoid (N : ℕ) : Setoid {p : ZMod N × ZMod N // IsP1Pair N p} where
  r p q := ∃ u : (ZMod N)ˣ, p.1.1 = u * q.1.1 ∧ p.1.2 = u * q.1.2
  iseqv := ⟨fun _ => ⟨1, by simp only [Units.val_one, one_mul],
      by simp only [Units.val_one, one_mul]⟩,
    fun ⟨u, h₁, h₂⟩ => ⟨u⁻¹, by simp only [h₁, Units.inv_mul_cancel_left],
      by simp only [h₂, Units.inv_mul_cancel_left]⟩,
    fun ⟨u, h₁, h₂⟩ ⟨v, h₃, h₄⟩ => ⟨u * v, by simp only [h₁, h₃, Units.val_mul, mul_assoc],
      by simp only [h₂, h₄, Units.val_mul, mul_assoc]⟩⟩

/-- The relation of `p1Setoid` is decidable for `N ≠ 0` (finitely many units).
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
instance (N : ℕ) [NeZero N] : DecidableRel (p1Setoid N).r := fun _ _ => by
  delta p1Setoid; dsimp only; infer_instance

/-- The projective line `ℙ¹(ℤ/Nℤ)`: pairs `(a : b)` with `gcd(a, b, N) = 1` up to units.
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
def ProjectiveLine (N : ℕ) : Type := Quotient (p1Setoid N)

/-- `ℙ¹(ℤ/Nℤ)` is finite for `N ≠ 0`.
See more: Stein, *Modular Forms: A Computational Approach*, §3.3.1, (3.3.1).
Catalogue: nt-def-projective-line-over-z-nz. -/
instance (N : ℕ) [NeZero N] : Fintype (ProjectiveLine N) := by
  unfold ProjectiveLine; infer_instance

end ZMod

namespace Matrix.GeneralLinearGroup

/-- `α ∈ GL(2, ℂ)` is elliptic: conjugate to `diag(λ, μ)`, `λ ≠ μ`, with `c = μ/λ` of modulus `1`.
Original citation: Milne, Modular Functions and Modular Forms, p. 30.
See more: Tillmann, Geometry & Groups, lecture 1: Möbius transformations and inversions, §1.1, cases
(2a)–(2c); §1.4; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II.
Catalogue: nt-def-classification-of-m-bius-transformations. -/
def IsMoebiusElliptic (α : GL (Fin 2) ℂ) : Prop :=
  ∃ (P : GL (Fin 2) ℂ) (l m : ℂ), l ≠ m ∧
    ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![l, 0; 0, m] ∧ ‖m / l‖ = 1

/-- `α ∈ GL(2, ℂ)` is hyperbolic: conjugate to `diag(λ, μ)`, `λ ≠ μ`, with `c = μ/λ` real and
positive.
Original citation: Milne, Modular Functions and Modular Forms, p. 30.
See more: Tillmann, Geometry & Groups, lecture 1: Möbius transformations and inversions, §1.1, cases
(2a)–(2c); §1.4; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II.
Catalogue: nt-def-classification-of-m-bius-transformations. -/
def IsMoebiusHyperbolic (α : GL (Fin 2) ℂ) : Prop :=
  ∃ (P : GL (Fin 2) ℂ) (l m : ℂ), l ≠ m ∧
    ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![l, 0; 0, m] ∧
    ∃ r : ℝ, 0 < r ∧ m / l = r

/-- `α ∈ GL(2, ℂ)` is loxodromic: conjugate to `diag(λ, μ)`, `λ ≠ μ`, with `c = μ/λ` neither of
modulus `1` nor real positive (both conditions are invariant under `c ↦ c⁻¹`).
Original citation: Milne, Modular Functions and Modular Forms, p. 30.
See more: Tillmann, Geometry & Groups, lecture 1: Möbius transformations and inversions, §1.1, cases
(2a)–(2c); §1.4; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II.
Catalogue: nt-def-classification-of-m-bius-transformations. -/
def IsLoxodromic (α : GL (Fin 2) ℂ) : Prop :=
  ∃ (P : GL (Fin 2) ℂ) (l m : ℂ), l ≠ m ∧
    ((P * α * P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![l, 0; 0, m] ∧
    ‖m / l‖ ≠ 1 ∧ ∀ r : ℝ, 0 < r → m / l ≠ r

/-- A subgroup `G ≤ GL(2, K)` is semisimple: the tautological representation `G → GL(K²)` is
semisimple (every `G`-stable subspace has a `G`-stable complement).
See more: Deligne–Serre, *Formes modulaires de poids 1*, §7.1.
Catalogue: nt-def-semisimple-subgroup-of-gl2-f-l. -/
def IsSemisimpleSubgroup {K : Type*} [Field K] (G : Subgroup (GL (Fin 2) K)) : Prop :=
  Representation.IsSemisimpleRepresentation
    ((Matrix.toLinAlgEquiv' :
        Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Module.End K (Fin 2 → K)).toMonoidHom.comp
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp G.subtype))

end Matrix.GeneralLinearGroup

namespace ModularSymbols

open Classical in
/-- For `h = Σ u_M [M] ∈ ℂ[Mat₂(ℤ)_n]` and the right coset `K = K₀ SL(2, ℤ)`, the boundary sum
`Σ_{M ∈ K} u_M ([M(∞)] - [M(0)]) ∈ ℂ[ℙ¹(ℚ)]`, `M` acting on `ℙ¹(ℚ)` by linear fractional maps.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.2, unnumbered, (8.3.2).
Catalogue: nt-def-condition-c-n-on-an-element-of-c-mat2-z-n. -/
def cosetBoundarySum (n : ℕ+) (h : {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = n} →₀ ℂ)
    (K : {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = n}) : OnePoint ℚ →₀ ℂ :=
  ∑ M ∈ h.support, if ∃ γ : SL(2, ℤ), M.1 = K.1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) then
    let g : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℚ).mapMatrix M.1)
      (by rw [← RingHom.map_det, M.2, eq_intCast]; exact_mod_cast n.ne_zero)
    h M • (Finsupp.single (g • ∞) 1 - Finsupp.single (g • ((0 : ℚ) : OnePoint ℚ)) 1)
  else 0

/-- Condition `C_n` (Merel): `h ∈ ℂ[Mat₂(ℤ)_n]` satisfies `Σ_{M ∈ K} u_M ([M(∞)] - [M(0)]) =
[∞] - [0]` in `ℂ[ℙ¹(ℚ)]` for every right coset `K ∈ Mat₂(ℤ)_n / SL(2, ℤ)`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.2, unnumbered, (8.3.2).
Catalogue: nt-def-condition-c-n-on-an-element-of-c-mat2-z-n. -/
def SatisfiesConditionCn (n : ℕ+) (h : {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = n} →₀ ℂ) : Prop :=
  ∀ K, cosetBoundarySum n h K = Finsupp.single ∞ 1 - Finsupp.single ((0 : ℚ) : OnePoint ℚ) 1

end ModularSymbols
