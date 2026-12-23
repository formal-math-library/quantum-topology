/-
The gauge changes of the charges of a symmetrised quantum dilogarithm.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic
import Canon.Lemmas.SpineCalculus.Dilogarithm.Determinations

/-!
# Gauge changes of charges

The symmetrised quantum dilogarithm of a tetrahedron is a scalar, which depends on the charges as
integers, times a kernel, which depends on them modulo `N`.  Moving the charges by a multiple of
the vector of an edge of the tetrahedron changes the kernel, up to a constant `N`-th root of
unity, by a phase and a shift of the index of each face at the edge: on the face the edge is the
first, the last or the long one, and the change depends on this and on the side of the face only.

## Main definitions

* `SpineCalculus.Dilogarithm.orient N pos`: the sign of a tetrahedron as a residue.
* `SpineCalculus.Dilogarithm.chargeScalar N q c₀ c₁`: the scalar of a charged tetrahedron.
* `SpineCalculus.Dilogarithm.chargeKernel N pos q c₀ c₁`: its kernel.
* `SpineCalculus.Dilogarithm.dilogEntry N pos q c₀ c₁`: their product, which is the symmetrised
  dilogarithm of a charged tetrahedron but needs no condition on the roots and charges.

## Main results

* `SpineCalculus.Dilogarithm.symDilog_eq`: the factorisation.
* `SpineCalculus.Dilogarithm.chargeKernel_gauge`: the change of the kernel by the six edges.
-/

noncomputable section

open QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable (N : ℕ)

/-- The sign of a tetrahedron as a residue: `1` if it is positive and `-1` otherwise. -/
def orient (pos : Prop) [Decidable pos] : ZMod N := if pos then 1 else -1

/-- The scalar in front of a symmetrised quantum dilogarithm. -/
def chargeScalar (q : Fin 3 → ℂ) (c₀ c₁ : ℤ) : ℂ :=
  ((-(q 1) / q 2) ^ (-c₁) * (-(q 2) / q 0) ^ c₀) ^ (N / 2)

/-- The part of a symmetrised quantum dilogarithm which depends on the charges modulo `N`. -/
def chargeKernel [NeZero N] (pos : Prop) [Decidable pos] (q : Fin 3 → ℂ) (c₀ c₁ : ZMod N)
    (α β γ δ : ZMod N) : ℂ :=
  ZMod.stdAddChar (half N * c₁ * (γ - α)) *
    if pos then matrixDilog N (q 1) (q 0) (-(q 2)) α (β - half N * c₀) (γ - half N * c₀) δ
    else matrixDilogInv N (q 1) (q 0) (-(q 2)) α (β + half N * c₀) (γ + half N * c₀) δ

/-- The entries of a symmetrised quantum dilogarithm as a function of any sign, three roots and
two charges: the scalar times the kernel. -/
def dilogEntry [NeZero N] (pos : Prop) [Decidable pos] (q : Fin 3 → ℂ) (c₀ c₁ : ℤ)
    (α β γ δ : ZMod N) : ℂ :=
  chargeScalar N q c₀ c₁ * chargeKernel N pos q (c₀ : ZMod N) (c₁ : ZMod N) α β γ δ

variable {N} [NeZero N]

/-- A symmetrised quantum dilogarithm is its scalar times its kernel. -/
theorem symDilog_eq (D : ChargedTetrahedron) (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ)
    (α β γ δ : ZMod N) :
    symDilog N D q α β γ δ u =
      dilogEntry N (D.index = 1) (q.turn u) (D.edgeCharge 0) (D.edgeCharge 1) α β γ δ := by
  simp only [symDilog, dilogEntry, chargeScalar, chargeKernel, half, mul_assoc]

/-- Moving the charges by the vectors of the six edges `v₀v₁`, `v₂v₃`, `v₀v₃`, `v₁v₂`, `v₀v₂`,
`v₁v₃`, taken with the multiplicities `2a, 2b, 2c, 2d, 2e, 2g`, multiplies the kernel by a constant
`N`-th root of unity and, on each of the four faces, by a phase and a shift of its index which are
given by the three edges of that face. -/
theorem chargeKernel_gauge (hN : Odd N) (pos : Prop) [Decidable pos] (q : Fin 3 → ℂ)
    (c₀ c₁ c₀' c₁' a b c d e g : ZMod N)
    (h₀ : c₀' = c₀ + 2 * orient N pos * (e + g - (c + d)))
    (h₁ : c₁' = c₁ + 2 * orient N pos * (a + b - (e + g))) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ δ : ZMod N, chargeKernel N pos q c₀' c₁' α β γ δ =
      ξ * chi N (orient N pos * (-(a - d) * α - (e - b) * β + (a - g) * γ + (d - b) * δ)) *
        chargeKernel N pos q c₀ c₁ (α + (e - d)) (β + (c - b)) (γ + (c - g)) (δ + (g - b)) := by
  have h2 := half_mul_two hN
  have key : ∀ (A B : ℂ) (x₁ x₂ y₁ y₂ y₃ y₄ : ZMod N), x₁ + x₂ = y₁ + y₂ + y₃ + y₄ →
      chi N x₁ * (A * chi N x₂ * B) = chi N y₁ * chi N y₂ * (chi N y₃ * (A * chi N y₄ * B)) :=
    fun A B x₁ x₂ y₁ y₂ y₃ y₄ h => by
    have h' := congrArg (chi N) h
    simp only [AddChar.map_add_eq_mul] at h'
    linear_combination A * B * h'
  subst h₀ h₁
  by_cases hp : pos
  all_goals
    simp only [orient, hp, if_true, if_false]
    refine ⟨chi N (-(half N * c₁ * ((c - g) - (e - d))) -
      (if pos then 1 else -1) * ((e - d) * (g - b) + half N * (e - d) ^ 2)), chi_pow_card _,
      fun α β γ δ => ?_⟩
    simp only [chargeKernel, hp, if_true, if_false, matrixDilog, matrixDilogInv]
  · have hd : γ + (c - g) - half N * c₀ + (δ + (g - b)) = β + (c - b) - half N * c₀ ↔
        γ + δ = β :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hd' : γ - half N * (c₀ + 2 * 1 * (e + g - (c + d))) + δ =
        β - half N * (c₀ + 2 * 1 * (e + g - (c + d))) ↔ γ + δ = β :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [hd, hd']
    split_ifs with h
    · have harg : γ + (c - g) - half N * c₀ - (α + (e - d)) =
          γ - half N * (c₀ + 2 * 1 * (e + g - (c + d))) - α := by
        linear_combination (e + g - (c + d)) * h2
      rw [harg]
      refine key _ _ _ _ _ _ _ _ ?_
      rw [show ((N / 2 + 1 : ℕ) : ZMod N) = half N from rfl]
      subst h
      linear_combination ((a + b - (e + g)) * (γ - α) - α * (e - d)) * h2
    · simp
  · have hd : γ + (c - g) + half N * c₀ + (δ + (g - b)) = β + (c - b) + half N * c₀ ↔
        γ + δ = β :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hd' : γ + half N * (c₀ + 2 * -1 * (e + g - (c + d))) + δ =
        β + half N * (c₀ + 2 * -1 * (e + g - (c + d))) ↔ γ + δ = β :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [hd, hd']
    split_ifs with h
    · have harg : γ + (c - g) + half N * c₀ - (α + (e - d)) =
          γ + half N * (c₀ + 2 * -1 * (e + g - (c + d))) - α := by
        linear_combination (e + g - (c + d)) * h2
      rw [harg]
      simp only [div_eq_mul_inv _ (omega _ _ _ _ _)]
      refine key _ _ _ _ _ _ _ _ ?_
      rw [show ((N / 2 + 1 : ℕ) : ZMod N) = half N from rfl]
      subst h
      linear_combination (-((a + b - (e + g)) * (γ - α)) + α * (e - d)) * h2
    · simp

end SpineCalculus.Dilogarithm
