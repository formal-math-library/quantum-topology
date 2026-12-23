/-
Change of basis at a vertex of a quiver by derivations, and divided powers that act through them.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusAction

/-!
# Derivations that change the basis

Root vectors of `𝔤𝔩_(d v)` act on functions with coordinate matrices by derivations, which take
these matrices to their commutators with matrix units at `v`.

## Main result

* `Supplements.exists_derivation_of_isNaturalAction`: operators that act as divided powers of root
  vectors through quantum Frobenius do so as divided powers of these derivations.
-/

noncomputable section

universe u v

namespace Supplements

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] {ℓ : ℕ} {Z A : Type*}
  [CommRing Z] [Algebra ℂ Z] [Ring A] [Algebra ℂ A] {G : Q.MatrixFamily d Z}
  {σ : GlModuleAlgebra d Z} {φ : Z →ₐ[ℂ] A}

/-- The derivation by which an element of the Lie algebra of `GL_N` acts. -/
def lieDerivation {N : ℕ} (σ : Bialgebra.ModuleAlgebra ℂ ((gl N).envelopingAlgebra ℂ) Z)
    (x : (gl N).lieAlgebra ℂ) : Derivation ℂ Z Z :=
  Derivation.mk' (σ.act (envelopingAlgebra.ι _ ℂ x)) fun a b =>
    (act_ι_mul σ x a b).trans (by rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm b])

/-- Operators `E n` and `F n` that act on the values of `φ` as the divided powers `e_p^(n/ℓ)` and
`f_p^(n/ℓ)` of root vectors act as those of derivations, which take each coordinate matrix to its
commutator with a matrix unit. -/
theorem exists_derivation_of_isNaturalAction (hσ : IsNaturalAction G σ) {v : Q.I₀}
    {p : Fin (d v - 1)} {E F : ℕ → Module.End ℂ A}
    (hE : ∀ n z, E n (φ z) = if ℓ ∣ n then
      φ ((σ.atVertex v).act (envelopingAlgebra.E (gl (d v)) ℂ p (n / ℓ)) z) else 0)
    (hF : ∀ n z, F n (φ z) = if ℓ ∣ n then
      φ ((σ.atVertex v).act (envelopingAlgebra.F (gl (d v)) ℂ p (n / ℓ)) z) else 0) :
    ∃ e f : Derivation ℂ Z Z,
      (∀ x, (G x).map e = commStep (vertexStep d v (p + 1) p _) (vertexStep d v (p + 1) p _) (G x) ∧
        (G x).map f = commStep (vertexStep d v p (p + 1) _) (vertexStep d v p (p + 1) _) (G x)) ∧
      ∀ n z, E n (φ z) = frobeniusPower ℓ φ e n z ∧ F n (φ z) = frobeniusPower ℓ φ f n z := by
  refine ⟨lieDerivation (σ.atVertex v) (lieAlgebra.e _ ℂ p),
    lieDerivation (σ.atVertex v) (lieAlgebra.f _ ℂ p),
    fun x => ⟨natural_act_e hσ v x p, natural_act_f hσ v x p⟩, fun n z => ⟨?_, ?_⟩⟩
  · rw [hE, frobeniusPower]
    split_ifs
    · rw [envelopingAlgebra.E, map_smul, map_pow]
      rfl
    · rfl
  · rw [hF, frobeniusPower]
    split_ifs
    · rw [envelopingAlgebra.F, map_smul, map_pow]
      rfl
    · rfl

end Supplements

end
