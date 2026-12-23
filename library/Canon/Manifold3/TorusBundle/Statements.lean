/-
Torus bundles and their Reshetikhin–Turaev invariants: statements.
-/
import Canon.Bordism.Basic
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.SolGeometry
import Canon.Manifold3.TorusBundle
import Canon.NumberTheory.ModularForms.RademacherPsi
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.Modular
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Torus bundles not told apart by Reshetikhin–Turaev invariants

* Hyperbolic monodromies with the same `Ψ` that are conjugate modulo every integer give torus
  bundles with equal Reshetikhin–Turaev invariants.
* Torus bundles of hyperbolic monodromies that are conjugate in `GL(2, ℤ)` neither to each
  other nor to each other's inverse are not homeomorphic.
* There are infinitely many pairs of non-homeomorphic hyperbolic torus bundles with equal
  Reshetikhin–Turaev invariants.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Manifold ContDiff

namespace Manifold3

/-- **Congruence-conjugate Anosov monodromies give equal Reshetikhin–Turaev invariants.**

* Every `A` in `SL(2, ℤ)` has a closed oriented 3-manifold as its torus bundle `M_A`, the
  mapping torus `T² × [0, 1] / (A x, 0) ∼ (x, 1)` with the product orientation.
* For a hyperbolic `A = (a b; c d)`, one with `|tr A| > 2`, neither `c` nor `a + d` is zero, and
  Rademacher's `Ψ(A)` is an integer and is unchanged by conjugation in `SL(2, ℤ)`.
* Let `C` be a modular category over `ℂ` with twist `θ` and `D` a square root of its dimension.
  Every closed oriented 3-manifold has exactly one Reshetikhin–Turaev invariant for `C` and `D`,
  and manifolds related by an orientation-preserving homeomorphism have the same one.
* If `A` and `B` are hyperbolic, `Ψ(A) = Ψ(B)`, and for every `n ≥ 2` the reductions of `A` and
  `B` are conjugate in `SL(2, ℤ/nℤ)`, then `M_A` and `M_B` have the same invariant.

Catalogue: qt-thm-w-congruence-conjugate-anosov-monodromies-give-equ
First proved or stated (we believe): Funar (2011), Torus bundles not distinguished by TQFT invariants; Dong, Lin, Ng (2012), Congruence property in conformal field theory [congruence property for all modular categories]. -/
theorem isInvariant_torusBundle_eq_of_rademacherPsi_eq :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation) ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      A 1 0 ≠ 0 ∧ A 0 0 + A 1 1 ≠ 0 ∧
      (∃ m : ℤ, Matrix.SpecialLinearGroup.rademacherPsi A = m) ∧
      ∀ P : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        Matrix.SpecialLinearGroup.rademacherPsi (P * A * P⁻¹) =
          Matrix.SpecialLinearGroup.rademacherPsi A) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RigidCategory C] [HasFiniteBiproducts C] (θ : 𝟭 C ≅ 𝟭 C),
      IsModular ℂ θ → ∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
      (∀ M : BordismB.ClosedOrientedManifold 3,
        ∃! z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z) ∧
      (∀ M M' : BordismB.ClosedOrientedManifold 3,
        (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
        ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z ↔
          ReshetikhinTuraev.IsInvariant ℂ θ D M'.carrier M'.orientation z) ∧
      ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
        2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)| →
        Matrix.SpecialLinearGroup.rademacherPsi A = Matrix.SpecialLinearGroup.rademacherPsi B →
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) →
        ∀ MA MB : BordismB.ClosedOrientedManifold 3,
          IsTorusBundle A MA.orientation → IsTorusBundle B MB.orientation →
          ∃ τ : ℂ,
            ReshetikhinTuraev.IsInvariant ℂ θ D MA.carrier MA.orientation τ ∧
            ReshetikhinTuraev.IsInvariant ℂ θ D MB.carrier MB.orientation τ :=
  sorry

/-- **Sol torus bundles with inequivalent hyperbolic monodromies are not homeomorphic.**

For a hyperbolic `A` in `SL(2, ℤ)`, one with `|tr A| > 2`, the torus bundle `M_A` is a closed
orientable 3-manifold carrying Sol geometry. If `A` and `B` are hyperbolic and no matrix in `GL(2, ℤ)` conjugates `A`
to `B` or `A` to `B⁻¹`, then `M_A` and `M_B` are not homeomorphic.

Catalogue: qt-thm-w-sol-torus-bundles-with-inequivalent-hyperbolic-m
First proved or stated (we believe): Poincaré (1892), Sur l'Analysis situs [original statement]; Ghys, Sergiescu (1980), Stabilité et conjugaison différentiable pour certains feuilletages [sketch of proof]; Barbot (1990), Extensions de Z⊕Z par Z [full details, unpublished]. -/
theorem not_nonempty_homeomorph_torusBundle_of_not_conj :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      (∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (TorusBundle A ≃ₜ M.carrier)) ∧
        HasSolGeometry (TorusBundle A)) ∧
    ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)| →
      (¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        (P : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
            (B : Matrix (Fin 2) (Fin 2) ℤ)) →
      (¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        (P : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) →
      ¬ Nonempty (TorusBundle A ≃ₜ TorusBundle B) :=
  sorry

/-- **Infinitely many pairs of Sol torus bundles that Reshetikhin–Turaev invariants do not tell
apart.**

Every `A` in `SL(2, ℤ)` has a closed oriented 3-manifold as its torus bundle `M_A`, and for
hyperbolic `A` this bundle carries Sol geometry. There are
sequences `A k`, `B k` of hyperbolic matrices such that, for every `k`:

* for every `n ≥ 2` the reductions of `A k` and `B k` are conjugate in `SL(2, ℤ/nℤ)`;
* `A k` and `B k` are not conjugate in `SL(2, ℤ)`;
* their torus bundles are not homeomorphic;
* for every modular category over `ℂ` and every square root `D` of its dimension, the two
  bundles have the same Reshetikhin–Turaev invariant;

and for `k ≠ l` the unordered pairs of homeomorphism classes of bundles are different.

Catalogue: qt-thm-w-infinitely-many-sol-torus-bundle-pairs-indisting
First proved or stated (we believe): Funar (2011), Torus bundles not distinguished by TQFT invariants; Dong, Lin, Ng (2012), Congruence property in conformal field theory [congruence property for all modular categories]. -/
theorem exists_infinite_torusBundle_pairs_isInvariant_eq :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation) ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      HasSolGeometry (TorusBundle A)) ∧
    ∃ A B : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (∀ k : ℕ,
        2 < |Matrix.trace (A k : Matrix (Fin 2) (Fin 2) ℤ)| ∧
        2 < |Matrix.trace (B k : Matrix (Fin 2) (Fin 2) ℤ)| ∧
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (A k))
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (B k))) ∧
        ¬ IsConj (A k) (B k) ∧
        ¬ Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (B k)) ∧
        ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
          [BraidedCategory C] [RigidCategory C] [HasFiniteBiproducts C] (θ : 𝟭 C ≅ 𝟭 C),
          IsModular ℂ θ → ∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
          ∀ MA MB : BordismB.ClosedOrientedManifold 3,
            IsTorusBundle (A k) MA.orientation → IsTorusBundle (B k) MB.orientation →
            ∃ τ : ℂ, ∀ z : ℂ,
              (ReshetikhinTuraev.IsInvariant ℂ θ D MA.carrier MA.orientation z ↔ z = τ) ∧
              (ReshetikhinTuraev.IsInvariant ℂ θ D MB.carrier MB.orientation z ↔ z = τ)) ∧
      ∀ k l : ℕ, k ≠ l →
        ¬ ((Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (A l)) ∧
              Nonempty (TorusBundle (B k) ≃ₜ TorusBundle (B l))) ∨
            (Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (B l)) ∧
              Nonempty (TorusBundle (B k) ≃ₜ TorusBundle (A l)))) :=
  sorry

end Manifold3
