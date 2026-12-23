import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# First homology of the cyclic quotients of the three-sphere

Let `f` be a quotient map of the unit sphere of `ℂ²` onto a space `X` whose fibres are the orbits
of `(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity and `m` coprime to `n`;
the lens space `L(n, m)` with its projection is such a space.  Its fundamental group is cyclic of
order `n` (`Manifold3.ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic`), so by the
Hurewicz theorem its first singular homology with coefficients in a commutative ring `R` is
`R ⊗ ℤ/n`: a torsion group for `R = ℤ`, and a line over `ℤ/2` for `R = ℤ/2` and `n = 2`.
-/

universe v u

open Metric Topology TensorProduct

namespace Hurewicz

variable {X : Type u} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {n : ℕ} {m : ℤ} {R : Type v} [CommRing R] {A₀ : ModuleCat.{max u v} R}

/-- The first singular homology, with coefficients in a free module of rank one over `R`, of a
cyclic quotient of order `n` of the unit sphere of `ℂ²` is `R ⊗ ℤ/n`. -/
theorem nonempty_homologyOne_linearEquiv_of_cyclic (φ : A₀ ≃ₗ[R] R) (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of X)) ≃ₗ[R] R ⊗[ℤ] ZMod n) := by
  have := Manifold3.ComplexSphere.simplyConnectedSpace
  have : PathConnectedSpace X := hf.surjective.pathConnectedSpace hf.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨e⟩ := Manifold3.ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic hf hζ hn hm
    hfib x
  exact ⟨homologyOneEquivOfMulEquiv φ x e⟩

/-- The first integral singular homology group of a cyclic quotient of order `n` of the unit
sphere of `ℂ²` is cyclic of order `n`. -/
theorem nonempty_homologyOne_linearEquiv_zmod_of_cyclic {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of X)) ≃ₗ[ℤ] ZMod n) := by
  obtain ⟨e⟩ := nonempty_homologyOne_linearEquiv_of_cyclic ψ hf hζ hn hm hfib
  exact ⟨e.trans (TensorProduct.lid ℤ (ZMod n))⟩

/-- The first integral singular homology group of a cyclic quotient of the unit sphere of `ℂ²`
is a torsion group: its rank is zero. -/
theorem finrank_homologyOne_of_cyclic {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ)
    (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    Module.finrank ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      B₀).obj (TopCat.of X)) = 0 := by
  obtain ⟨e⟩ := nonempty_homologyOne_linearEquiv_zmod_of_cyclic ψ hf hζ hn hm hfib
  rw [e.finrank_eq]
  refine Module.finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.2 fun z => ⟨n, ?_, ?_⟩)
  · exact_mod_cast hn.ne'
  · rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- The first singular homology with coefficients in `ℤ/2` of a cyclic quotient of order two of
the unit sphere of `ℂ²` does not vanish: its dimension over `ℤ/2` is not zero. -/
theorem finrank_homologyOne_zmod_two_of_cyclic_ne_zero {A₀ : ModuleCat.{u} (ZMod 2)}
    (φ : A₀ ≃ₗ[ZMod 2] ZMod 2) (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ 2)
    (hm : IsCoprime ((2 : ℕ) : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} (ZMod 2))
      1).obj A₀).obj (TopCat.of X)) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_homologyOne_linearEquiv_of_cyclic φ hf hζ two_pos hm hfib
  rw [e.finrank_eq]
  have hne : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2)) ≠ 0 := fun h => by
    have h1 := congrArg (LinearMap.mul' ℤ (ZMod 2)) h
    rw [LinearMap.mul'_apply, map_zero, mul_one] at h1
    exact one_ne_zero h1
  have : Nontrivial (ZMod 2 ⊗[ℤ] ZMod 2) := ⟨⟨_, _, hne⟩⟩
  exact (Module.finrank_pos (R := ZMod 2) (M := ZMod 2 ⊗[ℤ] ZMod 2)).ne'

end Hurewicz
