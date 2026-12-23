import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Extending the scalars of Serre's Lie algebras

The Lie algebra of a Cartan matrix over a commutative ring `K` maps to the one over a `K`-algebra
`k`, sending generators to generators, and its image spans.

## Main results

* `Canon.SerreBaseChange.exists_baseChange`
-/

noncomputable section

namespace Canon.SerreBaseChange

open CartanMatrix

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The quotient map onto the Lie algebra of a Cartan matrix. -/
def mkHom (R : Type*) [CommRing R] :
    FreeLieAlgebra R (Generators I) →ₗ⁅R⁆ Matrix.ToLieAlgebra R A :=
  { (Relations.toIdeal R A).toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

theorem mkHom_apply_eq_zero (R : Type*) [CommRing R] {x : FreeLieAlgebra R (Generators I)}
    (h : x ∈ Relations.toSet R A) : mkHom A R x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (LieSubmodule.subset_lieSpan h)

/-- The Lie algebra over `k` receives the one over `K`: an additive bracket-preserving map sending
generators to generators, semilinear over `K → k`, with spanning image. -/
theorem exists_baseChange (K k : Type*) [CommRing K] [CommRing k] [Algebra K k] :
    ∃ j : Matrix.ToLieAlgebra K A → Matrix.ToLieAlgebra k A,
      (∀ x y, j (x + y) = j x + j y) ∧
      (∀ (r : K) x, j (r • x) = algebraMap K k r • j x) ∧
      (∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) ∧
      Submodule.span k (Set.range j) = ⊤ ∧
      ∀ a : Generators I, j (mkHom A K (FreeLieAlgebra.of K a)) =
        mkHom A k (FreeLieAlgebra.of k a) := by
  let _ : Module K (Matrix.ToLieAlgebra k A) := Module.compHom _ (algebraMap K k)
  let _ : LieAlgebra K (Matrix.ToLieAlgebra k A) :=
    { lie_smul := fun r x y => lie_smul (algebraMap K k r) x y }
  let φ : FreeLieAlgebra K (Generators I) →ₗ⁅K⁆ Matrix.ToLieAlgebra k A :=
    FreeLieAlgebra.lift K fun a => mkHom A k (FreeLieAlgebra.of k a)
  have hφ : ∀ a, φ (FreeLieAlgebra.of K a) = mkHom A k (FreeLieAlgebra.of k a) := fun a =>
    FreeLieAlgebra.lift_of_apply _ _
  have hpow : ∀ (n : ℕ) (a : Generators I) (x : FreeLieAlgebra K (Generators I))
      (y : FreeLieAlgebra k (Generators I)), φ x = mkHom A k y →
      φ ((LieAlgebra.ad K _ (FreeLieAlgebra.of K a) ^ n) x) =
        mkHom A k ((LieAlgebra.ad k _ (FreeLieAlgebra.of k a) ^ n) y) := fun n => by
    induction n with
    | zero => intro a x y h; simpa using h
    | succ n ih =>
      intro a x y h
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
      exact ih a _ _ (by simp [hφ, h])
  have hrel : ∀ x ∈ Relations.toSet K A, φ x = 0 := by
    intro x hx
    simp only [Relations.toSet, Set.mem_union, Set.mem_range, Prod.exists] at hx
    have z : ∀ {y}, y ∈ Relations.toSet k A → mkHom A k y = 0 := fun h => mkHom_apply_eq_zero A k h
    rcases hx with ((((⟨i, l, rfl⟩ | ⟨i, l, rfl⟩) | ⟨i, l, rfl⟩) | ⟨i, l, rfl⟩) | ⟨i, l, rfl⟩) |
      ⟨i, l, rfl⟩
    · rw [← z (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, l), rfl⟩)))))]
      simp [Relations.HH, hφ]
    · rw [← z (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, l), rfl⟩)))))]
      rcases eq_or_ne i l with rfl | h
      · simp [Relations.EF, hφ]
      · simp [Relations.EF, hφ, h]
    · rw [← z (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, l), rfl⟩))))]
      simp [Relations.HE, hφ]
    · rw [← z (Or.inl (Or.inl (Or.inr ⟨(i, l), rfl⟩)))]
      simp [Relations.HF, hφ]
    · rw [← z (Or.inl (Or.inr ⟨(i, l), rfl⟩))]
      exact hpow _ _ _ _ (by simp [hφ])
    · rw [← z (Or.inr ⟨(i, l), rfl⟩)]
      exact hpow _ _ _ _ (by simp [hφ])
  have hker : Relations.toIdeal K A ≤ φ.ker :=
    LieSubmodule.lieSpan_le.2 fun x hx => LieHom.mem_ker.2 (hrel x hx)
  let j : Matrix.ToLieAlgebra K A →ₗ[K] Matrix.ToLieAlgebra k A :=
    (Relations.toIdeal K A).toSubmodule.liftQ φ.toLinearMap fun x hx => LieHom.mem_ker.1 (hker hx)
  have hj : ∀ x, j (mkHom A K x) = φ x := fun _ => rfl
  have hsurj : Function.Surjective (mkHom A K) := Submodule.mkQ_surjective _
  have hlie : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆ := fun x y => by
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← LieHom.map_lie, hj, hj, hj, LieHom.map_lie]
  refine ⟨j, fun x y => map_add j x y, fun r x => map_smul j r x, hlie, ?_,
    fun a => (hj _).trans (hφ a)⟩
  let S : LieSubalgebra k (Matrix.ToLieAlgebra k A) :=
    { Submodule.span k (Set.range j) with
      lie_mem' := fun {x y} hx hy => by
        change ⁅x, y⁆ ∈ Submodule.span k (Set.range j)
        induction hx using Submodule.span_induction with
        | mem x hx =>
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨x, rfl⟩ := hx
            obtain ⟨y, rfl⟩ := hy
            exact Submodule.subset_span ⟨⁅x, y⁆, hlie x y⟩
          | zero => simp
          | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
          | smul r y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ r hy
        | zero => simp
        | add x z _ _ hx hz => rw [add_lie]; exact add_mem hx hz
        | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx }
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨b, rfl⟩ : ∃ b, mkHom A k b = y := Submodule.mkQ_surjective _ y
  let ψ : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ S := FreeLieAlgebra.lift k fun a =>
    ⟨mkHom A k (FreeLieAlgebra.of k a),
      Submodule.subset_span ⟨mkHom A K (FreeLieAlgebra.of K a), (hj _).trans (hφ a)⟩⟩
  have : S.incl.comp ψ = mkHom A k := FreeLieAlgebra.hom_ext fun a => by simp [ψ]
  rw [← this]
  exact (ψ b).2

end Canon.SerreBaseChange

end
