import Canon.Lemmas.Convexity.IntegralKernel
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly
import Canon.Manifold3.ThurstonSeminorm.Statements

/-!
# The proof of `Manifold3.existsUnique_thurstonSeminorm_proved`

## Main results

* `Manifold3.existsUnique_thurstonSeminorm_proved`
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **The Thurston seminorm.**

Route: Thurston's proof of Theorem 1. A dual surface is
`Manifold3.thurstonNormOfHom_ne_top_of_compact` (Sard); linearity on rays is
`Manifold3.norm_zpow_of_subadditive` (a surface dual to a multiple falls into parallel parts,
`Manifold3.natCast_mul_norm_le_norm_pow`); the triangle inequality is
`Manifold3.thurstonNormOfHom_mul_le`, the cut and paste along double curves
`Manifold3.DoubleSum.exists_sheet_mul`; the extension to real classes is
`Manifold3.exists_finset_thurstonSeminorm`; the null space is spanned by lattice classes by
`Submodule.mem_span_lattice_of_forall_eq_zero`; duality is
`Manifold3.exists_linearEquiv_isRealLefschetzDual`. Departures: surfaces are read as regular fibres
of maps to the circle and cut in a side model without boundary; disc and sphere pieces are removed
by compressions inside that model and the boundary may be any surface, the manifold reducible; the
extension is the maximum of finitely many integral functionals, so that neither continuity nor
approximation by lattice points is needed. -/
theorem existsUnique_thurstonSeminorm_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (x₀ : N) :
    (∀ φ : IntegralFirstCohomology N x₀, thurstonNormOfHom φ ≠ ⊤) ∧
    (∀ (n : ℤ) (φ ψ : IntegralFirstCohomology N x₀),
      thurstonNormOfHom (φ ^ n) = n.natAbs * thurstonNormOfHom φ ∧
        thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ) ∧
    (Function.Injective (fun φ : IntegralFirstCohomology N x₀ => realClass φ) ∧
      ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (RealFirstCohomology N x₀)),
        Set.range (fun φ : IntegralFirstCohomology N x₀ => realClass φ) =
          Submodule.span ℤ (Set.range b)) ∧
    ∃ p : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology N x₀), IsThurstonSeminorm q → q = p) ∧
      (∀ (t : ℝ) (v : RealFirstCohomology N x₀), 0 ≤ t → p (t • v) = t * p v) ∧
      p ⁻¹' {0} = Submodule.span ℝ ((fun φ : IntegralFirstCohomology N x₀ => realClass φ) ''
        {φ | thurstonNormOfHom φ = 0}) ∧
      ∃ D : RealFirstCohomology N x₀ ≃ₗ[ℝ]
          AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N) ((𝓡∂ 3).boundary N)
            (Set.subset_univ _) 2,
        (∀ v z, IsRealLefschetzDual o v z ↔ D v = z) ∧
          ∃ q : Seminorm ℝ (AlgebraicTopology.relativeHomology ℝ (Set.univ : Set N)
            ((𝓡∂ 3).boundary N) (Set.subset_univ _) 2), ∀ v, q (D v) = p v :=
  by
  have hadd := thurstonNormOfHom_mul_le (x₀ := x₀) o
  obtain ⟨hfin, hmul, ⟨hinj, d, b, hb⟩, p, hT, huniq, hray, hD⟩ :=
    exists_thurstonSeminorm_of_subadditive o x₀ hadd
  obtain ⟨S, hS, -, -, p', hp', hT', -, -, -, hint, -, -⟩ :=
    exists_rational_ball_of_subadditive o x₀ hadd
  obtain rfl := huniq p' hT'
  refine ⟨hfin, hmul, ⟨hinj, d, b, hb⟩, p', hT, huniq, hray, ?_, hD⟩
  have hzero : ∀ v, p' v = 0 ↔ ∀ β ∈ S, kroneckerPairing v β = 0 := fun v => by
    refine ⟨fun h β hβ => abs_nonpos_iff.1 ?_, fun h => le_antisymm ?_ (apply_nonneg p' v)⟩
    · rw [← h, hp']
      exact Finset.le_sup' (fun β => |kroneckerPairing v β|) hβ
    · rw [hp']
      exact Finset.sup'_le hS _ fun β hβ => by rw [h β hβ, abs_zero]
  refine Set.Subset.antisymm (fun v hv => ?_) ?_
  · have hker := (hzero v).1 (Set.mem_singleton_iff.1 hv)
    refine Submodule.span_mono ?_ (Submodule.mem_span_lattice_of_forall_eq_zero b
      (fun β : S => kroneckerPairing.flip β.1) (fun β i => ?_) fun β => hker β.1 β.2)
    · rintro w ⟨hw, hwβ⟩
      obtain ⟨φ, rfl⟩ : w ∈ Set.range (realClass (X := N) (x₀ := x₀)) := hb ▸ hw
      obtain ⟨m, hm, hpm⟩ := hT φ
      refine ⟨φ, ?_, rfl⟩
      rw [(hzero _).2 fun β hβ => hwβ ⟨β, hβ⟩] at hpm
      rw [Set.mem_ofPred_eq, hm, show m = 0 by exact_mod_cast hpm.symm, Nat.cast_zero]
    · obtain ⟨φ, hφ⟩ : b i ∈ Set.range (realClass (X := N) (x₀ := x₀)) :=
        hb ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨n, hn⟩ := hint β.1 β.2 φ
      exact ⟨n, by rw [← hφ]; exact hn⟩
  · intro v hv
    rw [SetLike.mem_coe] at hv
    rw [Set.mem_preimage, Set.mem_singleton_iff, hzero]
    intro β hβ
    have hle : Submodule.span ℝ ((fun φ : IntegralFirstCohomology N x₀ => realClass φ) ''
        {φ | thurstonNormOfHom φ = 0}) ≤ LinearMap.ker (kroneckerPairing.flip β) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨m, hm, hpm⟩ := hT φ
      rw [Set.mem_ofPred_eq, hm, Nat.cast_eq_zero] at hφ
      rw [hφ, Nat.cast_zero] at hpm
      exact (hzero _).1 hpm β hβ
    exact hle hv

end Manifold3
