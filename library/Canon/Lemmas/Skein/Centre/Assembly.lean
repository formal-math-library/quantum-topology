/-
The centre and the Azumaya locus of the skein algebra of a closed surface at a root of unity:
assembly.
-/
import Canon.Lemmas.Skein.Centre.CharacterIso
import Canon.Lemmas.Skein.Centre.RootOrder
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.Uniqueness
import Canon.Lemmas.Unicity.AzumayaLocus
import Canon.RingTheory.AlmostAzumaya
import Canon.RingTheory.AzumayaLocus
import Canon.Skein.ChebyshevFrobeniusB
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The centre of the skein algebra of a closed surface at a root of unity: assembly

Let `S` be a closed oriented surface, `ζ` a complex root of unity whose order is not divisible by
`4`, `N` the order of `ζ ^ 4` and `ε = ζ ^ (N ^ 2)`.  This file assembles the statement on the
centre and the Azumaya locus of the skein algebra `K_ζ(S)` from two facts about the surface:

* every Chebyshev–Frobenius homomorphism `K_ε(S) → K_ζ(S)` of level `N` is injective and its
  image contains the centre of `K_ζ(S)`;
* `K_ζ(S)` is affine almost Azumaya.

The rest is proved here: `ε` is `1` or `-1` since `ζ ^ (2 N) = 1`; the skein algebra at `ε` is
commutative and isomorphic to the coordinate ring of the character variety, by the isomorphisms
of `Skein.SkeinAlgebra.commutative_and_exists_algEquiv_characterCoordinateRing`; a
Chebyshev–Frobenius homomorphism exists, and its image is central because `ζ ^ (2 N) = 1`; and
the Azumaya locus of an affine almost Azumaya algebra over `ℂ` is open, dense and not empty.

## Main results

* `Skein.SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_of_forall_injective`: the
  statement, from the two facts.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The centre and the Azumaya locus of the skein algebra of a closed surface, from the
injectivity of the Chebyshev–Frobenius homomorphism and the description of the centre.**  Let `S`
be a closed oriented surface, `ζ` a complex root of unity whose order is not divisible by `4`,
`N` the order of `ζ ^ 4` and `ε = ζ ^ (N ^ 2)`.  Suppose that every Chebyshev–Frobenius
homomorphism `K_ε(S) → K_ζ(S)` of level `N` is injective with every central element of `K_ζ(S)`
in its image, and that `K_ζ(S)` is affine almost Azumaya.  Then: `ε` is `1` or `-1`; `K_ε(S)` is
commutative and isomorphic to the coordinate ring of the character variety of `S`, with the
trace formulas for `ε = -1` and, for `ε = 1`, for every spin structure; a Chebyshev–Frobenius
homomorphism `Ch` exists; for every isomorphism `ψ` and every such `Ch` the homomorphism
`Ch ∘ ψ⁻¹` is injective with image the whole centre of `K_ζ(S)`; and the Azumaya locus of
`K_ζ(S)` is open, dense and not empty. -/
theorem SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_of_forall_injective
    [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] (o : Manifold.Orientation I S)
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (x₀ : S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h4 : ¬ 4 ∣ orderOf ζ) {N : ℕ} (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2))
    (hCh : ∀ Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius N Ch.toLinearMap → Function.Injective Ch ∧
        Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) ≤ Ch.range)
    (hA : IsAffineAlmostAzumaya ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) :
    (ε = 1 ∨ ε = -1) ∧
    (∀ a b : SkeinModule (thickenedOrientation o) ℂ ε, a * b = b * a) ∧
    (∃ ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
      ε = -1 → ∀ c : C(Circle, S), Function.Injective c →
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0) →
        ∀ γ : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop γ c →
          (ψ (curveClass o ℂ ε (Set.range c)) :
              CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
            -CharacterVariety.traceFunction γ) ∧
    (ε = 1 → ∀ (v₀ : Manifold.PuncturedTangentBundle I S) (ξ : Surface.SpinStructureB I S v₀),
      ∃ ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
          CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
        ∀ c : C(Circle, S), Function.Injective c →
          ∀ (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)))
            (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
            (γ : FundamentalGroup S x₀)
            (h : FundamentalGroup (Manifold.PuncturedTangentBundle I S) v₀),
            FundamentalGroup.RepresentsLoop γ c →
            FundamentalGroup.RepresentsLoop h
              (Manifold.PuncturedTangentBundle.tangentLift c hc hreg) →
            (ψ (curveClass o ℂ ε (Set.range c)) :
                CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
              ((ξ.toMonoidHom h : ℤˣ) : ℤ) • CharacterVariety.traceFunction γ) ∧
    (∃ Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius N Ch.toLinearMap) ∧
    (∀ (ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀))
      (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ),
      IsChebyshevFrobenius N Ch.toLinearMap →
      Function.Injective (Ch.comp ψ.symm.toAlgHom) ∧
      (Ch.comp ψ.symm.toAlgHom).range =
        Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    IsOpen (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    Dense (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)).Nonempty := by
  have hE : Module.finrank ℝ E = 2 := Fact.out
  have := hS.t2Space
  have := hS.boundarylessManifold I
  -- the level and the root of unity
  have hN0 : 0 < N := by
    rw [hN]
    exact (hζ.pow (n := 4)).orderOf_pos
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N := by
    have h := IsPrimitiveRoot.orderOf (ζ ^ 4)
    rwa [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val, ← hN] at h
  have h2N : ζ ^ (2 * N) = 1 := by
    rw [hN]
    exact pow_two_mul_orderOf_pow_four hζ h4
  have hε2 : ε = 1 ∨ ε = -1 := by
    have h2 : (ε : ℂ) * ε = 1 := by
      rw [← Units.val_mul, Units.val_eq_one, hε, ← pow_add, ← two_mul, sq, ← mul_assoc, pow_mul,
        h2N, one_pow]
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  obtain ⟨hcomm, hψ, hspin⟩ :=
    SkeinAlgebra.commutative_and_exists_algEquiv_characterCoordinateRing o hS x₀ hε2
  refine ⟨hε2, hcomm, hψ, hspin, ?_, fun ψ Ch hCh' => ?_,
    Unicity.isOpen_dense_nonempty_azumayaLocus ℂ hA⟩
  · subst hε
    exact KCF.exists_algHom_isChebyshevFrobenius hE o ζ hN0 hprim
  · obtain ⟨hinj, hcen⟩ := hCh Ch hCh'
    refine ⟨hinj.comp ψ.symm.injective, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      subst hε
      exact KCF.mem_center_of_isChebyshevFrobenius hE o ζ hN0 hprim
        (by rw [← Units.val_pow_eq_pow_val, h2N, Units.val_one]) hCh' _
    · intro z hz
      obtain ⟨x, rfl⟩ := hcen hz
      exact ⟨ψ x, congrArg Ch (ψ.symm_apply_apply x)⟩

end Skein
