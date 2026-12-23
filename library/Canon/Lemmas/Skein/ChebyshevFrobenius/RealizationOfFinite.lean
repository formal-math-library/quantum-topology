/-
Realisation of classical shadows and puncture invariants on a punctured surface whose skein
algebra is finite over the image of its Chebyshev-Frobenius homomorphisms.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureLoop
import Canon.Lemmas.Skein.ChebyshevFrobenius.Realization
import Canon.Lemmas.Skein.Peripheral.Independent

/-!
# Realisation of classical shadows and puncture invariants, given finiteness

Let `S` be an oriented punctured surface, of negative Euler characteristic if there is a
puncture, `N` odd and `A ^ N = -1` with `A ^ n ≠ -1` for `0 < n < N`.  Then `A ^ (N ^ 2) = -1`,
there is a Chebyshev-Frobenius homomorphism `Ch` of degree `N` from the skein algebra at `-1` to
the skein algebra at `A`, with central image (`Skein.KCF.exists_algHom_isChebyshevFrobenius_center`),
every puncture has a smooth small loop around it (`Skein.KCF.exists_smooth_isPeripheralLoopAround`)
whose class `P v` is central, and the monomials in the `P v` with exponents `< N` are independent
over the image of `Ch` (`Skein.KCF.injective_sum_mul_peripheral`).  If moreover the skein algebra
at `A` is a finitely generated module over the image of `Ch`, the realisation of
`Skein.KCF.exists_irreducible_isClassicalShadow_of_injective_sum` applies.

## Main results

* `Skein.KCF.exists_irreducible_isClassicalShadow_and_isPunctureInvariant_of_finite`: every
  character and all compatible numbers at the punctures are the classical shadow and the puncture
  invariants of an irreducible finite-dimensional representation, given the finiteness.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **Realisation of classical shadows and puncture invariants, given finiteness.**  Let `ι`
present the oriented surface `S` as a closed surface of genus `g` with `s` points removed, of
negative Euler characteristic if there is a puncture; let `N` be odd and `A ^ N = -1` with
`A ^ n ≠ -1` for `0 < n < N`.  Suppose that, `A ^ 4` being a primitive `N`-th root of unity, the
skein algebra at `A` is a finitely generated module over the image of every Chebyshev-Frobenius
homomorphism of degree `N`.  Then for every character `r` of the fundamental group and all
numbers `p k`, one for each puncture `k`, with `T_N (p k)` minus the trace of `r` on a small loop
around `k`, there is an irreducible representation of the skein algebra at `A` on a
finite-dimensional space with classical shadow `r` and puncture invariants `p k`. -/
theorem exists_irreducible_isClassicalShadow_and_isPunctureInvariant_of_finite
    (o : Manifold.Orientation I S) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    (hχ : (Set.range ι)ᶜ.Nonempty → AlgebraicTopology.eulerCharacteristic S < 0)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    (hfin : IsPrimitiveRoot ((A : ℂ) ^ 4) N →
      ∀ Ch : SkeinAlgebra o ℂ (A ^ N ^ 2) →ₐ[ℂ] SkeinAlgebra o ℂ A,
        IsChebyshevFrobenius N Ch.toLinearMap → Module.Finite Ch.range (SkeinAlgebra o ℂ A))
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    (p : ↥(Set.range ι)ᶜ → ℂ)
    (hp : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      ∃ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ ∧
        (Polynomial.Chebyshev.C ℂ N).eval (p k) = -(r.1 h)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible
          (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V) ∧
        IsClassicalShadow o A ρ r ∧
        ∀ k : ↥(Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι (k : Sbar) (p k) := by
  have hT : Surface.IsOfType S g 0 s := hS.isOfType
  have := hT.t2Space
  have := hT.connectedSpace
  have := hT.boundarylessManifold I
  have hE : Module.finrank ℝ E = 2 := hT.finrank_eq_two I
  -- the roots of unity
  have hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N := by
    refine IsPrimitiveRoot.mk_of_lt _ hN.pos ?_ fun l hl hlN h1 => ?_
    · rw [← pow_mul, mul_comm, pow_mul, hAN]
      norm_num
    · have h2 : (A : ℂ) ^ l * (A : ℂ) ^ l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        exact h1
      rcases mul_self_eq_one_iff.1 h2 with h | h
      · have h3 : (A : ℂ) ^ (N - l) * (A : ℂ) ^ l = (A : ℂ) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hlN.le]
        rw [h, mul_one, hAN] at h3
        exact hmin (N - l) (by omega) (by omega) h3
      · exact hmin l hl hlN h
  have hord : orderOf ((A : ℂ) ^ 2) = N := hA.eq_orderOf.symm
  have hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N := by
    have h := hA.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
    rwa [← pow_mul] at h
  have h2N : (A : ℂ) ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul, hAN]
    norm_num
  have hε : A ^ N ^ 2 = (-1 : ℂˣ) := by
    ext
    rw [Units.val_pow_eq_pow_val, pow_two, pow_mul, hAN, hN.neg_one_pow]
    simp
  have : Fintype ↥(Set.range ι)ᶜ := hS.2.2.1.fintype
  -- one smooth small loop around each puncture, with central class
  have hloop : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) := fun k => by
    obtain ⟨γ₀, hinj₀, hsm₀, himm₀, hint₀, f₀, hf₀, hfC₀, hfV₀, -⟩ :=
      exists_smooth_isPeripheralLoopAround o ι hS k.2 (U := Set.univ) Filter.univ_mem
    exact ⟨γ₀, hinj₀, hsm₀, himm₀, hint₀,
      Surface.isPeripheralLoopAround_iff.2
        ⟨fun h => k.2 (Set.image_subset_range _ _ h), f₀, hf₀, hfC₀, hfV₀⟩⟩
  choose γ₀ hinj₀ hsm₀ himm₀ hint₀ hper₀ using hloop
  let P : ↥(Set.range ι)ᶜ → Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A) :=
    fun k => ⟨curveClass o ℂ A (Set.range (γ₀ k)),
      curveClass_mem_center_of_isPeripheralLoopAround o A ι hS k.2 (γ₀ k) (hinj₀ k) (hsm₀ k)
        (himm₀ k) (hint₀ k) (hper₀ k)⟩
  have hP : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      (P k : SkeinModule (thickenedOrientation o) ℂ A) = curveClass o ℂ A (Set.range γ) :=
    fun k => ⟨γ₀ k, hinj₀ k, hsm₀ k, himm₀ k, hint₀ k, hper₀ k, rfl⟩
  -- the Chebyshev-Frobenius homomorphism, from the skein algebra at `-1`
  obtain ⟨Ch, hCh, hcen, hfin', hinj⟩ :
      ∃ Ch : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ A, IsChebyshevFrobenius N Ch.toLinearMap ∧
        (∀ x, Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)) ∧
        Module.Finite Ch.range (SkeinModule (thickenedOrientation o) ℂ A) ∧
        Function.Injective
          fun x : (↥(Set.range ι)ᶜ → Fin N) →₀ SkeinModule (thickenedOrientation o) ℂ (-1) =>
            x.sum fun a y => Ch y *
              ((∏ v, P v ^ (a v : ℕ) :
                Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)) :
                SkeinModule (thickenedOrientation o) ℂ A) := by
    obtain ⟨Ch, hCh, hcen⟩ := exists_algHom_isChebyshevFrobenius_center hE o A hN.pos hξ h2N
    have h := injective_sum_mul_peripheral o hS hχ hN.pos.ne' Ch hCh P hP
    have hfin' := hfin hξ Ch hCh
    revert Ch
    rw [hε]
    exact fun Ch hCh hcen h hfin' => ⟨Ch, hCh, hcen, hfin', h⟩
  exact exists_irreducible_isClassicalShadow_of_injective_sum o ι hS x₀ A hN.pos.ne' hord Ch
    hCh hcen P hP hinj r p hp

end Skein.KCF
