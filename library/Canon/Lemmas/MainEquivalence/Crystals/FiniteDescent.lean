import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Canon.Lemmas.MainEquivalence.PrincipalSteps.FlatVanishing

/-!
# Descent of finiteness along covers

A module is finite if its extensions of scalars to flat algebras of finite presentation are finite
and the images of their spectra cover the spectrum of the ring.

## Main results

* `MainEquivalence.finite_of_forall_tensorProduct`
-/

open TensorProduct

namespace MainEquivalence

/-- **Finiteness descends** along flat algebras of finite presentation that reach all primes. -/
theorem finite_of_forall_tensorProduct {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Flat R (S i)] [∀ i, Algebra.FinitePresentation R (S i)]
    (hS : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    (h : ∀ i, Module.Finite (S i) (S i ⊗[R] M)) : Module.Finite R M := by
  obtain ⟨s, hs⟩ := Algebra.exists_finset_range_comap_cover hS
  have h' (i : ι) : ∃ t : Set M, t.Finite ∧
      Submodule.span (S i) ((fun m => (1 : S i) ⊗ₜ[R] m) '' t) = ⊤ := by
    obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := S i) (M := S i ⊗[R] M)
    choose d a m h using fun j => TensorProduct.exists_sum_tmul_eq (x j)
    refine ⟨_, Set.finite_range fun j : Σ j, Fin (d j) => m j.1 j.2, ?_⟩
    rw [eq_top_iff, ← hx, Submodule.span_le, Set.range_subset_iff]
    intro j
    rw [h j]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← mul_one (a j l), ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨⟨j, l⟩, rfl⟩, rfl⟩)
  choose t ht ht' using h'
  let N := Submodule.span R (⋃ i ∈ s, t i)
  have hN : Subsingleton (M ⧸ N) := subsingleton_of_forall_tensorProduct (fun i : s => S i)
    (fun p => let ⟨i, hi, hp⟩ := hs p; ⟨⟨i, hi⟩, hp⟩) fun i => by
      have h₀ : N.mkQ.baseChange (S i) = 0 := LinearMap.ext_on (ht' i) (by
        rintro _ ⟨m, hm, rfl⟩
        have : N.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero N).2
          (Submodule.subset_span (Set.mem_biUnion i.2 hm))
        rw [LinearMap.baseChange_tmul, this, tmul_zero]
        rfl)
      have h₁ : Function.Surjective (N.mkQ.baseChange (S i)) :=
        LinearMap.lTensor_surjective (S i) N.mkQ_surjective
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨y, rfl⟩ := h₁ x
      rw [h₀]
      rfl
  refine ⟨Submodule.Quotient.subsingleton_iff.1 hN ▸ ?_⟩
  exact Submodule.fg_span (s.finite_toSet.biUnion fun i _ => ht i)

end MainEquivalence
