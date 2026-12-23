import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.TensorPrime
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Étale covers come from a finite level

An étale cover `A → B` of an algebra over a Noetherian ring `k` is the base change of an étale cover
of a `k`-algebra of finite type.
-/

universe u

open TensorProduct

namespace StatementNotions.EtaleCohomology

/-- An étale algebra that becomes faithfully flat over a bigger ring does so over a subring of
finite type. -/
lemma exists_fg_faithfullyFlat (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [IsNoetherianRing R] [Algebra R A] [Algebra R B] [Algebra.Etale R B]
    [Module.FaithfullyFlat A (A ⊗[R] B)] :
    ∃ S : Subalgebra R A, S.FG ∧ (algebraMap S (S ⊗[R] B)).FaithfullyFlat := by
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R B))) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hU.isClosed_compl
  have h1 : I.map (algebraMap R A) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := A ⊗[R] B)
      ⟨m, hm.isPrime⟩
    have h2 : PrimeSpectrum.comap (algebraMap R A) ⟨m, hm.isPrime⟩ ∈
      PrimeSpectrum.zeroLocus (I : Set R) := Ideal.map_le_iff_le_comap.1 hm'
    rw [← hI] at h2
    refine h2 ⟨PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom Q, ?_⟩
    have h3 : (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom.comp
        (algebraMap R B) = (algebraMap A (A ⊗[R] B)).comp (algebraMap R A) :=
      RingHom.ext fun r ↦ (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm
    rw [← hQ, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, h3]
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  obtain ⟨a, ha⟩ : ∃ a : s → A, ∑ i, a i * algebraMap R A i = 1 := by
    rw [← Ideal.mem_span_range_iff_exists_fun, ← Ideal.eq_top_iff_one, ← h1]
    refine ((Ideal.map_span (algebraMap R A) (s : Set R)).trans ?_).symm
    rw [Set.image_eq_range]
    rfl
  refine ⟨Algebra.adjoin R (Set.range a), Subalgebra.fg_def.2 ⟨_, Set.finite_range a, rfl⟩,
    RingHom.faithfullyFlat_algebraMap_iff.2 (.of_comap_surjective fun q ↦ ?_)⟩
  obtain ⟨r, hr⟩ : PrimeSpectrum.comap (algebraMap R (Algebra.adjoin R (Set.range a))) q ∈
      Set.range (PrimeSpectrum.comap (algebraMap R B)) := by
    by_contra h
    have h2 := Set.mem_compl h
    rw [hI] at h2
    refine q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h3 : ∑ i : s, ⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ *
        algebraMap R (Algebra.adjoin R (Set.range a)) i = 1 := Subtype.ext (by simpa using ha)
    rw [← h3]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (h2 (Ideal.subset_span i.2))
  obtain ⟨T, hT, -⟩ := WebsterWilliamson.exists_primeSpectrum_tensorProduct q r hr.symm
  exact ⟨T, hT⟩

/-- Every étale cover of an algebra over a Noetherian ring comes from an étale cover of an algebra
of finite type. -/
lemma exists_finiteType_faithfullyFlat (k : Type u) [CommRing k] [IsNoetherianRing k] (A B : Type u)
    [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra.Etale A B]
    [Module.FaithfullyFlat A B] :
    ∃ (A' B' : Type u) (_ : CommRing A') (_ : CommRing B') (_ : Algebra k A') (_ : Algebra A' A)
      (_ : Algebra A' B') (_ : IsScalarTower k A' A), Algebra.FiniteType k A' ∧
        Algebra.Etale A' B' ∧ Module.FaithfullyFlat A' B' ∧ Nonempty (B ≃ₐ[A] A ⊗[A'] B') := by
  obtain ⟨A₀, B₀, _, _, h₀, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg k A B
  have : Algebra.FiniteType k A₀ := (Subalgebra.fg_iff_finiteType A₀).1 h₀
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing k A₀
  have : Module.FaithfullyFlat A (A ⊗[A₀] B₀) := .of_linearEquiv _ _ e.symm.toLinearEquiv
  obtain ⟨A₁, h₁, h₂⟩ := exists_fg_faithfullyFlat A₀ A B₀
  have : Algebra.FiniteType A₀ A₁ := (Subalgebra.fg_iff_finiteType _).1 h₁
  have : Algebra.FiniteType k A₁ := .trans (S := A₀) inferInstance inferInstance
  refine ⟨A₁, A₁ ⊗[A₀] B₀, _, _, _, _, _, inferInstance, inferInstance, inferInstance,
    RingHom.faithfullyFlat_algebraMap_iff.1 h₂, ⟨?_⟩⟩
  exact e.trans (Algebra.TensorProduct.cancelBaseChange A₀ A₁ A A B₀).symm

end StatementNotions.EtaleCohomology
