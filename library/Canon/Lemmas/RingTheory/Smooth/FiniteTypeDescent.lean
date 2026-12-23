import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Finite type descends along smooth covers

Let `W` be smooth and faithfully flat over `B`.  If `W` is of finite type over `R`, then so is `B`
(`Algebra.FiniteType.of_smooth_of_faithfullyFlat`): `W` comes from an algebra that is smooth over a
finitely generated subalgebra of `B`, and is faithfully flat over a larger one.
-/

universe u

open TensorProduct

/-- **The image of a base change** on spectra. -/
theorem PrimeSpectrum.mem_range_comap_tensorProduct {R A S : Type*} [CommRing R] [CommRing A]
    [CommRing S] [Algebra R A] [Algebra R S] {p : PrimeSpectrum A}
    (h : comap (algebraMap R A) p ∈ Set.range (comap (algebraMap R S))) :
    p ∈ Set.range (comap (algebraMap A (A ⊗[R] S))) := by
  let K := (comap (algebraMap R A) p).asIdeal.ResidueField
  let K' := p.asIdeal.ResidueField
  let f : K →ₐ[R] K' := Ideal.ResidueField.mapₐ _ _ (Algebra.ofId R A) rfl
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower R K K' := .of_algHom f
  rw [← nontrivial_iff_mem_rangeComap] at h ⊢
  have h' : Nontrivial (K' ⊗[K] (K ⊗[R] S)) := inferInstance
  exact ((AlgebraTensorModule.cancelBaseChange R A A K' S).toEquiv.trans
    (AlgebraTensorModule.cancelBaseChange R K K K' S).toEquiv.symm).nontrivial

/-- **Finite type descends along smooth covers**: let `W` be smooth and faithfully flat over `B`.
If `W` is of finite type over `R`, then so is `B`. -/
theorem Algebra.FiniteType.of_smooth_of_faithfullyFlat (R B W : Type u) [CommRing R]
    [CommRing B] [CommRing W] [Algebra R B] [Algebra B W] [Algebra R W]
    [IsScalarTower R B W] [Algebra.Smooth B W] [Module.FaithfullyFlat B W]
    [Algebra.FiniteType R W] : Algebra.FiniteType R B := by
  obtain ⟨B₀, W₀, _, _, hB₀, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg R B W
  have : Algebra.FiniteType R B₀ := B₀.fg_iff_finiteType.1 hB₀
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := B₀)
      (S := W₀)).isOpen_range.isClosed_compl
  have hIB : (1 : B) ∈ I.map (algebraMap B₀ B) := by
    rw [← Ideal.eq_top_iff_one]
    by_contra h
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := B) (B := W)
      ⟨m, hm.isPrime⟩
    let g : W₀ →+* W := e.symm.toRingEquiv.toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom
    have hg : g.comp (algebraMap B₀ W₀) = (algebraMap B W).comp (algebraMap B₀ B) := by
      ext x
      change e.symm (1 ⊗ₜ algebraMap B₀ W₀ x) = algebraMap B W (algebraMap B₀ B x)
      rw [← e.symm.commutes, Algebra.algebraMap_eq_smul_one x, ← TensorProduct.smul_tmul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one x]
      rfl
    have h₀ : PrimeSpectrum.comap (algebraMap B₀ B) ⟨m, hm.isPrime⟩ ∈ PrimeSpectrum.zeroLocus I :=
      (PrimeSpectrum.mem_zeroLocus _ _).2 (Ideal.map_le_iff_le_comap.1 hIm)
    rw [← hI] at h₀
    refine h₀ ⟨PrimeSpectrum.comap g q, ?_⟩
    rw [← hq, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hg]
  obtain ⟨n, b, a, hba⟩ := Submodule.mem_span_set'.1 hIB
  let B₁ := Algebra.adjoin B₀ (Set.range b)
  have hIB₁ : (1 : B₁) ∈ I.map (algebraMap B₀ B₁) := by
    choose c hc hca using fun i => (a i).2
    have h : ∑ i, (⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : B₁) * algebraMap B₀ B₁ (c i) = 1 := by
      apply Subtype.ext
      simpa [← hca] using hba
    exact h ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hc i))
  have : Module.FaithfullyFlat B₁ (B₁ ⊗[B₀] W₀) := .of_comap_surjective fun p =>
    PrimeSpectrum.mem_range_comap_tensorProduct <| by
      by_contra h
      have h' := Set.mem_compl h
      rw [hI] at h'
      exact p.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2
        (Ideal.map_le_iff_le_comap.2 ((PrimeSpectrum.mem_zeroLocus _ _).1 h') hIB₁))
  have : Algebra.FiniteType (B₁ ⊗[B₀] W₀) ((B₁ ⊗[B₀] W₀) ⊗[B₁] B) := by
    have : Algebra.FiniteType R ((B₁ ⊗[B₀] W₀) ⊗[B₁] B) :=
      .equiv ‹Algebra.FiniteType R W› (((e.trans
        (Algebra.TensorProduct.cancelBaseChange B₀ B₁ B B W₀).symm).restrictScalars R).trans
        ((Algebra.TensorProduct.comm B₁ (B₁ ⊗[B₀] W₀) B).restrictScalars R).symm)
    exact .of_restrictScalars_finiteType R _ _
  have h₁ : Algebra.FiniteType B₁ B :=
    Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat (B₁ ⊗[B₀] W₀)
  have h₂ : Algebra.FiniteType B₀ B₁ := .adjoin_of_finite (Set.finite_range b)
  exact (‹Algebra.FiniteType R B₀›.trans h₂).trans h₁
