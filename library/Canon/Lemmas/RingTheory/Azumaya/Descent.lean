/-
Faithfully flat descent of Azumaya algebras, and Azumaya algebras near a point.
-/
import Canon.Lemmas.ComplementaryLemmas.CentralSimple.ReducedNorm
import Canon.Lemmas.RingTheory.Azumaya.BaseChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Descent of Azumaya algebras

An algebra that becomes an Azumaya algebra over a faithfully flat extension is one.  An algebra that
becomes an Azumaya algebra over a flat algebra `S` of finite presentation, for example an étale one,
is an Azumaya algebra near each point in the image of the spectrum of `S`.

## Main results

* `IsAzumaya.of_faithfullyFlat`
* `IsAzumaya.exists_away_of_flat`
-/

universe w

open TensorProduct

namespace IsAzumaya

/-- **Azumaya algebras descend along faithfully flat algebras.** -/
theorem of_faithfullyFlat (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Ring A] [Algebra R A] (h : IsAzumaya S (S ⊗[R] A)) :
    IsAzumaya R A := by
  have : Module.Finite R A := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Module.FinitePresentation R A := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A
    have : Module.Finite S (S ⊗[R] f.ker) := by
      have := Module.finitePresentation_of_projective S (S ⊗[R] A)
      have h1 := Module.FinitePresentation.fg_ker (AlgebraTensorModule.lTensor S S f)
        (f.lTensor_surjective S hf)
      have := Module.Finite.iff_fg.2 h1
      exact .equiv (LinearMap.tensorKerEquiv S S f).symm
    have : Module.Finite R f.ker := .of_finite_tensorProduct_of_faithfullyFlat S
    exact Module.finitePresentation_of_surjective f hf (Module.Finite.iff_fg.1 this)
  have : Module.Flat R A := .of_flat_tensorProduct R A S
  have := Module.Flat.projective_of_finitePresentation (R := R) (M := A)
  have : FaithfulSMul R A := by
    refine ⟨fun {x y} h1 => FaithfulSMul.algebraMap_injective R S (FaithfulSMul.eq_of_smul_eq_smul
      (α := S ⊗[R] A) fun z => ?_)⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [smul_add, smul_add, hz, hw]
    | tmul s a => rw [algebraMap_smul, algebraMap_smul, ← tmul_smul, ← tmul_smul, h1]
  refine { bij := ?_ }
  let F := (AlgHom.mulLeftRight R A).toLinearMap
  change Function.Bijective F
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S]
  let E : S ⊗[R] (A ⊗[R] Aᵐᵒᵖ) ≃ₗ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ :=
    (AlgebraTensorModule.distribBaseChange R S A Aᵐᵒᵖ).trans
      (TensorProduct.congr (.refl S _) ((AlgebraTensorModule.congr (.refl S S)
        (MulOpposite.opLinearEquiv R).symm).trans (MulOpposite.opLinearEquiv S)))
  let G := (Module.FinitePresentation.isBaseChange_map R A A S).equiv
  have hG (z) : G (F.lTensor S z) = AlgHom.mulLeftRight S (S ⊗[R] A) (E z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
    | tmul s t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => rw [tmul_add, map_add, map_add, map_add, map_add, hz, hw]
      | tmul a b =>
        refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
          (LinearMap.ext fun x => ?_))
        have h1 : G (s ⊗ₜ F (a ⊗ₜ b)) = s • (F (a ⊗ₜ b)).baseChange S :=
          IsBaseChange.equiv_tmul _ _ _
        change G (s ⊗ₜ F (a ⊗ₜ b)) (1 ⊗ₜ x) =
          AlgHom.mulLeftRight S (S ⊗[R] A) ((s ⊗ₜ a) ⊗ₜ MulOpposite.op (1 ⊗ₜ b.unop)) (1 ⊗ₜ x)
        rw [h1]
        simp [F, smul_tmul']
  have h2 : ⇑(F.lTensor S) = G.symm ∘ AlgHom.mulLeftRight S (S ⊗[R] A) ∘ E :=
    funext fun z => (G.eq_symm_apply).2 (hG z)
  rw [h2]
  exact G.symm.bijective.comp (h.bij.comp E.bijective)

/-- **Azumaya algebras near a point.**  An algebra that becomes an Azumaya algebra over a flat
algebra `S` of finite presentation is one near each point in the image of the spectrum of `S`. -/
theorem exists_away_of_flat {R A : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] [Ring A] [Algebra R A]
    (h : IsAzumaya S (S ⊗[R] A)) {p : PrimeSpectrum R}
    (hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S))) :
    ∃ f ∉ p.asIdeal, ∀ (L : Type w) [CommRing L] [Algebra R L] [IsLocalization.Away f L],
      IsAzumaya L (L ⊗[R] A) := by
  obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := R) (S := S)).isOpen_range
  refine ⟨f, hpf, fun L _ _ _ => ?_⟩
  let T := Localization.Away (algebraMap R S f)
  let : Algebra L T := (IsLocalization.Away.map L T (algebraMap R S) f).toAlgebra
  have : IsScalarTower R L T := .of_algebraMap_eq fun r => by
    change _ = IsLocalization.Away.map L T (algebraMap R S) f (algebraMap R L r)
    rw [IsLocalization.Away.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply R S T]
  have : Module.Flat R T := .trans R S T
  have : Module.Flat L T := (Module.flat_iff_of_isLocalization L (.powers f) T).2 this
  have : Module.FaithfullyFlat L T := .of_comap_surjective fun q => by
    have hq : f ∉ (PrimeSpectrum.comap (algebraMap R L) q).asIdeal := fun h =>
      q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit f))
    obtain ⟨s, hs⟩ := hf hq
    obtain ⟨t, rfl⟩ := (PrimeSpectrum.localization_away_comap_range T (algebraMap R S f)).ge
      (show s ∈ PrimeSpectrum.basicOpen (algebraMap R S f) from fun h => hq (hs ▸ h))
    refine ⟨t, PrimeSpectrum.localization_comap_injective L (.powers f) (Eq.trans ?_ hs)⟩
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  refine of_faithfullyFlat L T _ ?_
  have := tensorProduct S T (S ⊗[R] A)
  obtain ⟨u, -⟩ :=
    ComplementaryLemmas.CentralSimple.exists_algEquiv_baseChange_baseChange R S T A
  obtain ⟨v, -⟩ :=
    ComplementaryLemmas.CentralSimple.exists_algEquiv_baseChange_baseChange R L T A
  exact .of_AlgEquiv _ _ _ (u.symm.trans v)

end IsAzumaya
