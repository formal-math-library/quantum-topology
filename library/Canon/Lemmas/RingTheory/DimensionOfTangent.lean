import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The dimension of a standard smooth algebra over an algebraically closed field

A standard smooth algebra of relative dimension `g` over an algebraically closed field has all
its maximal ideals of height `g`: the local rings are regular and their cotangent spaces are the
fibres of the differentials.

## Main results

* `Algebra.height_eq_of_isStandardSmoothOfRelativeDimension`: the height of a maximal ideal.
* `Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension`: the Krull dimension.
-/

universe u

open IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace Algebra

variable (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B]

/-- The cotangent space of a formally smooth local algebra whose residue field is formally étale
over the base is the fibre of the differentials. -/
theorem finrank_cotangentSpace_of_formallySmooth (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra k R] [Algebra.FormallySmooth k R] [Algebra.FormallyEtale k (ResidueField R)] :
    Module.finrank (ResidueField R) (CotangentSpace R) =
      Module.finrank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) := by
  have hf : Function.Surjective (algebraMap R (ResidueField R)) := Ideal.Quotient.mk_surjective
  obtain ⟨l, hl⟩ := (FormallySmooth.iff_split_injection (R := k) hf).1 inferInstance
  have hinj : Function.Injective (kerCotangentToTensor k R (ResidueField R)) := fun x y h ↦ by
    have := congrArg l h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hl] at this
  have hsurj : Function.Surjective (kerCotangentToTensor k R (ResidueField R)) := fun y ↦
    (exact_kerCotangentToTensor_mapBaseChange k R (ResidueField R) hf y).1
      (Subsingleton.elim _ _)
  have hker : maximalIdeal R = RingHom.ker (algebraMap R (ResidueField R)) := ker_residue.symm
  let e₀ : CotangentSpace R ≃ₗ[R] (RingHom.ker (algebraMap R (ResidueField R))).Cotangent :=
    hker ▸ LinearEquiv.refl R _
  let e : CotangentSpace R ≃ₗ[R] ResidueField R ⊗[R] Ω[R⁄k] :=
    e₀ ≪≫ₗ LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  exact (LinearEquiv.extendScalarsOfSurjective hf e).finrank_eq

variable [IsAlgClosed k] (g : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension g k B]

include k

/-- A maximal ideal of a standard smooth algebra of relative dimension `g` over an algebraically
closed field has height `g`. -/
theorem height_eq_of_isStandardSmoothOfRelativeDimension (m : Ideal B) [m.IsMaximal] :
    m.height = g := by
  have : Nontrivial B := ⟨⟨0, 1, fun h ↦ (inferInstance : m.IsMaximal).ne_top
    ((Ideal.eq_top_iff_one m).mpr (h ▸ m.zero_mem))⟩⟩
  have := IsStandardSmoothOfRelativeDimension.isStandardSmooth g (R := k) (S := B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let R := Localization.AtPrime m
  have : Algebra.FormallyEtale B R := .of_isLocalization m.primeCompl
  have : Algebra.FormallySmooth k R := .comp k B R
  have : Algebra.FormallyEtale k (ResidueField R) := by
    let _ : Field (B ⧸ m) := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ m)
    let e := IsLocalization.AtPrime.equivQuotMaximalIdeal m R
    have hbij' : Function.Bijective (algebraMap k (ResidueField R)) := by
      have : ⇑(algebraMap k (ResidueField R)) = e ∘ algebraMap k (B ⧸ m) := funext fun c ↦ by
        rfl
      rw [this]
      exact e.bijective.comp hbij
    exact .of_equiv (AlgEquiv.ofBijective (Algebra.ofId k _) hbij')
  have hreg : IsRegularLocalRing R :=
    isRegularLocalRing_of_mem_smoothLocus k ⟨m, inferInstance⟩ ‹Algebra.FormallySmooth k R›
  have hB : IsBaseChange R (KaehlerDifferential.map k k B R) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale k B R
  have hfree : Module.Free R Ω[R⁄k] := .of_equiv hB.equiv
  have hdim := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 hreg
  rw [finrank_cotangentSpace_of_formallySmooth k R, Module.finrank_baseChange,
    IsLocalization.AtPrime.ringKrullDim_eq_height m R] at hdim
  have hrank : Module.finrank R Ω[R⁄k] = g := by
    rw [← hB.equiv.finrank_eq, Module.finrank_baseChange]
    exact Module.finrank_eq_of_rank_eq
      (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential g)
  rw [hrank] at hdim
  exact_mod_cast hdim.symm

/-- A non-trivial standard smooth algebra of relative dimension `g` over an algebraically closed
field has Krull dimension `g`. -/
theorem ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension [Nontrivial B] :
    ringKrullDim B = g := by
  refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).2 fun m hm ↦ ?_) ?_
  · rw [height_eq_of_isStandardSmoothOfRelativeDimension k g m]
    rfl
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal B
    refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top)
    rw [height_eq_of_isStandardSmoothOfRelativeDimension k g m]
    rfl

end Algebra
