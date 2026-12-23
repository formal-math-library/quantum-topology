import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Points of reduced finite algebras

A finite free reduced algebra `B` over a domain `A` of characteristic zero is unramified away from
the zeros of one `g ≠ 0` in `A`. Over a point of `A` with values in an algebraically closed field
where `g` does not vanish, `B` has exactly `finrank A B` points.
-/

open scoped nonZeroDivisors TensorProduct

universe u

namespace Algebra

/-- A reduced finite algebra over a perfect field is étale. -/
theorem FormallyUnramified.of_isReduced {K S : Type u} [Field K] [PerfectField K] [CommRing S]
    [Algebra K S] [Module.Finite K S] [IsReduced S] : FormallyUnramified K S := by
  have : IsArtinianRing S := isArtinian_of_tower K inferInstance
  let (i : MaximalSpectrum S) : Field (S ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
  have := (FormallyEtale.iff_exists_algEquiv_prod K S).2 ⟨MaximalSpectrum S, inferInstance,
    fun i => S ⧸ i.asIdeal, fun i => inferInstance, fun i => inferInstance,
    (IsArtinianRing.equivPi S).restrictScalars K, fun i => inferInstance⟩
  infer_instance

/-- The differentials of a finite reduced algebra over a domain of characteristic zero are
annihilated by one element of the domain. -/
theorem exists_smul_kaehlerDifferential_eq_zero {A B : Type u} [CommRing A] [IsDomain A]
    [CharZero A] [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B] :
    ∃ g : A, g ≠ 0 ∧ ∀ ω : Ω[B⁄A], g • ω = 0 := by
  let K := FractionRing A
  let S := Localization (algebraMapSubmonoid B A⁰)
  have : IsScalarTower A K S := inferInstance
  have : Module.Finite K S := .of_isLocalization A B A⁰
  have : FormallyUnramified K S := .of_isReduced
  have h : ∀ ω : Ω[B⁄A], ∃ s : A⁰, s • ω = 0 := fun ω => by
    refine (IsLocalizedModule.eq_zero_iff A⁰
      ((KaehlerDifferential.map A K B S).restrictScalars A)).1 ?_
    exact Subsingleton.elim _ _
  have : Module.Finite A Ω[B⁄A] := .trans B _
  obtain ⟨g, h₁, h₂⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := A) (M := Ω[B⁄A])
    fun {ω} => h ω
  exact ⟨g, nonZeroDivisors.ne_zero h₂, fun ω => Submodule.mem_annihilator.1 h₁ ω trivial⟩

/-- The number of points of a formally unramified algebra. -/
theorem FormallyUnramified.card_algHom {Ω C : Type u} [Field Ω] [IsAlgClosed Ω] [CommRing C]
    [Algebra Ω C] [Module.Finite Ω C] [FormallyUnramified Ω C] :
    Nat.card (C →ₐ[Ω] Ω) = Module.finrank Ω C := by
  have := FormallyEtale.of_formallyUnramified_of_field Ω C
  have : IsArtinianRing C := isArtinian_of_tower Ω inferInstance
  let e := FormallyEtale.equivPiOfIsSepClosed Ω C
  have : Finite (PrimeSpectrum C) := inferInstance
  have := Fintype.ofFinite (PrimeSpectrum C)
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (fun p => (Pi.evalAlgHom Ω (fun _ => Ω) p).comp e.toAlgHom)
    ⟨fun p q h => ?_, fun β => ?_⟩).symm
  · by_contra hpq
    classical
    have := DFunLike.congr_fun h (e.symm (Pi.single p 1))
    simp [Ne.symm hpq] at this
  · obtain ⟨p, hp⟩ := (β.comp e.symm.toAlgHom).eq_piEvalAlgHom
    exact ⟨p, AlgHom.ext fun x => by simpa using (DFunLike.congr_fun hp (e x)).symm⟩

/-- A finite free reduced algebra over a domain of characteristic zero has as many points over
almost every point of the domain as its rank says. -/
theorem exists_card_ringHom_eq_finrank {A B Ω : Type u} [CommRing A] [IsDomain A] [CharZero A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B] [IsReduced B] [Field Ω]
    [IsAlgClosed Ω] : ∃ g : A, g ≠ 0 ∧ ∀ ev : A →+* Ω, ev g ≠ 0 →
      Nat.card {β : B →+* Ω // β.comp (algebraMap A B) = ev} = Module.finrank A B := by
  obtain ⟨g, hg, hω⟩ := exists_smul_kaehlerDifferential_eq_zero (A := A) (B := B)
  refine ⟨g, hg, fun ev hev => ?_⟩
  let := ev.toAlgebra
  let : Algebra B (Ω ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have hΩ : FormallyUnramified Ω (Ω ⊗[A] B) := by
    have h : ∀ x : Ω[Ω ⊗[A] B⁄Ω], x = 0 := fun x => by
      induction x using (KaehlerDifferential.isBaseChange A Ω B (Ω ⊗[A] B)).inductionOn with
      | zero => rfl
      | tmul ω =>
        have h₁ := ((KaehlerDifferential.map A Ω B (Ω ⊗[A] B)).restrictScalars A).map_smul g ω
        rw [hω ω, map_zero, ← algebraMap_smul Ω] at h₁
        exact (smul_eq_zero_iff_right hev).1 h₁.symm
      | smul a x h => rw [h, smul_zero]
      | add x y h h' => rw [h, h', add_zero]
    exact ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  rw [← Module.finrank_baseChange (R := Ω), ← FormallyUnramified.card_algHom]
  refine Nat.card_congr (.trans ⟨fun β => ⟨β.1, fun a => DFunLike.congr_fun β.2 a⟩,
    fun β => ⟨β.toRingHom, β.comp_algebraMap⟩, fun β => rfl, fun β => rfl⟩
    (Algebra.TensorProduct.liftEquivRight A Ω B Ω))

end Algebra
