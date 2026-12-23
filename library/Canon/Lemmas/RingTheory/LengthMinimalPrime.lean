import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule

/-!
# Finite length at the generic points of the support

A finitely generated module over a Noetherian ring has finite length when localised at a minimal
prime over an ideal that kills it.
-/

universe u w

namespace Module

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {N : Type w} [AddCommGroup N] [Module S N]
  [Module.Finite S N]

/-- The localisation of a module at a minimal prime over an ideal killing it has finite length. -/
theorem length_localizedModule_ne_top_of_mem_minimalPrimes {J P : Ideal S} [P.IsPrime]
    (hJ : J ≤ Module.annihilator S N) (hP : P ∈ J.minimalPrimes) :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl N) ≠ ⊤ := by
  let A := Localization.AtPrime P
  let M := LocalizedModule P.primeCompl N
  have hann : (J.map (algebraMap S A)) ≤ Module.annihilator A M := by
    refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro x
    induction x using LocalizedModule.induction_on with
    | h m t =>
      rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.1 (hJ hs) m,
        LocalizedModule.zero_mk]
  have : Module.Finite A M :=
    Module.Finite.of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl N)
  let I := Module.annihilator A M
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A ‹IsNoetherianRing S›
  have : Ring.KrullDimLE 0 (A ⧸ I) := by
    rw [Ring.krullDimLE_zero_iff]
    intro Q hQ
    have hQ' : (Q.comap (Ideal.Quotient.mk I)) = IsLocalRing.maximalIdeal A := by
      set Q' := Q.comap (Ideal.Quotient.mk I) with hQ'
      have hIQ : I ≤ Q' := fun x hx => by
        rw [hQ', Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
        exact zero_mem _
      have hle : Q'.comap (algebraMap S A) ≤ P := by
        intro x hx
        by_contra hxP
        exact (Ideal.IsPrime.ne_top (inferInstance : Q'.IsPrime))
          (Ideal.eq_top_of_isUnit_mem _ hx ((IsLocalization.AtPrime.isUnit_to_map_iff A P x).2 hxP))
      have hge : P ≤ Q'.comap (algebraMap S A) :=
        hP.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.1 (hann.trans hIQ)⟩ hle
      rw [← IsLocalization.map_under P.primeCompl A Q', Ideal.under_def, le_antisymm hle hge,
        Localization.AtPrime.map_eq_maximalIdeal]
    have hmax : (Q.comap (Ideal.Quotient.mk I)).IsMaximal := hQ' ▸ inferInstance
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q]
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hmax)
      |>.resolve_left fun h => hQ.ne_top ?_
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, h]
  have : IsArtinianRing (A ⧸ I) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.2
      ⟨isNoetherianRing_of_surjective A (A ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, this⟩
  have hT : Module.IsTorsionBySet A M (I : Set A) := fun x a =>
    Module.mem_annihilator.1 a.2 x
  let _ : Module (A ⧸ I) M := hT.module
  have : IsScalarTower A (A ⧸ I) M := hT.isScalarTower
  have : Module.Finite (A ⧸ I) M := Module.Finite.of_restrictScalars_finite A (A ⧸ I) M
  have hlen : Module.length A M = Module.length (A ⧸ I) M :=
    Module.length_eq_of_surjective (R := A ⧸ I) (M := M) (S := A) Ideal.Quotient.mk_surjective
  rw [hlen]
  exact Module.length_ne_top

end Module
