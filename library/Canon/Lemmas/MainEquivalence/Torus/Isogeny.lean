import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Canon.Lemmas.MainEquivalence.Torus.DualPinning
import Canon.MainEquivalence.Isogeny

/-!
# Isogenies of tori

Tori have no roots, so an isogeny of tori is an injective map of finite index of their characters.

## Main results

* `MainEquivalence.isIsogeny_of_injective`: isogenies of tori.
* `MainEquivalence.exists_isIsogeny_zsmul`: powers.
-/

universe u

open HopfAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' Λ Λ' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] {P : Pinning k H Λ}
  {P' : Pinning k H' Λ'}

/-- A torus has no root vectors. -/
theorem rootVector_eq_zero_of_injective (hP : Function.Injective P.torus) (α : Λ) :
    P.rootVector α = 0 := by
  by_contra h
  exact (BorelTorus.roots_eq_empty_of_injective hP).le
    (P.positiveRoots_subset (P.simpleRoots_subset ((P.rootVector_ne_zero_iff α).1 h)))

omit [CharZero k] in
/-- The Borel subgroup of a torus is the torus. -/
theorem borel_eq_bot_of_injective (hP : Function.Injective P.torus) : P.borel = ⊥ :=
  eq_bot_iff.2 fun _ ha => hP ((P.borel_le_ker_torus ha).trans (map_zero _).symm)

/-- **Isogenies of tori** are injective maps of finite index of their characters. -/
theorem isIsogeny_of_injective (hP : Function.Injective P.torus) (hP' : Function.Injective P'.torus)
    {φ : H' →ₐc[k] H} {f : Λ' →+ Λ} (hf : Function.Injective f) [Finite (Λ ⧸ f.range)]
    (h : ∀ a, P.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P'.torus a)) :
    IsIsogeny P P' φ f where
  injective := hf
  finite_quotient := inferInstance
  simpleRoots_subset α hα :=
    ((P.rootVector_ne_zero_iff α).2 hα (rootVector_eq_zero_of_injective hP α)).elim
  torus_apply := h
  mem_borel a := by
    rw [borel_eq_bot_of_injective hP, borel_eq_bot_of_injective hP', Ideal.mem_bot, Ideal.mem_bot,
      ← map_eq_zero_iff _ hP, h, ← map_eq_zero_iff _ hP']
    exact map_eq_zero_iff (AddMonoidAlgebra.mapDomainBialgHom k f)
      (AddMonoidAlgebra.mapDomain_injective hf)
  rootVector_apply α a := by
    rw [rootVector_eq_zero_of_injective hP, rootVector_eq_zero_of_injective hP']
    rfl

/-- **Powers** are isogenies of a torus. -/
theorem exists_isIsogeny_zsmul (hP : Function.Injective P.torus) {n : ℤ} (hn : n ≠ 0) :
    ∃ φ, IsIsogeny P P φ (zsmulAddGroupHom n) := by
  let e : H ≃ₐc[k] AddMonoidAlgebra k Λ := .ofBijective P.torus ⟨hP, P.torus_surjective⟩
  have hf : Function.Injective (zsmulAddGroupHom n : Λ →+ Λ) := smul_right_injective Λ hn
  have := (finite_quotient_range_iff hf).2 rfl
  exact ⟨(e.symm : AddMonoidAlgebra k Λ →ₐc[k] H).comp
    ((AddMonoidAlgebra.mapDomainBialgHom k _).comp P.torus),
    isIsogeny_of_injective hP hP hf fun _ => e.apply_symm_apply _⟩

end MainEquivalence
