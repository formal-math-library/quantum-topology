import Canon.Lemmas.Comodule.Cofree
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.MainEquivalence.LeviTwist.LeviPart
import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# Representations of a parabolic subgroup are extensions of those of its Levi subgroup

Let `P` be the attractor of a cocharacter and `M` its Levi subgroup, onto which it retracts.  Every
representation of `P` that is not zero contains one of `M` that is not zero, so the representations
of `P` are built by extensions from those of `M`.

## Main results

* `MainEquivalence.exists_restrictRep_leviHom`: representations of `M` in those of `P`.
* `MainEquivalence.prop_of_restrictRep`: classes that are closed under extensions.
-/

noncomputable section

universe u

open CategoryTheory Limits HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
  LanglandsSpectral

/-- The cokernel of an injective map of finite-dimensional comodules, among all comodules. -/
theorem Comod.shortExact_cokernelπ {k A : Type u} [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] {M N : FDComod.{u, u} k A} (f : M ⟶ N)
    (hf : Function.Injective (FDComod.Hom.toLinearMap f)) :
    (ShortComplex.mk (X₁ := M.toComod) (X₂ := N.toComod) (X₃ := (FDComod.cokernel f).toComod) f
      (FDComod.cokernelπ f) (FDComod.comp_cokernelπ f)).ShortExact where
  exact := (ShortComplex.exact_map_iff_of_faithful _ (forget k A)).1
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (LinearMap.exact_iff.2 (FDComod.ker_cokernelπ f)))
  mono_f := Comod.mono_of_injective' _ hf
  epi_g := (forget k A).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2
    (FDComod.cokernelπ_surjective f))

/-- A subcomodule that two restrictions do not change comes from the first one. -/
theorem FDComod.exists_restrict_subobject {k A B : Type u} [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] [AddCommMonoid B] [Module k B] [Coalgebra k B] {ψ : A →ₗc[k] B}
    (φ : B →ₗc[k] A) {U V : FDComod.{u, u} k A} {i : U ⟶ V}
    (hi : Function.Injective (Hom.toLinearMap i)) (hU : Nontrivial U)
    (h : ∀ u, (φ.toLinearMap ∘ₗ ψ.toLinearMap).lTensor U (U.coact u) = U.coact u) :
    ∃ (W : FDComod.{u, u} k B) (j : W.restrict φ ⟶ V),
      Function.Injective (Hom.toLinearMap j) ∧ Nontrivial W := by
  refine ⟨U.restrict ψ, ofHom (M := (U.restrict ψ).restrict φ) (Hom.toLinearMap (M := U) i)
    (LinearMap.ext fun u => (Hom.comm_apply i u).trans (congrArg _ ((h u).symm.trans ?_))), hi, hU⟩
  exact LinearMap.lTensor_comp_apply U φ.toLinearMap ψ.toLinearMap (U.coact u)

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Every non-zero representation of the attractor of a cocharacter contains a non-zero
representation of the Levi subgroup. -/
theorem exists_restrictRep_leviHom [AddCommGroup X] {T : CharacterAction k H X} {l : X →+ ℤ}
    (V : FDComod.{u, u} k (H ⧸ attractorIdeal T l)) [Nontrivial V] :
    ∃ (U : FDComod.{u, u} k (H ⧸ fixedIdeal T l)) (i : restrictRep (leviHom T l) U ⟶ V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U :=
  have ⟨_, _, hi, hU, h⟩ := LeviTwist.exists_levi_subobject V
  FDComod.exists_restrict_subobject (leviHom T l).toCoalgHom hi hU h

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {π : A →ₐc[k] H}

/-- **Extensions of restrictions.**  If every representation that is not zero contains a restriction
that is not zero, a class that is closed under extensions and contains the restrictions contains all
representations of finite dimension. -/
theorem prop_of_restrictRep (hπ : ∀ V : FDComod.{u, u} k H, Nontrivial V →
      ∃ (U : FDComod.{u, u} k A) (i : restrictRep π U ⟶ V),
        Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U)
    (Q : ObjectProperty (Comod.{u, u, u} k H)) [Q.IsClosedUnderExtensions]
    [Q.IsClosedUnderIsomorphisms] (hQ : ∀ U : FDComod.{u, u} k A, Q (restrictRep π U).toComod)
    (V : FDComod.{u, u} k H) : Q V.toComod := by
  induction hn : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    rcases subsingleton_or_nontrivial V with hV | hV
    · have hz {M : Comod.{u, u, u} k H} (hM : Subsingleton M) : IsZero M :=
        (IsZero.iff_id_eq_zero _).2 (Comod.hom_ext (LinearMap.ext fun v => hM.elim _ _))
      exact Q.prop_of_iso ((hz (inferInstanceAs (Subsingleton PUnit))).iso (hz hV))
        (hQ (FDComod.zero k _))
    obtain ⟨U, i, hi, hU⟩ := hπ V hV
    have h : Module.finrank k V = Module.finrank k U + Module.finrank k (FDComod.cokernel i) :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_cokernelπ i hi)
    have h₀ : 0 < Module.finrank k U := Module.finrank_pos
    exact Q.prop_X₂_of_shortExact (Comod.shortExact_cokernelπ i hi) (hQ U) (ih _ (by omega) _ rfl)

end MainEquivalence
