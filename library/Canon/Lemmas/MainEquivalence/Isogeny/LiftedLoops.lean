import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights
import Canon.Lemmas.MainEquivalence.Isogeny.KeptPositions
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme

/-!
# Loops along isogenies

Arcs over algebraically closed fields lift along an isogeny `G₁ → G₂` of connected reductive
groups.  So a loop `a t^l b` of `G₂`, for arcs `a`, `b` and a dominant cocharacter `l`, lifts to
`G₁` up to an arc on the right exactly when `l` is a cocharacter of the torus of `G₁`.

## Main results

* `MainEquivalence.surjective_imagePoint_powerSeries`: arcs lift.
* `MainEquivalence.IsIsogeny.keepsPositions`: isogenies keep positions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open SatakeTheory.MainEquivalence (isogenyHom etale_isogenyHom)
open LanglandsTheory
open scoped TensorProduct PowerSeries LaurentSeries

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)

include h h₁ h₂

/-- **Arcs lift along isogenies** over algebraically closed fields. -/
theorem surjective_imagePoint_powerSeries (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    Function.Surjective (imagePoint φ K⟦X⟧) := by
  obtain ⟨hE, hS⟩ := etale_isogenyHom h₁ h₂ h
  have hE' : (φ : H₂ →ₐ[k] H₁).toRingHom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hE
  have hF : (φ : H₂ →ₐ[k] H₁).toRingHom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (φ : H₂ →ₐ[k] H₁).toRingHom)).1
      ⟨inferInstanceAs (Flat (isogenyHom φ).left), hS⟩
  intro x
  let _ : Algebra H₂ H₁ := (φ : H₂ →ₐ[k] H₁).toRingHom.toAlgebra
  let _ : Algebra H₂ K⟦X⟧ := x.toAlgHom.toRingHom.toAlgebra
  have : Algebra.Etale H₂ H₁ := hE'
  have : Module.FaithfullyFlat H₂ H₁ := hF
  let _ : Algebra K⟦X⟧ K := PowerSeries.constantCoeff.toAlgebra
  let T := K⟦X⟧ ⊗[H₂] H₁
  obtain ⟨z⟩ : Nonempty (K ⊗[K⟦X⟧] T →ₐ[K] K) := by
    have : Nontrivial (K ⊗[K⟦X⟧] T) := Module.FaithfullyFlat.rTensor_nontrivial K⟦X⟧ T K
    exact LanglandsTheory.exists_algHom_of_finiteType (k := K) (B := K ⊗[K⟦X⟧] T)
  let p : T →+* K :=
    z.toRingHom.comp (Algebra.TensorProduct.includeRight : T →ₐ[K⟦X⟧] K ⊗[K⟦X⟧] T).toRingHom
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := K) (R' := K) p fun s =>
    (congrArg z ((AlgHom.commutes (Algebra.TensorProduct.includeRight : T →ₐ[K⟦X⟧] K ⊗[K⟦X⟧] T)
      s).trans (Algebra.TensorProduct.algebraMap_apply s))).trans
        (z.commutes (PowerSeries.constantCoeff s))
  have hq' (a : H₂) : q (1 ⊗ₜ φ a) = x.toAlgHom a := by
    refine (congrArg q (((Algebra.TensorProduct.includeRight : H₁ →ₐ[H₂] T).commutes a).trans
      (IsScalarTower.algebraMap_apply H₂ K⟦X⟧ T a))).trans ((hq _).trans ?_)
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  let y : H₁ →ₐ[k] K⟦X⟧ :=
    { q.comp (Algebra.TensorProduct.includeRight : H₁ →ₐ[H₂] T).toRingHom with
      commutes' := fun c => (congrArg (fun a => q (1 ⊗ₜ a))
        ((φ : H₂ →ₐ[k] H₁).commutes c).symm).trans ((hq' _).trans (x.toAlgHom.commutes c)) }
  exact ⟨Points.ofAlgHom k H₁ y, Points.toAlgHom_injective (AlgHom.ext hq')⟩

/-- **Isogenies keep positions.** -/
theorem IsIsogeny.keepsPositions : KeepsPositions P₁ P₂ φ f where
  torus_apply := h.torus_apply
  injective_comp := h.injective_comp
  isDominant_comp_iff := h.isDominant_comp_iff h₁ h₂
  dominanceLE_comp_iff :=
    have := h₁.1
    have := h₂.1
    h.dominanceLE_comp_iff h₁ h₂
  exists_comp_eq_of_dominanceLE {l m} _ hl := by
    have := h₁.1
    have := h₂.1
    let F : (Λ₁ →+ ℤ) →+ Λ₂ →+ ℤ := AddMonoidHom.compHom.flip f
    have hl' : F m - l ∈ AddSubmonoid.closure (F '' P₁.positiveCoroots) :=
      (h.image_positiveCoroots h₁ h₂).symm ▸ hl
    rw [← AddMonoidHom.map_mclosure] at hl'
    obtain ⟨x, -, hx⟩ := hl'
    refine ⟨m - x, (map_sub F m x).trans ?_⟩
    rw [hx, sub_sub_cancel]
  exists_imagePoint_eq K _ _ _ l a := by
    obtain ⟨b, rfl⟩ := surjective_imagePoint_powerSeries h h₁ h₂ K a
    refine ⟨ArcGroup.toLoopGroup k H₁ K b * loopTranslation P₁.toBorelTorus l K, 1, ?_⟩
    rw [map_mul, imagePoint_cocharacterUnitPoint h.torus_apply, map_one, mul_one]
    rfl

end MainEquivalence

end
