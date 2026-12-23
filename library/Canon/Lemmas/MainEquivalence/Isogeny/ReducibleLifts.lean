import Canon.Lemmas.MainEquivalence.Borel.BorelConjugates
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.MainEquivalence.Isogeny.PreimageReductions
import Canon.Lemmas.MainEquivalence.Isogeny.ReductionImages
import Canon.Lemmas.StatementNotions.HopfHomomorphism
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Lifts of reducible local systems along an isogeny

The inverse image of a parabolic subgroup under an isogeny is parabolic, and a horizontal reduction
of a local system has an inverse image in every lift of the local system.

## Main results

* `HopfAlgebra.isHopfIdeal_map_ker`: inverse images of closed subgroups.
* `MainEquivalence.IsIsogeny.exists_comp_eq`: isogenies are onto on geometric points.
* `MainEquivalence.IsIsogeny.isParabolic_preimage`: inverse images of parabolic subgroups.
* `SatakeTheory.MainEquivalence.not_isIrreducible_small`: lifts of reducible local systems.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsSpectral
  TensorProduct

/-- **The inverse image of a closed subgroup** under a homomorphism of groups, on functions. -/
theorem HopfAlgebra.isHopfIdeal_map_ker {k H H₂ H' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing H₂] [HopfAlgebra k H₂] [CommRing H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H₂) {π : H →ₐc[k] H'} (hπ : Function.Surjective π) :
    ((RingHom.ker (π : H →ₐ[k] H')).map (φ : H →ₐ[k] H₂)).IsHopfIdeal k := by
  let q := Ideal.Quotient.mkₐ k ((RingHom.ker (π : H →ₐ[k] H')).map (φ : H →ₐ[k] H₂))
  let t := AlgHom.liftOfSurjective (π : H →ₐ[k] H') hπ (q.comp (φ : H →ₐ[k] H₂)) fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  have ht : t.comp (π : H →ₐ[k] H') = q.comp (φ : H →ₐ[k] H₂) :=
    AlgHom.liftOfSurjective_comp _ _ _ _
  refine HopfPoint.isHopfIdeal_span _ _ ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    have ha : π a = 0 := ha
    refine (CoalgHomClass.counit_comp_apply φ a).trans ?_
    rw [← CoalgHomClass.counit_comp_apply π a, ha, map_zero]
  · rintro _ ⟨a, ha, rfl⟩
    have ha : π a = 0 := ha
    have key (z : H ⊗[k] H) : Algebra.TensorProduct.map q q
        (TensorProduct.map (φ : H →ₗ[k] H₂) (φ : H →ₗ[k] H₂) z) =
          Algebra.TensorProduct.map t t
            (TensorProduct.map (π : H →ₗ[k] H') (π : H →ₗ[k] H') z) := by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        exact congrArg₂ (· ⊗ₜ ·) (DFunLike.congr_fun ht x).symm (DFunLike.congr_fun ht y).symm
    have h := key (Coalgebra.comul a)
    rw [CoalgHomClass.map_comp_comul_apply, CoalgHomClass.map_comp_comul_apply, ha, map_zero,
      map_zero] at h
    exact h
  · rintro _ ⟨a, ha, rfl⟩
    have ha : π a = 0 := ha
    have h : π (antipode k a) = 0 := by rw [Hopf.bialgHom_antipode, ha, map_zero]
    exact (Hopf.bialgHom_antipode φ a) ▸ Ideal.mem_map_of_mem (φ : H →ₐ[k] H₂) h

namespace MainEquivalence.IsIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)

include h₁ h₂ h

/-- **Isogenies are onto on geometric points.** -/
theorem exists_comp_eq {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (g : H₂ →ₐ[k] Ω) :
    ∃ g₁ : H₁ →ₐ[k] Ω, g₁.comp (φ : H₂ →ₐ[k] H₁) = g := by
  have := h.finite_quotient
  let T : AffineTorsor k (AddMonoidAlgebra k (X₁ ⧸ f.range)) (φ : H₂ →ₐ[k] H₁).range :=
    { A := H₁
      coaction := _
      isAlgebraCoaction := _
      isTorsor := h.isTorsor h₁ h₂ }
  let e : H₂ ≃ₐ[k] (φ : H₂ →ₐ[k] H₁).range := AlgEquiv.ofInjective _ (h.injective_hom h₁ h₂)
  obtain ⟨x, hx⟩ := T.exists_algHom_over (g.comp e.symm.toAlgHom)
  exact ⟨x, AlgHom.ext fun a => (hx (e a)).trans (congrArg g (e.symm_apply_apply a))⟩

/-- **The inverse image of a parabolic subgroup** under an isogeny is parabolic. -/
theorem isParabolic_preimage [Algebra.FiniteType k H₂] {H' K : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H₂ →ₐc[k] H'} (hπ : IsParabolic π) [CommRing K] [HopfAlgebra k K]
    {ρ : H₁ →ₐc[k] K} (hρ : Function.Surjective ρ)
    (hker : RingHom.ker (ρ : H₁ →ₐ[k] K) = (RingHom.ker (π : H₂ →ₐ[k] H')).map (φ : H₂ →ₐ[k] H₁)) :
    IsParabolic ρ := by
  obtain ⟨-, J, hJ, hJπ⟩ := hπ
  obtain ⟨g, hg⟩ := h₂.exists_pointConjugation_mem_borel P₂.toBorelTorus hJ
  obtain ⟨g₁, rfl⟩ := h.exists_comp_eq h₁ h₂ g
  refine ⟨hρ, _, minimal_comap (pointConjugationEquiv g₁) P₁.isBorel, ?_⟩
  rw [hker, Ideal.map_le_iff_le_comap]
  intro a ha
  show pointConjugation g₁ (φ a) ∈ P₁.borel
  rw [← StatementNotions.apply_pointConjugation, h.mem_borel]
  exact hg a (hJπ ha)

end MainEquivalence.IsIsogeny

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hGd₂ : HopfAlgebra.IsReductive k Hd₂) {Pd₂ : HopfAlgebra.Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φd : Hd →ₐc[k] Hd₂} {g : Λ₂ →+ Λ}
  (hd : IsIsogeny Pd₂ Pd φd g.toIntLinearMap.dualMap.toAddMonoidHom)

include hGd hGd₂ hd

/-- **Lifts of reducible local systems** along an isogeny are reducible. -/
theorem not_isIrreducible_small {a : Reduction φd X} (h : ¬ a.bundle.IsIrreducible) :
    ¬ a.small.IsIrreducible := by
  simp only [LocalSystemPoint.IsIrreducible, not_forall] at h
  obtain ⟨B, hB, m, H', _, _, π, hπ, Q, c', w, hw, hinj⟩ := h
  obtain ⟨b, rfl, ⟨n⟩⟩ := a.exists_bundle_eq m
  have := isHopfIdeal_map_ker φd hπ.1
  let I := (RingHom.ker (π : Hd →ₐ[k] H')).map (φd : Hd →ₐ[k] Hd₂)
  let ρ := Bialgebra.Quotient.mkBialgHom (R := k) I
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (ρ : Hd₂ →ₐ[k] Hd₂ ⧸ I) = I :=
    Ideal.ext fun a => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨Q₂, c₂, w₂, hw₂⟩ := exists_reduction_preimage (fun g => hd.exists_comp_eq hGd₂ hGd g) hB
    hπ.1 hw hρ hker
  refine fun hirr => hinj ((injective_iff_map_eq_zero π).2 fun x hx => ?_)
  have h₀ : ρ (φd x) = 0 := hker.ge (Ideal.mem_map_of_mem _ hx)
  have h₁ := hirr b.small hB n _ _ _ ρ (hd.isParabolic_preimage hGd₂ hGd hπ hρ hker) Q₂ c₂ w₂ hw₂
  exact (map_eq_zero_iff φd (hd.injective_hom hGd₂ hGd)).1 ((map_eq_zero_iff ρ h₁).1 h₀)

end SatakeTheory.MainEquivalence

end
