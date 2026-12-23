import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.HorizontalCokernel

/-!
# Quasi-isomorphisms from invariant pairings

An injective horizontal map is a quasi-isomorphism on forms if the operator of an invariant pairing
is bijective modulo its range.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_formsMap_of_pairing`
-/

universe u v w t

noncomputable section

open CategoryTheory ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {Λ : Type t} [Ring Λ] {L : Type v} [LieRing L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L]
  {N N' : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N] [IsFlatConnection A L N]
  [Module Λ N] [SMulCommClass A Λ N] [IsHorizontalSMul Λ L N]
  [AddCommGroup N'] [Module A N'] [LieRingModule L N'] [IsFlatConnection A L N']
  [Module Λ N'] [SMulCommClass A Λ N'] [IsHorizontalSMul Λ L N']

/-- A bijective horizontal map is a quasi-isomorphism on forms. -/
theorem quasiIso_formsMap_of_bijective [Module.Finite A L] [Module.Free A L] {f : N →ₗ[A] N'}
    (hf : IsHorizontal Λ L f) (hb : Function.Bijective f) : QuasiIso (formsMap hf) := by
  have h (n : HorizontalCokernel hf) : n = 0 := by
    obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective hf n
    exact (HorizontalCokernel.exact_mk hf n).2 (hb.2 n)
  exact quasiIso_formsMap hf hb.1 (acyclic_forms_iff.2
    ⟨fun θ _ => AlternatingMap.ext fun v => h _, fun p θ _ => ⟨0, AlternatingMap.ext fun v =>
      (h _).trans (h _).symm⟩⟩)

/-- **An injective horizontal map is a quasi-isomorphism on forms** if the operator of an invariant
pairing is bijective modulo its range. -/
theorem quasiIso_formsMap_of_pairing [Module.Finite A L] [Module.Free A L] {f : N →ₗ[A] N'}
    (hf : IsHorizontal Λ L f) (hinj : Function.Injective f) {ι : Type*} [Fintype ι]
    {T : ι → N' →ₗ[A] N'} {e : ι → L} (hT : IsInvariantPairing T e)
    (hTf : ∀ i n, T i (f n) ∈ LinearMap.range f) {Ω : N' →ₗ[A] N'}
    (hΩ : ∀ n, Ω n = ∑ i, T i ⁅e i, n⁆) (h₁ : ∀ n, Ω n ∈ LinearMap.range f → n ∈ LinearMap.range f)
    (h₂ : ∀ n, ∃ m, n - Ω m ∈ LinearMap.range f) : QuasiIso (formsMap hf) := by
  have hTf (i : ι) : LinearMap.range f ≤ (LinearMap.range f).comap (T i) := by
    rintro _ ⟨n, rfl⟩
    exact hTf i n
  have hΩf : LinearMap.range f ≤ (LinearMap.range f).comap Ω := by
    rintro _ ⟨n, rfl⟩
    rw [Submodule.mem_comap, hΩ]
    exact Submodule.sum_mem _ fun i _ => hTf i ⟨⁅e i, n⁆, hf.map_lie _ _⟩
  let T' (i : ι) : HorizontalCokernel hf →ₗ[A] HorizontalCokernel hf :=
    (LinearMap.range f).mapQ _ (T i) (hTf i)
  let Ω' : HorizontalCokernel hf →ₗ[A] HorizontalCokernel hf := (LinearMap.range f).mapQ _ Ω hΩf
  refine quasiIso_formsMap hf hinj (acyclic_forms_of_bijective (T := T') (e := e) (Ω := Ω')
    (fun x => ?_) (fun n => ?_) ⟨?_, fun n => ?_⟩)
  · obtain ⟨c, hc, he⟩ := hT x
    refine ⟨c, fun i n => ?_, he⟩
    obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective hf n
    refine (congrArg (HorizontalCokernel.mk hf) (hc i n)).trans ?_
    rw [map_add, map_sum]
    simp only [map_smul]
    rfl
  · obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective hf n
    refine (congrArg (HorizontalCokernel.mk hf) (hΩ n)).trans ?_
    rw [map_sum]
    rfl
  · refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
    obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective hf n
    exact (HorizontalCokernel.exact_mk hf n).2 (h₁ n ((HorizontalCokernel.exact_mk hf _).1 hn))
  · obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective hf n
    obtain ⟨m, hm⟩ := h₂ n
    refine ⟨HorizontalCokernel.mk hf m, ?_⟩
    have := (HorizontalCokernel.exact_mk hf _).2 hm
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

end SatakeTheory.CoarseFunctor.Fibres
