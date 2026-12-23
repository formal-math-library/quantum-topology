/-
The Seifert fibration pulled back by a homeomorphism.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Regime

/-!
# Fibrations pulled back

## Main results

* `NormalSurfaces.SeifertClass.exists_fibration_comap`: the fibres are the preimages of the fibres.

This file contains auxiliary lemmas only.
-/

open Manifold3
open scoped Manifold

universe u v

namespace NormalSurfaces.SeifertClass

/-- The fibration pulled back by a homeomorphism. -/
theorem exists_fibration_comap {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
    (f : M ≃ₜ N) (S : SeifertFibration N) :
    ∃ T : SeifertFibration M, ∀ x y, T.fibres x y ↔ S.fibres (f x) (f y) := by
  have hcls : ∀ c ∈ (Setoid.comap f S.fibres).classes, f '' c ∈ S.fibres.classes := by
    rintro _ ⟨y, rfl⟩
    refine ⟨f y, Set.ext fun x => ⟨?_, fun hx => ⟨f.symm x, ?_, f.apply_symm_apply x⟩⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · show S.fibres (f (f.symm x)) (f y)
      rwa [f.apply_symm_apply]
  refine ⟨⟨S.isOrientableManifold.of_homeomorph f.symm, Setoid.comap f S.fibres,
    fun c hc => ?_, fun c hc => ?_⟩, fun x y => Iff.rfl⟩
  · obtain ⟨e⟩ := S.isCircle _ (hcls c hc)
    exact ⟨(f.image c).trans e⟩
  · obtain ⟨N', p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_fibredSolidTorus _ (hcls c hc)
    let k : ↥(f ⁻¹' N') ≃ₜ ↥N' := f.subtype fun _ => Iff.rfl
    refine ⟨f ⁻¹' N', p, q, k.trans e, ?_, ?_, hpq, hq, ?_⟩
    · rw [mem_nhdsSet_iff_forall] at hN ⊢
      exact fun x hx => f.continuous.continuousAt.preimage_mem_nhds (hN _ ⟨x, hx, rfl⟩)
    · intro d hd hne
      have hsub := hsat _ (hcls d hd) (by
        obtain ⟨x, hx, hxN⟩ := hne
        exact ⟨f x, ⟨x, hx, rfl⟩, hxN⟩)
      exact fun x hx => hsub ⟨x, hx, rfl⟩
    · refine Setoid.ext fun a b => ?_
      exact Setoid.ext_iff.1 he (k a) (k b)

end NormalSurfaces.SeifertClass
