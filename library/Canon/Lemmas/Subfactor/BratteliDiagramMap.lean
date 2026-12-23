import Canon.Subfactor.BratteliDiagram
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bratteli diagrams and injective algebra maps

An injective map of algebras carries the Bratteli diagram of a tower to the image tower.

## Main results

* `Subfactor.IsBratteliDiagram.map`: the image tower has the same diagram.
-/

namespace Subfactor

variable {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] {f : B →ₐ[ℂ] C}

/-- An injective map neither creates nor destroys primitive central idempotents. -/
theorem isPrimitiveCentralIdempotent_map_iff (hf : Function.Injective f) {A : Subalgebra ℂ B}
    {p : B} :
    IsPrimitiveCentralIdempotent (A.map f) (f p) ↔ IsPrimitiveCentralIdempotent A p := by
  have hmem : ∀ {b}, f b ∈ A.map f ↔ b ∈ A := fun {b} =>
    ⟨fun ⟨a, ha, hab⟩ => hf hab ▸ ha, fun hb => ⟨b, hb, rfl⟩⟩
  constructor
  · rintro ⟨hp, hp0, hpp, hcent, hmin⟩
    refine ⟨hmem.1 hp, fun h => hp0 (by rw [h, map_zero]), hf (by rw [map_mul, hpp]),
      fun a ha => hf (by rw [map_mul, map_mul, hcent _ (hmem.2 ha)]), fun e he hee hec => ?_⟩
    refine (hmin (f e) (hmem.2 he) (by rw [← map_mul, hee]) ?_).imp (fun h => hf ?_) fun h => hf ?_
    · rintro _ ⟨a, ha, rfl⟩
      show f e * f a = f a * f e
      rw [← map_mul, ← map_mul, hec a ha]
    · rw [map_mul, h, map_zero]
    · rw [map_mul, h]
  · rintro ⟨hp, hp0, hpp, hcent, hmin⟩
    refine ⟨hmem.2 hp, fun h => hp0 (hf (by rw [h, map_zero])), by rw [← map_mul, hpp], ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      show f p * f a = f a * f p
      rw [← map_mul, ← map_mul, hcent a ha]
    · rintro _ ⟨e, he, rfl⟩ hee hec
      change f e * f e = f e at hee
      show f e * f p = 0 ∨ f e * f p = f p
      rw [← map_mul] at hee
      refine (hmin e he (hf hee) fun a ha => hf ?_).imp (fun h => ?_) fun h => ?_
      · rw [map_mul, map_mul]
        exact hec _ (hmem.2 ha)
      · rw [← map_mul, h, map_zero]
      · rw [← map_mul, h]

/-- An injective map carries a Bratteli diagram to the image tower. -/
theorem IsBratteliDiagram.map {ι : Type*} {A : ℕ → Subalgebra ℂ B} {V : ℕ → Set ι}
    {mult : ι → ι → ℕ} (h : IsBratteliDiagram A V mult) (hf : Function.Injective f) :
    IsBratteliDiagram (fun n => (A n).map f) V mult := by
  obtain ⟨hle, hfin, p, hp, hinj, hall, hmult⟩ := h
  refine ⟨fun n => Subalgebra.map_mono (hle n), fun n => ?_, fun n x => f (p n x),
    fun n x hx => (isPrimitiveCentralIdempotent_map_iff hf).2 (hp n x hx),
    fun n x hx y hy hxy => hinj n hx hy (hf hxy), fun n c hc => ?_,
    fun n x hx y hy e he hep => ?_⟩
  · obtain ⟨hf', hs⟩ := hfin n
    let E := (A n).equivMapOfInjective f hf
    exact ⟨Module.Finite.equiv E.toLinearEquiv, E.toRingEquiv.isSemisimpleRing⟩
  · obtain ⟨a, -, rfl⟩ := hc.1
    obtain ⟨x, hx, hxa⟩ := hall n a ((isPrimitiveCentralIdempotent_map_iff hf).1 hc)
    exact ⟨x, hx, congrArg f hxa⟩
  · obtain ⟨⟨e, he', rfl⟩, he0, hee, hmin⟩ := he
    change f e * f e = f e at hee
    change f e * f (p n x) = f e at hep
    rw [← map_mul] at hee hep
    have hemin : IsMinimalIdempotent (A n) e := by
      refine ⟨he', fun h => he0 (by show f e = 0; rw [h, map_zero]), hf hee, fun a ha => ?_⟩
      obtain ⟨c, hc⟩ := hmin (f a) ⟨a, ha, rfl⟩
      exact ⟨c, hf (by rw [map_mul, map_mul, map_smul]; exact hc)⟩
    rw [← hmult n x hx y hy e hemin (hf hep)]
    have himg : (fun b => f e * f (p (n + 1) y) * b * (f (p (n + 1) y) * f e)) ''
        ((A (n + 1)).map f : Set C) =
        f.toLinearMap '' ((fun a => e * p (n + 1) y * a * (p (n + 1) y * e)) ''
          (A (n + 1) : Set B)) := by
      rw [Subalgebra.coe_map, Set.image_image, Set.image_image]
      simp only [AlgHom.toLinearMap_apply, map_mul]
    show Module.finrank ℂ (Submodule.span ℂ ((fun b => f e * f (p (n + 1) y) * b *
      (f (p (n + 1) y) * f e)) '' ((A (n + 1)).map f : Set C))) = _
    rw [himg, Submodule.span_image]
    exact (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq.symm

end Subfactor
