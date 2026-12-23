/-
Classes in the extended mapping class group and isotopy.
-/
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Lemmas.Topology.Isotopy

/-!
# Mapping classes and isotopy

Two homeomorphisms have one class in the extended mapping class group exactly when they are
isotopic, and the class map respects composition.

## Main results

* `Homeomorph.MappingClassGroup.mk_eq_mk_iff`, `mk_mul`, `mk_surjective`.
-/

namespace Homeomorph.MappingClassGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two homeomorphisms have the same mapping class exactly when they are isotopic. -/
theorem mk_eq_mk_iff {f g : X ≃ₜ X} : mk f = mk g ↔ f.IsotopicB g := by
  refine mk_eq_mk_iff_isotopicThrough.trans ?_
  rw [isotopicThrough_iff, isotopic_iff]
  refine exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun t => ⟨fun ⟨k, _, hk⟩ => ?_, fun h => ?_⟩
  · rw [show (fun x => F (t, x)) = k from funext fun x => (hk x).symm]
    exact k.isHomeomorph
  · exact ⟨h.homeomorph _, Subgroup.mem_top _, fun _ => rfl⟩

/-- The class of a composite is the product of the classes. -/
theorem mk_mul (f g : X ≃ₜ X) : mk (g.trans f) = mk f * mk g :=
  map_mul (QuotientGroup.mk' _) (⟨f, Subgroup.mem_top f⟩ : (⊤ : Subgroup (X ≃ₜ X)))
    ⟨g, Subgroup.mem_top g⟩

/-- Every mapping class is the class of a homeomorphism. -/
theorem mk_surjective : Function.Surjective (mk : (X ≃ₜ X) → MappingClassGroup X) := fun a =>
  let ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ a
  ⟨b.1, hb⟩

end Homeomorph.MappingClassGroup
