/-
Isotopies of homeomorphisms of compact spaces are homeomorphisms that keep the levels.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Isotopies as homeomorphisms that keep the levels

A homotopy through homeomorphisms of a compact space onto a Hausdorff space has continuous inverse
stages, jointly in the parameter: it is a homeomorphism of the cylinders that keeps the levels.

## Main result

* `Homeomorph.isotopicB_iff_exists_homeomorph`
-/

open scoped unitInterval

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Isotopies keep the levels of a homeomorphism of the cylinders.**  Two homeomorphisms of a
compact space onto a Hausdorff space are isotopic exactly when a homeomorphism of `[0,1] × X` onto
`[0,1] × Y` that keeps the first coordinate is the one at the bottom and the other at the top. -/
theorem isotopicB_iff_exists_homeomorph [CompactSpace X] [T2Space Y] {f g : X ≃ₜ Y} :
    f.IsotopicB g ↔ ∃ F : I × X ≃ₜ I × Y, (∀ p, (F p).1 = p.1) ∧ (∀ x, F (0, x) = (0, f x)) ∧
      ∀ x, F (1, x) = (1, g x) := by
  rw [isotopic_iff]
  constructor
  · rintro ⟨F, h0, h1, hF⟩
    have he : Function.Bijective fun p : I × X => (p.1, F p) := by
      refine ⟨fun ⟨t, x⟩ ⟨s, y⟩ h => ?_, fun ⟨t, y⟩ => ?_⟩
      · obtain rfl : t = s := congrArg Prod.fst h
        exact congrArg (Prod.mk t) ((hF t).injective (congrArg Prod.snd h))
      · obtain ⟨x, rfl⟩ := (hF t).surjective y
        exact ⟨(t, x), rfl⟩
    have hc : Continuous (Equiv.ofBijective _ he) := continuous_fst.prodMk F.continuous
    exact ⟨hc.homeoOfEquivCompactToT2, fun p => rfl, fun x => congrArg (Prod.mk 0) (h0 x),
      fun x => congrArg (Prod.mk 1) (h1 x)⟩
  · rintro ⟨F, h, h0, h1⟩
    refine ⟨⟨fun p => (F p).2, by fun_prop⟩, fun x => congrArg Prod.snd (h0 x),
      fun x => congrArg Prod.snd (h1 x), fun t => isHomeomorph_iff_continuous_bijective.2
        ⟨by fun_prop, fun x y hxy => ?_, fun y => ?_⟩⟩
    · exact congrArg Prod.snd (F.injective (Prod.ext ((h (t, x)).trans (h (t, y)).symm) hxy))
    · obtain ⟨⟨s, x⟩, hx⟩ := F.surjective (t, y)
      obtain rfl : s = t := (h (s, x)).symm.trans (congrArg Prod.fst hx)
      exact ⟨x, congrArg Prod.snd hx⟩

end Homeomorph
