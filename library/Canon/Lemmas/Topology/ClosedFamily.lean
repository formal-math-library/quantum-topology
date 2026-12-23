/-
Two spaces covered by the same finite family of closed images are homeomorphic.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Spaces covered by finitely many closed images of one space

Let `X` and `Y` be topological spaces and let `h i : T → X` and `g i : T → Y` be two finite
families of continuous closed maps from one space `T`, each family jointly surjective.  If the
two families have the same coincidences, `h i s = h j t ↔ g i s = g j t`, then `X` and `Y` are
homeomorphic, by a homeomorphism that sends `h i t` to `g i t`: both spaces are the same quotient
of the disjoint union of copies of `T`.

## Main statements

* `exists_homeomorph_of_isClosedMap_family`
-/

open Set

variable {ι T X Y : Type*} [Finite ι] [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- A map `F : X → Y` that sends `h i t` to `g i t`, for a jointly surjective finite family of
closed maps `h i : T → X` and a family of continuous maps `g i : T → Y`, is continuous. -/
theorem continuous_of_isClosedMap_family {h : ι → T → X} {g : ι → T → Y}
    (hcl : ∀ i, IsClosedMap (h i)) (hs : ∀ x, ∃ i t, h i t = x) (gc : ∀ i, Continuous (g i))
    {F : X → Y} (hF : ∀ i t, F (h i t) = g i t) : Continuous F := by
  refine continuous_iff_isClosed.2 fun K hK => ?_
  have h1 : F ⁻¹' K = ⋃ i, h i '' (g i ⁻¹' K) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨i, t, rfl⟩ := hs x
      exact ⟨i, t, by rwa [← hF], rfl⟩
    · rintro ⟨i, t, ht, rfl⟩
      rwa [hF]
  rw [h1]
  exact isClosed_iUnion_of_finite fun i => hcl i _ (hK.preimage (gc i))

/-- Two topological spaces that are covered by the images of finite families `h i : T → X` and
`g i : T → Y` of continuous closed maps from one space, with the same coincidences, are
homeomorphic by a map sending `h i t` to `g i t`. -/
theorem exists_homeomorph_of_isClosedMap_family {h : ι → T → X} {g : ι → T → Y}
    (hc : ∀ i, Continuous (h i)) (hcl : ∀ i, IsClosedMap (h i)) (hs : ∀ x, ∃ i t, h i t = x)
    (gc : ∀ i, Continuous (g i)) (gcl : ∀ i, IsClosedMap (g i)) (gs : ∀ y, ∃ i t, g i t = y)
    (hg : ∀ i j s t, h i s = h j t ↔ g i s = g j t) :
    ∃ F : X ≃ₜ Y, ∀ i t, F (h i t) = g i t := by
  choose a b hab using hs
  choose c d hcd using gs
  have hF : ∀ i t, g (a (h i t)) (b (h i t)) = g i t := fun i t =>
    (hg _ _ _ _).1 (hab (h i t))
  have hG : ∀ i t, h (c (g i t)) (d (g i t)) = h i t := fun i t =>
    (hg _ _ _ _).2 (hcd (g i t))
  refine ⟨⟨⟨fun x => g (a x) (b x), fun y => h (c y) (d y), fun x => ?_, fun y => ?_⟩, ?_, ?_⟩,
    hF⟩
  · exact (hG _ _).trans (hab x)
  · exact (hF _ _).trans (hcd y)
  · exact continuous_of_isClosedMap_family hcl (fun x => ⟨a x, b x, hab x⟩) gc hF
  · exact continuous_of_isClosedMap_family gcl (fun y => ⟨c y, d y, hcd y⟩) hc hG
