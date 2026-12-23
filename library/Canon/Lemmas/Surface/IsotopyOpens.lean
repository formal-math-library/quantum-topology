/-
Isotopies of a space supported in an open subset restrict to the subset.
-/
import Canon.Lemmas.Surface.Intersection
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restriction of an isotopy to an open subset

An isotopy of a space `X` which is the identity outside a compact subset `K` of an open subset
`U` maps `U` onto itself at every time, and its restriction to `U` is an isotopy of `U` with
compact support.

## Main results

* `Surface.IsotopicWithCompactSupport.of_opens`: a subset `S` of `U` is isotopic in `U`, with
  compact support, to its image under the final map of such an isotopy of `X`.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- Let `h t`, `0 ≤ t ≤ 1`, be an isotopy of a space `X` starting at the identity, and let all
the maps `h t` be the identity outside a compact subset `K` of an open subset `U` of `X`.  Then
every subset `S` of `U` is isotopic in `U`, by an isotopy with compact support, to its image
under `h 1`. -/
theorem IsotopicWithCompactSupport.of_opens {U : TopologicalSpace.Opens X}
    (h : unitInterval → X ≃ₜ X) (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl X) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfix : ∀ t, ∀ x ∉ K, h t x = x) (S : Set U) :
    IsotopicWithCompactSupport S {x : U | ∃ y ∈ S, h 1 (y : X) = (x : X)} := by
  have hmemK : ∀ t x, x ∈ K → h t x ∈ K := fun t x hx => by
    by_contra hn
    have h1 : h t x = x := (h t).injective (hfix t (h t x) hn)
    exact hn (h1.symm ▸ hx)
  have hiff : ∀ t x, x ∈ U ↔ h t x ∈ U := fun t x => by
    by_cases hx : x ∈ K
    · exact ⟨fun _ => hKU (hmemK t x hx), fun _ => hKU hx⟩
    · rw [hfix t x hx]
  refine ⟨fun t => (h t).subtype (hiff t), ?_, ?_, ⟨(↑) ⁻¹' K, ?_, ?_⟩, ?_⟩
  · exact Continuous.subtype_mk
      (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  · ext x
    simp [h0]
  · rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : ((↑) : U → X) '' ((↑) ⁻¹' K) = K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
    rw [e]
    exact hK
  · intro t x hx
    exact Subtype.ext (hfix t x hx)
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, Subtype.ext hyx⟩

end Surface
