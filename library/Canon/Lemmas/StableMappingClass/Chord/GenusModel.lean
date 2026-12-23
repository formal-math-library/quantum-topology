/-
The genus of regions of a chord surface as input of the arc model.
-/
import Canon.Lemmas.StableMappingClass.Chord.ArcModel
import Canon.Lemmas.StableMappingClass.Chord.Cut

/-!
# The genus of regions

The genus of a region with its stabiliser is a genus of regions in the sense of the arc model, and
the systems of arcs of a chord surface have bounded size, so every chord surface has an arc model.

## Main results

* `isRegionGenus_genus`, `exists_card_arcs_bound`.
-/

universe u

namespace StableMappingClass.Chord

variable {π P : Type u} [Group π] [MulAction π P] [LinearOrder P] {H : Subgroup π} {Q : Set P}

/-- The genus of the piece at a region is a genus of regions. -/
theorem isRegionGenus_genus (hS : IsSurface H Q) :
    IsRegionGenus H Q fun R => genus (regionGroup H R) R where
  smul _ hE _ _ hR _ hg := genus_image hS hE hR hg
  cut _ _ hE hE' _ hsub _ _ hxy hnot horb hmem _ _ _ hR hA hB hAR hBR hxA hyA hxB hyB hsB hsA :=
    genus_cut_region hS hE hE' hsub (by simpa using hxy.2.2.1) hnot hmem hxy.1 horb hR hA hB hAR
      hBR hxA hyA hxB hyB hsB hsA

/-- The systems of arcs of a chord surface have bounded size. -/
theorem exists_card_arcs_bound (hS : IsSurface H Q) :
    ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B := by
  classical
  obtain ⟨B, hB⟩ := hS.exists_arcCount_bound
  refine ⟨B, fun ρ hρ => le_trans ?_ (hB _ (isSystem_chordsOf hS hρ))⟩
  have := finite_arcOrbit hS.toIsActing (isSystem_chordsOf hS hρ)
  choose d hd using fun a : Arc H Q => a.2
  have hmem : ∀ a : ρ, dartChord (d a.1) ∈ chordsOf ρ := fun a =>
    ⟨a.1, a.2, (hd a.1).le (dartChord_mem (d a.1))⟩
  let f : ρ → ArcOrbit H Q (chordsOf ρ) := fun a =>
    Quot.mk _ ⟨dartChord (d a.1), hmem a, (d a.1).2.1⟩
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective f fun a b h => ?_
  obtain ⟨g, hg, e⟩ := arcOrbit_mk_eq_iff.mp h
  exact Subtype.ext (Subtype.ext ((hd a.1).symm.trans ((dartOrbit_eq hg e).symm.trans (hd b.1))))

end StableMappingClass.Chord
