import Canon.Lemmas.Supplements.TheorySpaces.SignFamilies

/-!
# A family of theories over the classifying space of `ℤ/2` that is not constant

Two families over the classifying space of `ℤ/2` of maps from a sphere spectrum to `Σ²Iℤ(1)` have
the same value at the vertex, so one of them is not homotopic to a constant one.

## Main results

* `Supplements.TheorySpaces.exists_notMem_range_ihomConstMap`
-/

open CategoryTheory Simplicial HigherCat SequentialSpectrum
open CobordismProgram FurtherNotions.TheorySpaces FurtherNotions.CharacterDual

noncomputable section

namespace Supplements.TheorySpaces

/-- **A family of theories that is not constant**: not every family over the classifying space of
`ℤ/2` of maps from a sphere spectrum to `Σ²Iℤ(1)` is homotopic to a constant one. -/
theorem exists_notMem_range_ihomConstMap {P : SequentialSpectrum.{0}}
    (hP : Nonempty (toHomotopyCategory.obj P ≅ toHomotopyCategory.obj sphereSpectrum)) :
    ∃ x : SSet.π₀ ((ihom (nerve (SingleObj ℤˣ))).obj
        (spectrumMaps P (SequentialSpectrum.suspension^[2] andersonDual))),
      x ∉ Set.range (SSet.mapπ₀ (ihomConstMap (nerve (SingleObj ℤˣ)) (spectrumMaps P _))) := by
  let A := SequentialSpectrum.suspension^[2] andersonDual
  let v : (nerve (SingleObj ℤˣ)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star ℤˣ)
  by_contra! h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, -⟩ := Nat.card_eq_two_iff.1 (card_families_sphere hP v
    (SSet.π₀.mk (coherentMapsSpace.ofHom (wedge.zero _ _))))
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨b, rfl⟩ := h y
  have e (c : SSet.π₀ (spectrumMaps P A)) :
      SSet.mapπ₀ (ihomEvalAt _ _ v) (SSet.mapπ₀ (ihomConstMap _ _) c) = c := by
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    rw [mapπ₀_ihomConstMap, mapπ₀_ihomEvalAt]
    exact congrArg SSet.π₀.mk (const_app_vertex c v)
  exact hxy (Subtype.ext (congrArg (SSet.mapπ₀ (ihomConstMap _ _))
    ((e a).symm.trans ((hx.trans hy.symm).trans (e b)))))

end Supplements.TheorySpaces
