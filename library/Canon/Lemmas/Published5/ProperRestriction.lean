/-
Restriction of irreducible representations along a surjective homomorphism is a proper map.
-/
import Canon.Lemmas.SU2Rep.HomSpace
import Canon.Lemmas.SU2Rep.LocusMap
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Restriction of representations is proper

Representation spaces in `SU(2)` are compact.  Along a surjective homomorphism a representation is
irreducible exactly if its restriction is, so restriction is a proper map between the irreducible
loci, which need not be compact.

## Main results

* `Published5.isProperMap_of_isRestriction`: restriction is proper.
-/

open SU2Rep Set

namespace Published5

attribute [local instance] homTopology

variable {Γ Γ' : Type*} [Group Γ] [Group Γ'] {φ : Γ' →* Γ}
  {r : irreducibleLocus Γ → irreducibleLocus Γ'}

/-- Restriction along a surjective homomorphism is a proper map between irreducible loci. -/
theorem isProperMap_of_isRestriction (hφ : Function.Surjective φ)
    (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1) : IsProperMap r := by
  have : CompactSpace (RepSpace Γ) := compactSpace_quotient isInducing_homTopology (conjSetoid Γ)
  have : T2Space (RepSpace Γ') := t2Space_repSpace
  obtain ⟨R, hR, hRmk⟩ := exists_continuous_restriction φ
  have hpre : irreducibleLocus Γ = R ⁻¹' irreducibleLocus Γ' := by
    ext x
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
    change RepSpace.mk ρ ∈ irreducibleLocus Γ ↔ R (RepSpace.mk ρ) ∈ irreducibleLocus Γ'
    rw [hRmk, mk_mem_irreducibleLocus_iff, mk_mem_irreducibleLocus_iff]
    exact ⟨fun h => isIrreducible_comp_of_surjective h hφ, fun h W hW => h W fun γ => hW (φ γ)⟩
  have h := (hR.isProperMap.restrictPreimage (irreducibleLocus Γ')).comp
    (Homeomorph.setCongr hpre).isProperMap
  convert h
  funext ⟨x, hx⟩
  obtain ⟨ρ, rfl, -⟩ := id hx
  exact Subtype.ext ((eq_mk_of_isRestriction (hr ⟨RepSpace.mk ρ, hx⟩)).trans (hRmk ρ).symm)

end Published5
