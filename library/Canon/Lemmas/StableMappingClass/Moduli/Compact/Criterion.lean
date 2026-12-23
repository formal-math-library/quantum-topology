/-
Compactness from the ultrafilters on a dense set.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Compactness from a dense set

A regular space is compact as soon as every ultrafilter on a dense subset converges in it.  This
is how the compactness of the moduli space of stable curves follows from limits of smooth curves.

## Main results

* `StableMappingClass.Moduli.compactSpace_of_dense`: the criterion.
-/

open Set Filter Topology

namespace StableMappingClass.Moduli

/-- A regular space in which every ultrafilter containing a dense set converges is compact. -/
theorem compactSpace_of_dense {X : Type*} [TopologicalSpace X] [RegularSpace X] {A : Set X}
    (hA : Dense A) (h : ∀ V : Ultrafilter X, A ∈ V → ∃ x, (V : Filter X) ≤ 𝓝 x) :
    CompactSpace X := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ => ?_⟩
  let F : Filter X := ⨅ O ∈ {O : Set X | IsOpen O ∧ O ∈ U}, 𝓟 O
  have hF : ∀ O, IsOpen O → O ∈ U → O ∈ F := fun O hO hOU =>
    mem_iInf_of_mem O (mem_iInf_of_mem ⟨hO, hOU⟩ (mem_principal_self O))
  have hne : (F ⊓ 𝓟 A).NeBot := by
    have hdir : DirectedOn (id ⁻¹'o (· ≥ ·)) {O : Set X | IsOpen O ∧ O ∈ U} :=
      fun O hO O' hO' => ⟨O ∩ O', ⟨hO.1.inter hO'.1, inter_mem hO.2 hO'.2⟩, inter_subset_left,
        inter_subset_right⟩
    refine ((hasBasis_biInf_principal hdir
      ⟨univ, isOpen_univ, univ_mem⟩).inf_principal A).neBot_iff.2 fun {O} hO => ?_
    exact hA.inter_open_nonempty O hO.1 (U.nonempty_of_mem hO.2)
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le (F ⊓ 𝓟 A)
  obtain ⟨x, hx⟩ := h V (le_principal_iff.1 (hV.trans inf_le_right))
  refine ⟨x, mem_univ x, fun W hW => ?_⟩
  obtain ⟨N, hN, hNc, hNW⟩ := exists_mem_nhds_isClosed_subset hW
  by_contra hWU
  have hNU : Nᶜ ∈ U :=
    mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hWU) (compl_subset_compl.2 hNW)
  exact Ultrafilter.compl_mem_iff_notMem.1 ((hV.trans inf_le_left) (hF _ hNc.isOpen_compl hNU))
    (hx hN)

end StableMappingClass.Moduli
