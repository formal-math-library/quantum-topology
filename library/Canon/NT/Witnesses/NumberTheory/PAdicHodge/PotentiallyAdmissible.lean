import Canon.NumberTheory.PAdicHodge.PotentiallyAdmissible
import Mathlib.FieldTheory.KrullTopology

namespace NT.Witnesses.NumberTheory.PAdicHodge.PotentiallyAdmissible

/-- The open subgroups of a topological group form a `⊓`-closed family (`G` itself is open). -/
def openSubgroupFamily (G : Type*) [Group G] [TopologicalSpace G] :
    Subgroup.InfClosedFamily G where
  sets := {H | IsOpen (H : Set G)}
  nonempty := ⟨⊤, isOpen_univ⟩
  infClosed _ hH₁ _ hH₂ := IsOpen.inter hH₁ hH₂

/-- Fontaine's family `𝓗` of open subgroups of `G_{ℚ_2} = Gal(ℚ̄_2/ℚ_2)` (Krull topology).
See more: Fontaine, Représentations p-adiques semi-stables, §1.8.1–1.8.3. -/
noncomputable def galoisOpenSubgroupFamily : Subgroup.InfClosedFamily Gal(PadicAlgCl 2/ℚ_[2]) :=
  openSubgroupFamily _

/-- A subgroup of `G_{ℚ_2}` lies in the family iff it is open for the Krull topology. -/
theorem mem_galoisOpenSubgroupFamily_iff (H : Subgroup Gal(PadicAlgCl 2/ℚ_[2])) :
    H ∈ galoisOpenSubgroupFamily.sets ↔ IsOpen (H : Set Gal(PadicAlgCl 2/ℚ_[2])) :=
  Iff.rfl

end NT.Witnesses.NumberTheory.PAdicHodge.PotentiallyAdmissible
