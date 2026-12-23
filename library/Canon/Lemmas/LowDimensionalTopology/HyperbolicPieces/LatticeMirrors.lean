/-
The mirrors of a lattice vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers
import Mathlib.Algebra.Group.Conj

/-!
# The mirrors of a lattice vertex

A certified vertex has finitely many classes of odd involutions.  When the mirrors of a marked
vertex are one representative of each, an isomorphism that keeps the parity takes each mirror to
a conjugate of a mirror.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.exists_mirror_list`.
* `LowDimensionalTopology.LatticeData.exists_isConj_mirror`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel
open LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.LatticeData

variable {G J : Type*} [Group G] {D : LatticeData G J}
  {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}

/-- **A certified group has a finite list of the classes of its odd involutions**, one element
for each. -/
theorem IsCertificate.exists_mirror_list (h : D.IsCertificate ρ K) {A : Type*} [Group A]
    (χ : G →* A) :
    ∃ L : List G, L.Pairwise (fun x y => ¬ IsConj x y) ∧ (∀ x ∈ L, x * x = 1 ∧ χ x ≠ 1) ∧
      ∀ g, g * g = 1 → χ g ≠ 1 → ∃ x ∈ L, IsConj g x := by
  classical
  have hclass : ∀ {g x : G}, IsConj g x → g * g = 1 ∧ χ g ≠ 1 → x * x = 1 ∧ χ x ≠ 1 := by
    rintro g _ hgx ⟨hg, hχ⟩
    obtain ⟨c, rfl⟩ := isConj_iff.1 hgx
    exact ⟨by rw [show c * g * c⁻¹ * (c * g * c⁻¹) = c * (g * g) * c⁻¹ by group, hg, mul_one,
      mul_inv_cancel], fun e => hχ (by simpa [map_mul, conj_eq_one_iff] using e)⟩
  have hout : ∀ q : ConjClasses G, ConjClasses.mk (Quotient.out q) = q := fun q => Quotient.out_eq q
  set F := (D.nearList.filter fun x => x * x = 1 ∧ χ x ≠ 1).image ConjClasses.mk with hF
  refine ⟨F.toList.map Quotient.out, ?_, fun x hx => ?_, fun g hg hχ => ?_⟩
  · refine List.pairwise_map.2 (F.nodup_toList.imp fun hne hc => hne ?_)
    have := ConjClasses.mk_eq_mk_iff_isConj.2 hc
    rwa [hout, hout] at this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hq)
    exact hclass (ConjClasses.mk_eq_mk_iff_isConj.1 (hout _)).symm
      (Finset.mem_filter.1 hu).2
  · obtain ⟨u, hu, hgu⟩ := h.exists_isConj_nearList_of_involution hg
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hu, hclass hgu ⟨hg, hχ⟩⟩))), hgu.trans ?_⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.1 (hout _).symm

/-- An isomorphism that keeps the parity takes a mirror that is an odd involution to a conjugate
of a mirror, when every odd involution of the target is conjugate to one. -/
theorem exists_isConj_mirror {H H' : Type} [Group H] [Group H'] {X : MarkedVertex H}
    {X' : MarkedVertex H'}
    (hcover : ∀ g, g * g = 1 → X'.parity g ≠ 1 → ∃ j' ∈ X'.mirrors, IsConj g (X'.mirror j'))
    {ψ : H ≃* H'} (hψ : KeepsParity X X' ψ) {j : ℕ} (hj : X.mirror j * X.mirror j = 1)
    (hodd : X.parity (X.mirror j) ≠ 1) :
    ∃ j' ∈ X'.mirrors, IsConj (ψ (X.mirror j)) (X'.mirror j') :=
  hcover _ (by rw [← map_mul, hj, map_one]) (by rwa [hψ])

end LowDimensionalTopology.LatticeData
