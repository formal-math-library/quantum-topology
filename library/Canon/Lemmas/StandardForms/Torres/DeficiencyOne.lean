/-
A presentation of the group of a link with one relator fewer than generators.
-/
import Canon.Lemmas.Alexander.TorresReduction
import Canon.Lemmas.StandardForms.Torres.LastRelator

/-!
# Deficiency one for the groups of links

The Artin automorphism of a braid word fixes the product of all the generators, so the last Artin
relator follows from the others (`StandardForms.Torres.artinRelator_last_mem`).  As every link
with at least two components is a closed braid, its group has a presentation with one relator
fewer than generators at every base point
(`StandardForms.Torres.exists_deficiencyOne_presentation`).
-/

open scoped Manifold
open Metric

namespace StandardForms.Torres

/-- **Deficiency one.**  The group of a link with at least two components has, at every base
point, a presentation with one relator fewer than generators. -/
theorem exists_deficiencyOne_presentation {μ : ℕ} (hμ : 2 ≤ μ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) (x : L.complement) :
    ∃ (n : ℕ) (r : Fin n → FreeGroup (Fin (n + 1))),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ ≠ 0)
  obtain ⟨N, w, f, C, hN, hC, hiso⟩ :=
    Knot.Link.exists_isClosedBraidFrom_isotopic_toSphere (by omega) L
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have := C.toSphere.pathConnectedSpace_complement_sphere
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨y⟩ := (inferInstance : Nonempty C.toSphere.complement)
  obtain ⟨E, -⟩ := hC.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hN y
  obtain ⟨x₁, ⟨Φ⟩⟩ := hiso.exists_mulEquiv_fundamentalGroup_sphere y
  have heq : Subgroup.normalClosure (Set.range fun j : Fin k => Braid.artinRelator w j.castSucc) =
      Subgroup.normalClosure (Set.range (Braid.artinRelator w)) := by
    refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal ?_)
    · rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · exact Subgroup.subset_normalClosure ⟨j, rfl⟩
      · exact artinRelator_last_mem w
  exact ⟨k, fun j => Braid.artinRelator w j.castSucc,
    ⟨((QuotientGroup.quotientMulEquivOfEq heq).trans E).trans (Φ.trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₁ x))⟩⟩

end StandardForms.Torres
