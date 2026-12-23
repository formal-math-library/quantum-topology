/-
A free group with an infinite cyclic normal subgroup is abelian.
-/
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs

/-!
# Free groups with a normalised element

An element of a free group that every conjugation keeps or inverts is central: no element of a
free group is conjugate to its inverse unless it is trivial.  So if it is not trivial the group is
cyclic.  This recognises the annulus among the surfaces with boundary.

## Main results

* `NormalSurfaces.TorusUniqueness.commute_of_forall_conj_eq_or_inv`
-/

namespace NormalSurfaces.TorusUniqueness

/-- A free group in which some non-trivial element is carried to itself or to its inverse by every
conjugation is abelian. -/
theorem commute_of_forall_conj_eq_or_inv {G : Type*} [Group G] [IsFreeGroup G] {c : G}
    (hc : c ≠ 1) (h : ∀ g : G, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) (a b : G) :
    a * b = b * a := by
  have : IsMulTorsionFree G := Canon.isMulTorsionFree_of_isFreeGroup
  -- nothing inverts the element
  have hcomm : ∀ g : G, Commute g c := by
    intro g
    rcases h g with hg | hg
    · exact mul_inv_eq_iff_eq_mul.1 hg
    exfalso
    have hsq : Commute (g * g) c := by
      refine mul_inv_eq_iff_eq_mul.1 ?_
      calc g * g * c * (g * g)⁻¹ = g * (g * c * g⁻¹) * g⁻¹ := by group
        _ = g * c⁻¹ * g⁻¹ := by rw [hg]
        _ = c := by rw [← conj_inv, hg, inv_inv]
    have hgne : g * g ≠ 1 := fun e => by
      have hg1 : g = 1 := pow_left_injective two_ne_zero (by simpa [pow_two] using e)
      rw [hg1, one_mul, inv_one, mul_one] at hg
      exact hc (pow_left_injective two_ne_zero
        (by simpa [pow_two] using eq_inv_iff_mul_eq_one.1 hg))
    obtain ⟨u, hu, hcu⟩ := Canon.inCyclic_of_commute_of_isFreeGroup hsq
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hu
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hcu
    have hfix : g * c ^ i * g⁻¹ = c ^ i := by
      rw [← hj, ← zpow_mul, mul_comm j i, zpow_mul, hi]
      exact mul_inv_eq_iff_eq_mul.2 (((Commute.refl g).mul_right (Commute.refl g)).zpow_right j).eq
    rw [← conj_zpow, hg, inv_zpow, inv_eq_iff_mul_eq_one] at hfix
    have hci : c ^ i = 1 := pow_left_injective two_ne_zero (by simpa [pow_two] using hfix)
    have hi0 : i = 0 := by
      by_contra hne
      exact hc (zpow_left_injective hne (by simpa using hci))
    rw [hi0, zpow_zero] at hi
    exact hgne hi.symm
  -- so the group is cyclic
  classical
  rcases subsingleton_or_nontrivial (IsFreeGroup.Generators G) with hs | hn
  · refine (IsFreeGroup.toFreeGroup G).injective ?_
    rw [map_mul, map_mul]
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with he | ⟨⟨i⟩⟩
    · exact Subsingleton.elim _ _
    · have hgen : ∀ x : FreeGroup (IsFreeGroup.Generators G),
          x ∈ Subgroup.zpowers (FreeGroup.of i) := by
        intro x
        induction x using FreeGroup.induction_on with
        | C1 => exact one_mem _
        | of j => rw [Subsingleton.elim j i]; exact Subgroup.mem_zpowers _
        | inv_of j hj => exact inv_mem hj
        | mul x y hx hy => exact mul_mem hx hy
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen (IsFreeGroup.toFreeGroup G a))
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hgen (IsFreeGroup.toFreeGroup G b))
      rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  · refine absurd ((IsFreeGroup.toFreeGroup G).injective ?_) hc
    rw [map_one, ← Subgroup.mem_bot, ← FreeGroup.center_eq_bot, Subgroup.mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := (IsFreeGroup.toFreeGroup G).surjective y
    rw [← map_mul, ← map_mul, (hcomm x).eq]

end NormalSurfaces.TorusUniqueness
