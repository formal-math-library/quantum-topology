/-
A mirror group over a closed Seifert group.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.FreePair
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.Horizontal
import Canon.Lemmas.LowDimensionalTopology.Mirror.FreeReflections

/-!
# The fibre in a mirror group

An even element that all elements centralise or invert lies in every subgroup of a mirror, when
these have infinite index: no mirror inverts it, as there are more than two reflections.  So when
the even part is the group of a closed Seifert code, its fibre is an element of infinite order of
`G` in all these subgroups, spanning a normal subgroup.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_incl_eq_of_normalized`.
* `LowDimensionalTopology.MirrorGroup.exists_fibre_mem_of_seifert`.
-/

noncomputable section

open NormalSurfaces.SeifertClass (SeifertGroup)

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- **An even element that all centralise or invert is in every subgroup of a mirror.** -/
theorem exists_incl_eq_of_normalized [Nonempty ι] (hG : ∀ g : G, g * g = 1 → g = 1)
    (hinf : ∀ j, (H j).index = 0) {t : MirrorGroup H} (hev : parity H t = 1) (hne : t ≠ 1)
    (hnorm : ∀ x, x * t * x⁻¹ = t ∨ x * t * x⁻¹ = t⁻¹) :
    ∃ g, t = incl H g ∧ ∀ j, g ∈ H j := by
  have hcomm : ∀ j, Commute t (mirror H j) := fun j => by
    rcases hnorm (mirror H j) with h | h
    · exact (mul_inv_eq_iff_eq_mul.1 h).symm
    · exfalso
      rw [inv_mirror] at h
      have h0 := eq_one_of_inverted hG h
      obtain ⟨a, b, -, hall⟩ :=
        exists_two_letters h0 hev hne (reflection_conj_eq_inv h0 hev hne hnorm)
      obtain ⟨s, u, v, hsu, hsv, huv⟩ := exists_three_letters (hinf j)
      rcases hall s with rfl | rfl <;> rcases hall u with rfl | rfl <;>
        rcases hall v with rfl | rfl <;> simp_all
  have hmem : ∀ j, ∃ g ∈ H j, t = incl H g := fun j => by
    obtain ⟨g, hg, he⟩ := commute_and_parity_iff.1 ⟨hcomm j, hev⟩
    exact ⟨g, hg, he.symm⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨g, -, rfl⟩ := hmem j
  refine ⟨g, rfl, fun k => ?_⟩
  obtain ⟨g', hg', he⟩ := hmem k
  rwa [injective_incl H he]

/-- **When the even part is a closed Seifert group, the fibre is in every subgroup of a
mirror.** -/
theorem exists_fibre_mem_of_seifert [Nonempty ι] (hG : ∀ g : G, g * g = 1 → g = 1)
    (hinf : ∀ j, (H j).index = 0) {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}
    (hadm : ClosedFibred.IsAdmissible ε g α β)
    (e : (parity H).ker ≃* SeifertGroup ε g α β b) :
    ∃ c : G, ¬ IsOfFinOrder c ∧ (Subgroup.zpowers c).Normal ∧ (∀ j, c ∈ H j) ∧
      incl H c = e.symm (PresentedGroup.of none) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨s, u, v, hsu, hsv, huv⟩ := exists_three_letters (hinf j)
  obtain ⟨φ, hφ⟩ := exists_injective_freeGroup hsu hsv huv
  set t : (parity H).ker := e.symm (PresentedGroup.of none)
  have ht : ¬ IsOfFinOrder t := fun hfin => hadm.not_isOfFinOrder (b := b)
    (e.apply_symm_apply (PresentedGroup.of none) ▸ e.toMonoidHom.isOfFinOrder hfin)
  have hU : ∀ y : (parity H).ker, (Subgroup.zpowers y).Normal → y ∈ Subgroup.zpowers t :=
    fun y hy => by
      have h1 := hadm.mem_zpowers_of_freeGroup (φ := e.toMonoidHom.comp φ)
        (e.injective.comp hφ) (x := e y) (by
          rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
          exact hy.map _ e.surjective)
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, e.injective ?_⟩
      simpa [t] using hk
  have htn : (Subgroup.zpowers t).Normal := by
    have := (NormalSurfaces.SeifertClass.normal_zpowers_fibre (ε := ε) (g := g) (α := α) (β := β)
      (b := b)).map e.symm.toMonoidHom e.symm.surjective
    rwa [MonoidHom.map_zpowers] at this
  have hconj : ∀ x : MirrorGroup H, x * (t : MirrorGroup H) * x⁻¹ ∈
      Subgroup.zpowers (t : MirrorGroup H) := fun x => by
    let c : (parity H).ker ≃* (parity H).ker := (MulAut.conjNormal x)
    have hy := htn.map c.toMonoidHom c.surjective
    rw [MonoidHom.map_zpowers] at hy
    obtain ⟨k, hk⟩ := hU _ hy
    exact ⟨k, by simpa [c, MulAut.conjNormal_apply] using congrArg Subtype.val hk⟩
  have ht' : ¬ IsOfFinOrder (t : MirrorGroup H) := fun h =>
    ht (by simpa [isOfFinOrder_iff_pow_eq_one, Subtype.ext_iff] using h)
  have hnorm : ∀ x, x * (t : MirrorGroup H) * x⁻¹ = t ∨
      x * (t : MirrorGroup H) * x⁻¹ = (t : MirrorGroup H)⁻¹ := fun x => by
    obtain ⟨k, hk⟩ := hconj x
    obtain ⟨l, hl⟩ := hconj x⁻¹
    simp only [inv_inv] at hk hl
    have h1 : (t : MirrorGroup H) ^ (k * l) = (t : MirrorGroup H) ^ (1 : ℤ) := by
      rw [zpow_mul, hk, conj_zpow, hl, zpow_one]
      group
    rcases Int.eq_one_or_neg_one_of_mul_eq_one
      ((injective_zpow_iff_not_isOfFinOrder.2 ht') h1) with rfl | rfl
    · exact .inl (hk.symm.trans (zpow_one _))
    · exact .inr (hk.symm.trans (zpow_neg_one _))
  obtain ⟨c, hc, hmem⟩ := exists_incl_eq_of_normalized hG hinf (MonoidHom.mem_ker.1 t.2)
    (fun h => ht' (h ▸ IsOfFinOrder.one)) hnorm
  refine ⟨c, fun h => ht' (hc ▸ (incl H).isOfFinOrder h), ⟨fun y hy x => ?_⟩, hmem, hc.symm⟩
  obtain ⟨n, rfl⟩ := hy
  simp only
  rw [← conj_zpow]
  refine zpow_mem ?_ n
  rcases hnorm (incl H x) with h | h <;>
    rw [hc, ← map_inv, ← map_mul, ← map_mul] at h <;>
    [skip; rw [← map_inv] at h] <;> rw [injective_incl H h]
  · exact Subgroup.mem_zpowers c
  · exact inv_mem (Subgroup.mem_zpowers c)

end LowDimensionalTopology.MirrorGroup
