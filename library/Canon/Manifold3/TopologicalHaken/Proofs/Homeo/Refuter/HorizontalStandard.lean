/-
The horizontal fibred vertices are standard vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# Horizontal standard vertices

A marked vertex of the horizontal model is a rigid standard vertex, also seen with some of its
ends only: two ends share only the fibre, as the circles of a large base are malnormal.

## Main results

* `LowDimensionalTopology.Refuter.isStandardVertex_horizontal`.
* `LowDimensionalTopology.Refuter.fillsEnds_horizontal`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Splitting DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {G : Type} [Group G] {X : MarkedVertex G} {ε : Bool} {g n : ℕ} {es ms : List ℕ}
  {e : G ≃* HorizontalGroup ε g n}

/-- An element of an end, in the model. -/
theorem mem_range_horizontal (h : IsHorizontalVertex X ε g n es ms e) (j : Fin n) :
    ∃ x, ∀ z, z ∈ (X.mark (es.getD j 0)).range ↔
      (x⁻¹ * e z * x).right ∈ Subgroup.zpowers (basePeriph j) := by
  obtain ⟨m, x, hm, hx⟩ := h.mark j
  refine ⟨x, fun z => ?_⟩
  rw [hm, ← mem_range_horizontalEnd]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by rw [hx]; group⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, e.injective (by rw [hx, hv]; group)⟩

/-- **The even part of a horizontal vertex is rigid.** -/
theorem isRigid_horizontal_even (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ)) :
    IsRigid ↥(horizontalParity : HorizontalGroup ε g n →* _).ker := by
  have hev : ∀ f : HorizontalBase ε g n,
      horizontalParity (SemidirectProduct.inr f : HorizontalGroup ε g n) = 1 := fun f => by
    rw [horizontalParity_apply, SemidirectProduct.left_inr, map_one]
  refine isRigid_of_normal_cyclic ⟨horizontalFibre, by
    rw [MonoidHom.mem_ker, horizontalParity_apply]; rfl⟩ (fun m hm => ?_) (fun y => ?_) ?_
  · have h1 : (horizontalFibre : HorizontalGroup ε g n) ^ m = 1 :=
      by simpa using congrArg Subtype.val hm
    rw [horizontalFibre, ← map_zpow, ← map_one (SemidirectProduct.inl (φ := baseAction ε g n)),
      SemidirectProduct.inl_inj, r_one_zpow, one_def, DihedralGroup.r.injEq] at h1
    exact h1
  · exact (conj_horizontalFibre (y : HorizontalGroup ε g n)).imp
      (fun e => Subtype.ext e) fun e => Subtype.ext e
  · obtain ⟨a, b, hab⟩ := exists_not_commute_sq_base hL
    exact ⟨⟨SemidirectProduct.inr a, hev a⟩, ⟨SemidirectProduct.inr b, hev b⟩, fun hc => hab (by
      have h1 := congrArg (fun w => SemidirectProduct.right w.val) hc
      rw [commute_iff_eq]
      simpa using h1)⟩

/-- **A horizontal vertex is standard**, with any of its ends. -/
theorem isStandardVertex_horizontal (h : IsHorizontalVertex X ε g n es ms e) {small : Prop}
    (hsmall : ¬small) {l : List ℕ} (hl : l ⊆ X.ends) :
    IsStandardVertex { X with ends := l } small where
  fibre_conj y := by
    show y * X.fibre * y⁻¹ = X.fibre ∨ y * X.fibre * y⁻¹ = X.fibre⁻¹
    refine (conj_horizontalFibre (e y)).imp (fun hy => e.injective ?_) fun hy => e.injective ?_
    all_goals simpa [h.fibre] using hy
  torsionFree a ha hfin := e.injective (by
    rw [map_one]
    exact eq_one_of_isOfFinOrder_horizontal h.large.bordered ((h.parity a).symm.trans ha)
      (e.toMonoidHom.isOfFinOrder hfin))
  injective i hi := by
    obtain ⟨j, rfl⟩ := h.exists_circle (hl hi)
    obtain ⟨m, x, hm, hx⟩ := h.mark j
    show (X.mark (es.getD j 0)).Injective
    rw [hm]
    intro v w hvw
    have e1 := congrArg e hvw
    rw [hx, hx] at e1
    exact injective_horizontalEnd h.large j (mul_left_cancel (mul_right_cancel e1))
  evenEnd i hi := by
    obtain ⟨j, rfl⟩ := h.exists_circle (hl hi)
    obtain ⟨m, x, hm, hx⟩ := h.mark j
    show IsEvenEnd X.parity (X.mark (es.getD j 0))
    rw [hm]
    constructor <;> intro v <;>
      rw [h.parity, hx, map_mul, map_mul, map_inv, mul_inv_cancel_comm, parity_horizontalEnd]
    exacts [map_one _, rfl]
  star _ i hi i' hi' z hz a ha hza hev := by
    obtain ⟨j, rfl⟩ := h.exists_circle (hl hi)
    obtain ⟨j', rfl⟩ := h.exists_circle (hl hi')
    obtain ⟨x, hx⟩ := mem_range_horizontal h j
    obtain ⟨x', hx'⟩ := mem_range_horizontal h j'
    obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1 ((hx a).1 ha)
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 ((hx' _).1 hza)
    rcases eq_or_ne p 0 with rfl | hp0
    · -- an even element over the neutral element of the base
      rw [zpow_zero, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right] at hp
      have ha1 : (e a).right = 1 := by
        calc (e a).right = x.right * (x.right⁻¹ * (e a).right * x.right) * x.right⁻¹ := by group
          _ = 1 := by rw [← hp]; group
      have hev' : dihedralParity (e a).left = 1 := by
        rw [← horizontalParity_apply, ← h.parity]
        exact hev
      rcases hleft : (e a).left with k | k <;> rw [hleft] at hev'
      · refine ⟨1, one_pos, k, e.injective ?_⟩
        show e (a ^ 1) = e (X.fibre ^ (show ℤ from k))
        rw [pow_one, map_zpow, h.fibre, horizontalFibre, ← map_zpow, r_one_zpow]
        exact SemidirectProduct.ext hleft ha1
      · exact absurd hev' (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
    · exfalso
      obtain ⟨hjj, hmem⟩ := eq_and_mem_of_conj_basePeriph h.large hp0
        (b := x'.right⁻¹ * (e z).right⁻¹ * x.right) (q := q) (k := j') (by
          rw [hp, hq]
          simp only [map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
          group)
      subst hjj
      refine hz rfl ((hx z).2 ?_)
      -- the two conjugators at one end agree
      have hxx : ∀ w : G, (x⁻¹ * e w * x).right ∈ Subgroup.zpowers (basePeriph j) ↔
          (x'⁻¹ * e w * x').right ∈ Subgroup.zpowers (basePeriph j) := fun w =>
        (hx w).symm.trans (hx' w)
      have e1 := (hxx (e.symm (x * horizontalEnd j (Multiplicative.ofAdd 1, 1) * x⁻¹))).1 (by
        simp [horizontalEnd_right, mul_assoc, Subgroup.mem_zpowers])
      obtain ⟨p₁, hp₁⟩ := Subgroup.mem_zpowers_iff.1 e1
      have hd := (eq_and_mem_of_conj_basePeriph h.large one_ne_zero (j := j)
        (b := x'.right⁻¹ * x.right) (k := j) (q := p₁) (by
          rw [hp₁]
          simp [horizontalEnd_right, mul_assoc])).2
      have := inv_mem (mul_mem (inv_mem hd) hmem)
      simpa [mul_assoc] using this
  rigid _ := by
    refine (isRigid_horizontal_even h.large).congr
      ((e.symm.subgroupMap horizontalParity.ker).trans (MulEquiv.subgroupCongr ?_))
    ext a
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, h.parity, MonoidHom.coe_coe]
    exact ⟨fun ⟨b, hb, hba⟩ => by rw [← hba, e.apply_symm_apply, hb],
      fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩
  small_end hs := absurd hs hsmall
  small_squares hs := absurd hs hsmall

/-- A horizontal vertex with all its ends glued fills its ends. -/
theorem fillsEnds_horizontal (h : IsHorizontalVertex X ε g n es ms e) {G' : Type} [Group G']
    (X' : MarkedVertex G') {glued : List ℕ} (hglued : es ⊆ glued) : FillsEnds X X' glued :=
  fillsEnds_of_subset (h.ends ▸ hglued)

end LowDimensionalTopology.Refuter
