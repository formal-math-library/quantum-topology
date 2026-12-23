/-
The fibre of a bordered Seifert group is kept by isomorphisms that keep the boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants

/-!
# The fibre and the boundary subgroups

An isomorphism of large bordered Seifert groups that carries each boundary subgroup onto a
conjugate of a boundary subgroup carries the fibre to a power of the fibre: in every
filling the image of the fibre would generate a finite cyclic normal subgroup of an infinite
orbifold group, and there is none.

## Main results

* `LowDimensionalTopology.SeifertBordered.peripheralSubgroup`: the boundary subgroups.
* `LowDimensionalTopology.SeifertBordered.exists_map_fibre`: the fibre goes to a power of the fibre.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- The subgroup of a boundary torus. -/
def peripheralSubgroup (j : Fin n) : Subgroup (BorderedGroup ε g n α β) :=
  Subgroup.closure {periph j, fibre}

/-- The elements of a boundary subgroup. -/
theorem mem_peripheralSubgroup {j : Fin n} {x : BorderedGroup ε g n α β} :
    x ∈ peripheralSubgroup j ↔ ∃ p q : ℤ, periph j ^ p * fibre ^ q = x :=
  ⟨fun h => by
    have hc := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) j
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
    | one => exact ⟨0, 0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, q, rfl⟩ := hx
      obtain ⟨p', q', rfl⟩ := hy
      refine ⟨p + p', q + q', ?_⟩
      rw [zpow_add, zpow_add, (hc.zpow_zpow p' q).symm.mul_mul_mul_comm]
    | inv x _ hx =>
      obtain ⟨p, q, rfl⟩ := hx
      exact ⟨-p, -q, by rw [zpow_neg, zpow_neg, (hc.zpow_zpow p q).eq, mul_inv_rev]⟩,
   by
    rintro ⟨p, q, rfl⟩
    refine mul_mem (zpow_mem ?_ p) (zpow_mem ?_ q) <;> refine Subgroup.subset_closure ?_ <;> simp⟩

/-- An element of a boundary subgroup in the orbifold group of a filling. -/
theorem toOrbifold_fill_periph (P : ℕ) (j : Fin n) (p q : ℤ) :
    toOrbifold ε g (fillOrders α n P) (Fin.append β fun _ : Fin n => (0 : ℤ)) 0
        (fill P (fun _ => 0) (periph j ^ p * fibre ^ q)) =
      PresentedGroup.of (cone (Fin.natAdd r j)) ^ p := by
  rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, fill_fibre, periph, fill_of]
  simp [toOrbifold]

/-- **The boundary exponent of an element with a normal cyclic subgroup is zero.** -/
theorem IsLarge.exponent_eq_zero (hL : IsLarge ε g n α) {j : Fin n} {x y : BorderedGroup ε g n α β}
    {p q : ℤ} (hx : x = y * (periph j ^ p * fibre ^ q) * y⁻¹)
    (hn : (Subgroup.zpowers x).Normal) : p = 0 := by
  by_contra hp
  set P := p.natAbs + 7
  have h7 : 7 ≤ P := by omega
  have h2 : 2 ≤ P := by omega
  have := hL.infinite_fill h7
  have hA := two_le_fillOrders (n := n) hL.two_le h2
  let π := (toOrbifold ε g (fillOrders α n P) (Fin.append β fun _ : Fin n => (0 : ℤ)) 0).comp
    (fill (α := α) (β := β) P fun _ => 0)
  have hπ : Function.Surjective π := fun z => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ z
    refine ⟨PresentedGroup.mk _ (liftWord w), ?_⟩
    refine (DFunLike.congr_fun (FreeGroup.ext_hom (π.comp ((PresentedGroup.mk
      (borderedRels ε g n α β)).comp liftWord)) (PresentedGroup.mk _) fun a => ?_) w)
    simp only [MonoidHom.comp_apply, liftWord, FreeGroup.map.of, π]
    show toOrbifold _ _ _ _ _ (fill P _ (PresentedGroup.of (some a))) = _
    rw [fill_of]
    exact PresentedGroup.toGroup.of _
  have hnorm : (Subgroup.zpowers (π x)).Normal := by
    have := hn.map π hπ
    rwa [MonoidHom.map_zpowers] at this
  set c : OrbifoldGroup ε g (fillOrders α n P) := PresentedGroup.of (cone (Fin.natAdd r j)) with hc
  have hord : orderOf c = P := by
    rw [hc, hL.orderOf_cone h2]
    simp [fillOrders]
  have hval : π x = π y * c ^ p * (π y)⁻¹ := by
    rw [hx, map_mul, map_mul, map_inv, hc, ← toOrbifold_fill_periph (β := β) P j p q]
    rfl
  have hfin : IsOfFinOrder (π x) := by
    rw [hval]
    exact (MulAut.conj (π y)).toMonoidHom.isOfFinOrder
      (orderOf_pos_iff.1 (by rw [hord]; omega)).zpow
  have h1 := (isOrbifoldSystem (ε := ε) (g := g) (α := fillOrders α n P) fun i =>
    ne_of_gt (zero_lt_two.trans_le (hA i))).eq_one_of_normal_zpowers hfin hnorm
  rw [hval, conj_eq_one_iff, ← orderOf_dvd_iff_zpow_eq_one, hord] at h1
  have := Int.natAbs_le_of_dvd_ne_zero h1 hp
  omega

/-- The fibre has infinite order. -/
theorem IsLarge.fibre_zpow_eq_one (hL : IsLarge ε g n α) {m : ℤ}
    (h : (fibre : BorderedGroup ε g n α β) ^ m = 1) : m = 0 := by
  have := hL.infinite_fill (P := 7) le_rfl
  have hA := two_le_fillOrders (n := n) (P := 7) hL.two_le (by omega)
  have h1 := congrArg (fill (α := α) (β := β) 7 fun _ : Fin n => (0 : ℤ)) h
  rw [map_zpow, fill_fibre, map_one] at h1
  have hinf : ¬ IsOfFinOrder (PresentedGroup.of none :
      SeifertGroup ε g (fillOrders α n 7) (Fin.append β fun _ : Fin n => (0 : ℤ)) 0) :=
    not_isOfFinOrder_fibre (fun i => ne_of_gt (zero_lt_two.trans_le (hA i)))
      (hL.orderOf_cone (by omega))
  exact injective_zpow_iff_not_isOfFinOrder.2 hinf (by simpa using h1)

/-- The fibre generates a normal subgroup. -/
theorem normal_zpowers_fibre_bordered :
    (Subgroup.zpowers (fibre : BorderedGroup ε g n α β)).Normal :=
  ⟨fun x hx y => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← conj_zpow, conj_fibre_bordered, ← zpow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩

/-- The image of the fibre under an isomorphism that keeps the boundary is a power of the
fibre. -/
theorem exists_map_fibre (hL' : IsLarge ε' g' n' α') (hn : 0 < n)
    (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β') {σ : Fin n → Fin n'}
    {y : Fin n → BorderedGroup ε' g' n' α' β'}
    (hφ : ∀ j, ∀ x ∈ peripheralSubgroup j, (y j)⁻¹ * φ x * y j ∈ peripheralSubgroup (σ j)) :
    ∃ m : ℤ, φ fibre = fibre ^ m := by
  obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1
    (hφ ⟨0, hn⟩ fibre (Subgroup.subset_closure (Or.inr rfl)))
  have hx : φ fibre = y ⟨0, hn⟩ * (periph (σ ⟨0, hn⟩) ^ p * fibre ^ q) * (y ⟨0, hn⟩)⁻¹ := by
    rw [hpq]
    group
  have hnorm : (Subgroup.zpowers (φ (fibre : BorderedGroup ε g n α β))).Normal := by
    have := (normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n) (α := α) (β := β)).map
      φ.toMonoidHom φ.surjective
    rwa [MonoidHom.map_zpowers] at this
  obtain rfl := hL'.exponent_eq_zero hx hnorm
  refine ⟨((sign (y ⟨0, hn⟩) : ℤˣ) : ℤ) * q, ?_⟩
  rw [hx, zpow_zero, one_mul, ← conj_zpow, conj_fibre_bordered, ← zpow_mul]

end LowDimensionalTopology.SeifertBordered
