/-
Two involutions of a mirror group with a product kept up to inversion.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser

/-!
# Inverted pairs in mirror groups

For the boundary groups of an interval bundle over a surface, two with the whole group or one of
index two, the mirror group has two odd involutions whose product every element keeps up to
inversion: the two mirrors, or the mirror and its conjugate by an element outside the subgroup.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_invertedPair_of_top`,
  `LowDimensionalTopology.MirrorGroup.exists_invertedPair_of_index_two`.
-/

namespace LowDimensionalTopology.MirrorGroup

/-- Conjugation that fixes or swaps the members of a set of generators of the product. -/
theorem conj_mul_eq_or_eq_inv {L : Type*} [Group L] {g r r' : L} (hr : r * r = 1)
    (hr' : r' * r' = 1) (h : g * r * g⁻¹ = r ∧ g * r' * g⁻¹ = r' ∨
      g * r * g⁻¹ = r' ∧ g * r' * g⁻¹ = r) :
    g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹ := by
  rw [show g * (r * r') * g⁻¹ = g * r * g⁻¹ * (g * r' * g⁻¹) by group, mul_inv_rev,
    inv_eq_of_mul_eq_one_right hr, inv_eq_of_mul_eq_one_right hr']
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> simp

/-- Each of two involutions inverts their product. -/
theorem conj_mul_self {L : Type*} [Group L] {r r' : L} (hr : r * r = 1) (hr' : r' * r' = 1) :
    r * (r * r') * r⁻¹ = (r * r')⁻¹ ∧ r' * (r * r') * r'⁻¹ = (r * r')⁻¹ := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hr, inv_eq_of_mul_eq_one_right hr', ← mul_assoc r r,
    hr, one_mul]
  exact ⟨rfl, by rw [mul_assoc, mul_assoc r, hr', mul_one]⟩

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A product kept up to inversion by the generators is kept by all elements. -/
theorem conj_mul_of_generators {r r' : MirrorGroup H}
    (hincl : ∀ g, incl H g * (r * r') * (incl H g)⁻¹ = r * r' ∨
      incl H g * (r * r') * (incl H g)⁻¹ = (r * r')⁻¹)
    (hmirror : ∀ j, mirror H j * (r * r') * (mirror H j)⁻¹ = r * r' ∨
      mirror H j * (r * r') * (mirror H j)⁻¹ = (r * r')⁻¹) (x : MirrorGroup H) :
    x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹ := by
  set t := r * r'
  have step : ∀ y z : MirrorGroup H, (y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹) →
      (z * t * z⁻¹ = t ∨ z * t * z⁻¹ = t⁻¹) →
      y * z * t * (y * z)⁻¹ = t ∨ y * z * t * (y * z)⁻¹ = t⁻¹ := by
    intro y z hy hz
    rw [show y * z * t * (y * z)⁻¹ = y * (z * t * z⁻¹) * y⁻¹ by group]
    rcases hz with hz | hz <;> rw [hz]
    · exact hy
    · rw [show y * t⁻¹ * y⁻¹ = (y * t * y⁻¹)⁻¹ by group]
      rcases hy with hy | hy <;> simp [hy]
  induction x using induction_left with
  | one => simp
  | incl_mul g y hy => exact step _ _ (hincl g) hy
  | mirror_mul j y hy => exact step _ _ (hmirror j) hy

/-- **Two mirrors with the whole group form an inverted pair.** -/
theorem exists_invertedPair_of_top {i j : ι} (hij : i ≠ j) (hall : ∀ k, k = i ∨ k = j)
    (hi : H i = ⊤) (hj : H j = ⊤) :
    ∃ r r' : MirrorGroup H, r * r = 1 ∧ parity H r ≠ 1 ∧ r' * r' = 1 ∧ parity H r' ≠ 1 ∧
      r ≠ r' ∧ ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹ := by
  classical
  refine ⟨mirror H i, mirror H j, mirror_mul_self H i, by simp, mirror_mul_self H j, by simp,
    fun h => ?_, conj_mul_of_generators (fun g => ?_) fun k => ?_⟩
  · have := congrArg (lift (H := H) (L := Multiplicative (ZMod 2)) 1
      (fun k => if k = i then Multiplicative.ofAdd 1 else 1)
      (fun k => by split_ifs <;> decide) fun _ _ _ => Commute.one_left _) h
    simp [hij.symm] at this
  · have hc : ∀ k : ι, H k = ⊤ → incl H g * mirror H k * (incl H g)⁻¹ = mirror H k := fun k hk =>
      by rw [(commute_mirror H (hk ▸ Subgroup.mem_top g)).eq, mul_inv_cancel_right]
    exact conj_mul_eq_or_eq_inv (mirror_mul_self H i) (mirror_mul_self H j)
      (Or.inl ⟨hc i hi, hc j hj⟩)
  · rcases hall k with rfl | rfl
    · exact Or.inr (conj_mul_self (mirror_mul_self H k) (mirror_mul_self H j)).1
    · exact Or.inr (conj_mul_self (mirror_mul_self H i) (mirror_mul_self H k)).2

/-- **A mirror with a subgroup of index two and its conjugate form an inverted pair.** -/
theorem exists_invertedPair_of_index_two [Subsingleton ι] {i : ι} (hi : (H i).index = 2) :
    ∃ r r' : MirrorGroup H, r * r = 1 ∧ parity H r ≠ 1 ∧ r' * r' = 1 ∧ parity H r' ≠ 1 ∧
      r ≠ r' ∧ ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹ := by
  obtain ⟨t, ht⟩ : ∃ t, t ∉ H i := by
    by_contra! h
    rw [(Subgroup.eq_top_iff' _).2 h, Subgroup.index_top] at hi
    omega
  set r := mirror H i
  set r' := incl H t * r * (incl H t)⁻¹ with hr'
  have hsq : r' * r' = 1 := by
    rw [hr', show incl H t * r * (incl H t)⁻¹ * (incl H t * r * (incl H t)⁻¹) =
      incl H t * (r * r) * (incl H t)⁻¹ by group]
    simp [r]
  refine ⟨r, r', mirror_mul_self H i, by simp [r], hsq, by simp [hr', r], fun h => ht ?_,
    conj_mul_of_generators (fun g => conj_mul_eq_or_eq_inv (mirror_mul_self H i) hsq ?_)
      fun j => ?_⟩
  · obtain ⟨g, hg, he⟩ := (commute_and_parity_iff (H := H) (x := incl H t) (j := i)).1
      ⟨(eq_mul_inv_iff_mul_eq.1 h).symm, parity_incl H t⟩
    exact injective_incl H he ▸ hg
  · have hfix : ∀ a ∈ H i, incl H a * r * (incl H a)⁻¹ = r := fun a ha => by
      rw [(commute_mirror H ha).eq, mul_inv_cancel_right]
    have hconj : ∀ a b : G, incl H a * (incl H b * r * (incl H b)⁻¹) * (incl H a)⁻¹ =
        incl H (a * b) * r * (incl H (a * b))⁻¹ := fun a b => by
      simp only [map_mul]
      group
    have hcoset : ∀ a, t⁻¹ * a ∈ H i → incl H a * r * (incl H a)⁻¹ = r' := fun a ha => by
      rw [← mul_inv_cancel_left t a, ← hconj, hfix _ ha]
    have hiff : ∀ a b, a * b ∈ H i ↔ (a ∈ H i ↔ b ∈ H i) := fun a b =>
      Subgroup.mul_mem_iff_of_index_two hi
    have ht' : t⁻¹ ∉ H i := mt (H i).inv_mem_iff.1 ht
    by_cases hg : g ∈ H i
    · refine Or.inl ⟨hfix g hg, ?_⟩
      rw [hr', hconj]
      exact hcoset _ ((hiff _ _).2 (iff_of_false ht' (mt (hiff g t).1 (by simp [hg, ht]))))
    · refine Or.inr ⟨hcoset g ((hiff _ _).2 (iff_of_false ht' hg)), ?_⟩
      rw [hr', hconj]
      exact hfix _ ((hiff _ _).2 (iff_of_false hg ht))
  · rw [Subsingleton.elim j i]
    exact Or.inr (conj_mul_self (mirror_mul_self H i) hsq).1

end LowDimensionalTopology.MirrorGroup
