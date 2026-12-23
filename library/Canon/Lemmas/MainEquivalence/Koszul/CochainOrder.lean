import Canon.Lemmas.MainEquivalence.Koszul.Cochains

/-!
# The order of the operators of a Koszul complex

The cohomology of the Koszul cochains does not depend on the order of the endomorphisms.
-/

noncomputable section

open CochainComplex

namespace Koszul

variable {n n' : ℕ} (e : Fin n ≃ Fin n')

/-- The pairs of elements that a bijection puts in the other order. -/
def inversions (t : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (t ×ˢ t).filter fun x => x.1 < x.2 ∧ e x.2 < e x.1

theorem card_inversions {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) :
    (inversions e t).card = (inversions e (t.erase i)).card +
      ((t.filter fun j => i < j ∧ e j < e i).card +
        (t.filter fun j => j < i ∧ e i < e j).card) := by
  have h1 : inversions e t = inversions e (t.erase i) ∪
      (((t.filter fun j => i < j ∧ e j < e i).image fun j => (i, j)) ∪
        (t.filter fun j => j < i ∧ e i < e j).image fun j => (j, i)) := by
    ext ⟨a, b⟩
    simp only [inversions, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hab'⟩
      by_cases h : a = i
      · exact .inr (.inl ⟨b, ⟨hb, h ▸ hab, h ▸ hab'⟩, h.symm, rfl⟩)
      by_cases h' : b = i
      · exact .inr (.inr ⟨a, ⟨ha, h' ▸ hab, h' ▸ hab'⟩, rfl, h'.symm⟩)
      exact .inl ⟨⟨⟨h, ha⟩, h', hb⟩, hab, hab'⟩
    · rintro (⟨⟨⟨-, ha⟩, -, hb⟩, h⟩ | ⟨j, ⟨hj, h⟩, rfl, rfl⟩ | ⟨j, ⟨hj, h⟩, rfl, rfl⟩)
      exacts [⟨⟨ha, hb⟩, h⟩, ⟨⟨hi, hj⟩, h⟩, ⟨⟨hj, hi⟩, h⟩]
  rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
  · rw [Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l, hl, h⟩ := Finset.mem_image.1 hx'
    have h2 := (Finset.mem_filter.1 hj).2.1
    rw [← (Prod.mk.inj h).2] at h2
    exact lt_irrefl _ h2
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hx hx'
    obtain ⟨h2, h3⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx).1
    rcases Finset.mem_union.1 hx' with h | h
    · obtain ⟨j, -, h⟩ := Finset.mem_image.1 h
      exact Finset.notMem_erase i t ((Prod.mk.inj h).1 ▸ h2)
    · obtain ⟨j, -, h⟩ := Finset.mem_image.1 h
      exact Finset.notMem_erase i t ((Prod.mk.inj h).2 ▸ h3)

/-- The sign of a bijection on a set. -/
def orderSign (t : Finset (Fin n)) : ℤ := (-1) ^ (inversions e t).card

theorem orderSign_mul_self (t : Finset (Fin n)) : orderSign e t * orderSign e t = 1 := by
  rw [orderSign, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

theorem koszulSign_mul_orderSign {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) :
    koszulSign t i * orderSign e (t.erase i) =
      orderSign e t * koszulSign (t.map e.toEmbedding) (e i) := by
  have h1 : (t.filter (· < i)).card = (t.filter fun j => j < i ∧ e j < e i).card +
      (t.filter fun j => j < i ∧ e i < e j).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun j => e j < e i), Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun j _ => and_congr_right fun hj => ?_
    rw [not_lt, le_iff_lt_or_eq, or_iff_left fun h => hj.ne' (e.injective h)]
  have h2 : ((t.map e.toEmbedding).filter (· < e i)).card =
      (t.filter fun j => j < i ∧ e j < e i).card + (t.filter fun j => i < j ∧ e j < e i).card := by
    rw [Finset.filter_map, Finset.card_map,
      ← Finset.card_filter_add_card_filter_not (fun j => j < i), Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    · exact Finset.filter_congr fun j _ => and_comm
    · refine Finset.filter_congr fun j _ => ?_
      change e j < e i ∧ ¬j < i ↔ _
      rw [and_comm, not_lt]
      refine and_congr_left fun hj => ?_
      rw [le_iff_lt_or_eq, or_iff_left fun h => hj.ne' (congrArg e h)]
  have h3 : ((-1) ^ (t.filter fun j => i < j ∧ e j < e i).card : ℤ) *
      (-1) ^ (t.filter fun j => i < j ∧ e j < e i).card = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  rw [koszulSign, koszulSign, orderSign, orderSign, card_inversions e hi, h1, h2]
  simp only [pow_add]
  linear_combination -((-1) ^ (t.filter fun j => j < i ∧ e j < e i).card *
    (-1) ^ (t.filter fun j => j < i ∧ e i < e j).card *
      (-1) ^ (inversions e (t.erase i)).card : ℤ) * h3

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (f : Fin n' → Module.End R M)

/-- The cochains of a family of endomorphisms in another order. -/
def reorder : (Finset (Fin n') → M) →ₗ[R] (Finset (Fin n) → M) :=
  LinearMap.pi fun t => orderSign e t • LinearMap.proj (t.map e.toEmbedding)

theorem reorder_apply (a : Finset (Fin n') → M) (t : Finset (Fin n)) :
    reorder (R := R) e a t = orderSign e t • a (t.map e.toEmbedding) := rfl

theorem deriv_reorder (a : Finset (Fin n') → M) :
    deriv (f ∘ e) (reorder (R := R) e a) = reorder (R := R) e (deriv f a) := by
  funext t
  rw [deriv_apply, reorder_apply, deriv_apply, Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [reorder_apply, map_zsmul, smul_smul, koszulSign_mul_orderSign e hi, mul_smul,
    Finset.map_erase]
  rfl

theorem orderSign_smul_smul (t : Finset (Fin n)) (m : M) :
    orderSign e t • orderSign e t • m = m := by
  rw [smul_smul, orderSign_mul_self, one_smul]

/-- Families in any order have the same cochains. -/
def reorderEquiv : (Finset (Fin n') → M) ≃ₗ[R] (Finset (Fin n) → M) :=
  LinearEquiv.ofBijective (reorder e) <| by
    have h1 (t : Finset (Fin n')) :
        (t.map e.symm.toEmbedding).map e.toEmbedding = t := by simp [Finset.map_map]
    have h2 (t : Finset (Fin n)) :
        (t.map e.toEmbedding).map e.symm.toEmbedding = t := by simp [Finset.map_map]
    refine ⟨fun a b hab => funext fun t => ?_, fun b => ⟨fun t =>
      orderSign e (t.map e.symm.toEmbedding) • b (t.map e.symm.toEmbedding), funext fun t => ?_⟩⟩
    · have h3 := congrFun hab (t.map e.symm.toEmbedding)
      rw [reorder_apply, reorder_apply, h1] at h3
      rw [← orderSign_smul_smul e (t.map e.symm.toEmbedding) (a t), h3, orderSign_smul_smul]
    · rw [reorder_apply, h2, orderSign_smul_smul]

/-- **The cohomology does not depend on the order** of the endomorphisms. -/
def cohomologyReorder (l : ℤ) : Cohomology f l ≃ₗ[R] Cohomology (f ∘ e) l := by
  let E := reorderEquiv (R := R) (M := M) e
  have h1 (a : Finset (Fin n') → M) : deriv (f ∘ e) (E a) = E (deriv f a) := deriv_reorder e f a
  have h2 (a : Finset (Fin n') → M) : component (R := R) l (E a) = E (component (R := R) l a) := by
    funext t
    change _ = orderSign e t • component (R := R) l a (t.map e.toEmbedding)
    rw [component_apply, component_apply, Finset.card_map, smul_ite, smul_zero]
    rfl
  have h3 : (cocycles f l).map E.toLinearMap = cocycles (f ∘ e) l := by
    ext b
    obtain ⟨a, rfl⟩ := E.surjective b
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    refine and_congr ?_ ?_
    · rw [SetLike.mem_coe, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mem_ker, h1,
        LinearEquiv.map_eq_zero_iff]
    · change component (R := R) l a = a ↔ component (R := R) l (E a) = E a
      rw [h2, E.injective.eq_iff]
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules E _ _ h3) ?_
  ext b
  constructor
  · rintro ⟨a, ⟨c, hc⟩, rfl⟩
    exact ⟨E c, (h1 c).trans (congrArg E hc)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := E.surjective c
    obtain ⟨a, rfl⟩ := (LinearEquiv.ofSubmodules E _ _ h3).surjective b
    exact ⟨a, ⟨c, E.injective ((h1 c).symm.trans hc)⟩, rfl⟩

end Koszul

end
