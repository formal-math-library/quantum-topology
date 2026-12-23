/-
Tensor product multiplicities of the vector representation in standard coordinates.
-/
import Canon.Lemmas.Tilting.Vector.Coordinates
import Canon.Lemmas.Tilting.Vector.SmallCharacter

/-!
# Tensor products with the vector representation

Let `C` be a Cartan datum of finite type with standard coordinates in `ℤ ^ n`.  The weights of the
unit vectors are the nonzero weights of the vector representation.

* `StandardCoordinates.tensorMultiplicity_of_minuscule`: when no simple root is a unit vector, as in
  the types `C` and `D`, the tensor product of the vector representation with the simple module of
  highest weight `x` is the sum of the simple modules of the dominant weights `x + v`, `v` a unit
  vector.
* `StandardCoordinates.tensorMultiplicity_of_short`: when exactly one simple root `α_i` is a unit
  vector, as in type `B`, the simple module of highest weight `x` itself is a further summand if
  `⟨x, α_i^∨⟩` is not zero.
-/

open Matrix

namespace QuantumGroup.CartanDatum.StandardCoordinates

variable {I : Type*} [Fintype I] {C : CartanDatum I} {n : ℕ} (K : C.StandardCoordinates n)

open scoped Classical in
/-- The weights of the unit vectors. -/
def unitWeights : Finset (I → ℤ) :=
  Finset.univ.image fun p : Fin n × ℤˣ => K.weight (Pi.single p.1 (p.2 : ℤ))

theorem mem_unitWeights {ν : I → ℤ} : ν ∈ K.unitWeights ↔ ∃ v, v ⬝ᵥ v = 1 ∧ K.weight v = ν := by
  classical
  simp only [unitWeights, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
    dotProduct_self_eq_one_iff]
  exact ⟨fun ⟨l, u, h⟩ => ⟨_, ⟨l, u, rfl⟩, h⟩, fun ⟨_, ⟨l, u, hv⟩, h⟩ => ⟨l, u, hv ▸ h⟩⟩

/-- The simple reflections permute the weights of the unit vectors. -/
theorem simpleReflection_mem_unitWeights (i : I) {ν : I → ℤ} (hν : ν ∈ K.unitWeights) :
    C.simpleReflection i ν ∈ K.unitWeights := by
  obtain ⟨v, hv, rfl⟩ := K.mem_unitWeights.1 hν
  exact K.mem_unitWeights.2
    ⟨_, (K.dotProduct_sub_smul_root i v).trans hv, (K.simpleReflection_weight i v).symm⟩

variable (hC : C.IsFiniteType) (hinj : Function.Injective K.weight) {e : Fin n → ℤ}
  (he : e ⬝ᵥ e = 1) (hed : C.IsDominant (K.weight e))
  (hdom : ∀ v, v ⬝ᵥ v = 1 → C.IsDominant (K.weight v) → v = e)
include hC hinj he hed hdom

open scoped Classical in
/-- **Tensor products with a minuscule vector representation.**  If no simple root is a unit vector
and `e` is the only unit vector with a dominant weight, the simple module of a dominant weight `z`
occurs in the tensor product of those of `e` and of a dominant weight `x` once if `z` is `x` plus
the weight of a unit vector, and not otherwise. -/
theorem tensorMultiplicity_of_minuscule (hK : ∀ i, K.root i ⬝ᵥ K.root i ≠ 1) {x z : I → ℤ}
    (hx : C.IsDominant x) (hz : C.IsDominant z) :
    C.tensorMultiplicity (K.weight e) x z =
      if ∃ v, v ⬝ᵥ v = 1 ∧ z = x + K.weight v then 1 else 0 := by
  have hge : ∀ ν ∈ K.unitWeights, ∀ i, -1 ≤ ν i := by
    intro ν hν i
    obtain ⟨v, hv, rfl⟩ := K.mem_unitWeights.1 hν
    refine (K.neg_one_le_weight hv i).resolve_right fun h => hK i ?_
    rw [h, neg_dotProduct_neg] at hv
    exact hv
  have hno : ∀ ν ∈ K.unitWeights, ∀ i, ν ≠ -C.simpleRoot i := by
    rintro ν hν i rfl
    have h1 := hge _ hν i
    have h2 : (-C.simpleRoot i) i = -C.cartan i i := rfl
    rw [h2, C.cartan_diag] at h1
    omega
  have hsmall : ∀ ν ∈ K.unitWeights, ∀ i, -1 ≤ ν i ∨ ν = -C.simpleRoot i :=
    fun ν hν i => Or.inl (hge ν hν i)
  have he0 : K.weight e ≠ 0 := fun h => by
    rw [hinj (h.trans (map_zero K.weight).symm), zero_dotProduct] at he
    exact absurd he (by decide)
  have h0 : (0 : I → ℤ) ∉ K.unitWeights := fun h => by
    obtain ⟨v, hv, hv0⟩ := K.mem_unitWeights.1 h
    rw [hinj (hv0.trans (map_zero K.weight).symm), zero_dotProduct] at hv
    exact absurd hv (by decide)
  have hchar := hC.weylCharacter_eq_sum_single
    (fun i ν hν => K.simpleReflection_mem_unitWeights i hν) hsmall
    (K.mem_unitWeights.2 ⟨e, he, rfl⟩) he0 hed (fun ν hν hd => by
      obtain ⟨v, hv, rfl⟩ := K.mem_unitWeights.1 hν
      exact Or.inl (congrArg K.weight (hdom v hv hd)))
    (by
      rw [if_neg h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun ν hν ⟨i, h⟩ => hno ν hν i h)
  rw [hC.tensorMultiplicity_eq_of_small
    (fun i ν hν => K.simpleReflection_mem_unitWeights i hν) hsmall hed hchar hx hz,
    Finset.filter_false_of_mem fun ν hν ⟨i, h⟩ => hno ν hν i h.1, Finset.card_empty, Nat.cast_zero,
    ite_self, sub_zero]
  refine if_congr (K.mem_unitWeights.trans ?_) rfl rfl
  exact exists_congr fun v => and_congr_right fun _ => by rw [eq_sub_iff_add_eq', eq_comm]

open scoped Classical in
/-- **Tensor products with the vector representation of type `B`.**  If exactly one simple root
`α_i` is a unit vector and `e` is the only unit vector with a dominant weight, the simple module of
a dominant weight `z` occurs in the tensor product of those of `e` and of a dominant weight `x` once
if `z` is `x` plus the weight of a unit vector, or `z = x` and `⟨x, α_i^∨⟩` is not zero, and not
otherwise. -/
theorem tensorMultiplicity_of_short {i : I} (hi : K.root i ⬝ᵥ K.root i = 1)
    (hK : ∀ j, j ≠ i → K.root j ⬝ᵥ K.root j ≠ 1) {x z : I → ℤ}
    (hx : C.IsDominant x) (hz : C.IsDominant z) :
    C.tensorMultiplicity (K.weight e) x z =
      if (∃ v, v ⬝ᵥ v = 1 ∧ z = x + K.weight v) ∨ z = x ∧ x i ≠ 0 then 1 else 0 := by
  let S : Finset (I → ℤ) := insert 0 K.unitWeights
  have hzero : ∀ v, v ⬝ᵥ v = 1 → K.weight v ≠ 0 := fun v hv h => by
    rw [hinj (h.trans (map_zero K.weight).symm), zero_dotProduct] at hv
    exact absurd hv (by decide)
  have hS : ∀ j, ∀ ν ∈ S, C.simpleReflection j ν ∈ S := by
    intro j ν hν
    rcases Finset.mem_insert.1 hν with rfl | hν
    · rw [simpleReflection, Pi.zero_apply, zero_smul, sub_zero]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (K.simpleReflection_mem_unitWeights j hν)
  have hneg : ∀ j, -C.simpleRoot j = K.weight (-K.root j) := fun j => by
    rw [map_neg, K.weight_root]
  have hsmall : ∀ ν ∈ S, ∀ j, -1 ≤ ν j ∨ ν = -C.simpleRoot j := by
    intro ν hν j
    rcases Finset.mem_insert.1 hν with rfl | hν
    · exact Or.inl (by rw [Pi.zero_apply]; decide)
    · obtain ⟨v, hv, rfl⟩ := K.mem_unitWeights.1 hν
      rw [hneg]
      exact (K.neg_one_le_weight hv j).imp_right (congrArg _)
  -- `-α_i` is the only negative of a simple root among the weights
  have hiff : ∀ ν, (ν ∈ S ∧ ∃ j, ν = -C.simpleRoot j) ↔ ν = -C.simpleRoot i := by
    intro ν
    constructor
    · rintro ⟨hν, j, rfl⟩
      rw [hneg] at hν
      have h1 : K.root j ⬝ᵥ K.root j = 1 := by
        rcases Finset.mem_insert.1 hν with h | h
        · have h2 := K.root_dotProduct_pos j
          rw [neg_eq_zero.1 (hinj (h.trans (map_zero K.weight).symm)), zero_dotProduct] at h2
          exact absurd h2 (lt_irrefl _)
        · obtain ⟨v, hv, h⟩ := K.mem_unitWeights.1 h
          rwa [hinj h, neg_dotProduct_neg] at hv
      by_contra hne
      exact hK j (fun h => hne (by rw [h])) h1
    · rintro rfl
      refine ⟨Finset.mem_insert_of_mem (K.mem_unitWeights.2 ⟨-K.root i, ?_, (hneg i).symm⟩), i, rfl⟩
      rw [neg_dotProduct_neg, hi]
  have hchar := hC.weylCharacter_eq_sum_single hS hsmall
    (Finset.mem_insert_of_mem (K.mem_unitWeights.2 ⟨e, he, rfl⟩)) (hzero e he) hed
    (fun ν hν hd => by
      rcases Finset.mem_insert.1 hν with rfl | hν
      · exact Or.inr rfl
      · obtain ⟨v, hv, rfl⟩ := K.mem_unitWeights.1 hν
        exact Or.inl (congrArg K.weight (hdom v hv hd)))
    (by
      rw [if_pos (Finset.mem_insert_self _ _), Finset.card_eq_one]
      exact ⟨-C.simpleRoot i, Finset.ext fun ν => by
        rw [Finset.mem_filter, hiff, Finset.mem_singleton]⟩)
  rw [hC.tensorMultiplicity_eq_of_small hS hsmall hed hchar hx hz]
  by_cases hzx : z = x
  · subst hzx
    have hno : ¬ ∃ v, v ⬝ᵥ v = 1 ∧ z = z + K.weight v := fun ⟨v, hv, h⟩ =>
      hzero v hv (left_eq_add.1 h)
    rw [if_pos (by rw [sub_self]; exact Finset.mem_insert_self _ _), if_pos rfl]
    by_cases hxi : z i = 0
    · have hcard : S.filter (fun ν => ∃ j, ν = -C.simpleRoot j ∧ z j = 0) =
          {-C.simpleRoot i} := Finset.ext fun ν => by
        rw [Finset.mem_filter, Finset.mem_singleton, ← hiff]
        refine and_congr_right fun hν => ⟨fun ⟨j, hj, _⟩ => ⟨j, hj⟩, fun h => ⟨i, ?_, hxi⟩⟩
        exact (hiff ν).1 ⟨hν, h⟩
      rw [hcard, Finset.card_singleton, if_neg]
      · rfl
      · rintro (h | h)
        · exact hno h
        · exact h.2 hxi
    · rw [Finset.filter_false_of_mem, if_pos (Or.inr ⟨rfl, hxi⟩)]
      · rfl
      · rintro ν hν ⟨j, hj, hzj⟩
        have h1 := (hiff ν).1 ⟨hν, j, hj⟩
        have h2 : K.root j = K.root i := by
          rw [hj, hneg, hneg] at h1
          exact neg_injective (hinj h1)
        by_cases hji : j = i
        · exact hxi (hji ▸ hzj)
        · exact hK j hji (h2 ▸ hi)
  · rw [if_neg hzx, sub_zero]
    refine if_congr ?_ rfl rfl
    rw [Finset.mem_insert, sub_eq_zero, K.mem_unitWeights]
    refine ⟨fun h => Or.inl ?_, fun h => Or.inr ?_⟩
    · obtain ⟨v, hv, h⟩ := h.resolve_left hzx
      exact ⟨v, hv, by rw [h, add_sub_cancel]⟩
    · obtain ⟨v, hv, h⟩ := h.resolve_right fun h => hzx h.1
      exact ⟨v, hv, by rw [h, add_sub_cancel_left]⟩

end QuantumGroup.CartanDatum.StandardCoordinates
