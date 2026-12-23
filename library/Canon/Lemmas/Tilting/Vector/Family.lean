/-
The simple objects of a quantum group at a root of unity whose highest weights are vectors of the
standard lattice, and their products with the vector representation.
-/
import Canon.Lemmas.Tilting.Vector.Alcove
import Canon.Lemmas.Tilting.Vector.FusionRule
import Canon.Lemmas.Tilting.Vector.Simples
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# Products with the vector representation

The weights of the vectors of a standard lattice `ℤ ^ n` label some of the simple objects of the
category of the quantum group at a root of unity: all of them in type `C`, and those that are not
spinors in the types `B` and `D`.  The vector representation is the one of the first basis vector,
and the product with it adds a unit vector or, in type `B`, keeps the weight.

* `Tilting.IsVectorFamily`: a family of simple objects with these labels.
* `Tilting.exists_isVectorFamily_of_ne_B`, `Tilting.exists_isVectorFamily_typeB`: the families in
  the types `C` and `D` and in type `B`, of rank at least two.
-/

universe v

open Matrix

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory CartanDatum

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} (ζ : ℂˣ) {n : ℕ}

open scoped Classical in
/-- The members `L x` of the family `L`, for the vectors `x` of the lattice `ℤ ^ n` whose weights
lie in the Weyl alcove, are pairwise non-isomorphic simple objects with these highest weights, `L 0`
is the unit object, and `L x ⊗ L e` is the direct sum of the members of the weights `x + v`, `v` a
unit vector, and of `L x` itself if `x` belongs to the set `loop`.  This is for coordinates in which
a weight of the alcove determines its vector, as in the types `B`, `C` and `D`
(`IsVectorFamily.eq_of_weight_eq`).  In type `A`, where `(1, …, 1)` has weight `0`, there is no such
family unless the alcove is empty. -/
structure IsVectorFamily (K : C.StandardCoordinates n) (e : Fin n → ℤ) (loop : Set (Fin n → ℤ))
    (L : (Fin n → ℤ) → quantumGroupCategory C ζ) : Prop where
  /-- The unit object is the member of the zero vector. -/
  unit : Nonempty (𝟙_ (quantumGroupCategory C ζ) ≅ L 0)
  /-- The members are simple. -/
  simple : ∀ x, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) → Simple (L x)
  /-- The member of a vector has its weight as highest weight. -/
  hasHighestWeight : ∀ x, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) →
    quantumGroupCategory.HasHighestWeight C ζ (K.weight x) (L x)
  /-- Different members are not isomorphic. -/
  eq_of_iso : ∀ x y, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) →
    K.weight y ∈ C.alcove (orderOf (ζ ^ 2)) → Nonempty (L x ≅ L y) → x = y
  /-- The summands of a product with `L e` are members. -/
  exists_iso : ∀ x, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) → ∀ Z : quantumGroupCategory C ζ,
    Simple Z → Nontrivial (Z ⟶ L x ⊗ L e) →
      ∃ y, K.weight y ∈ C.alcove (orderOf (ζ ^ 2)) ∧ Nonempty (Z ≅ L y)
  /-- The multiplicities in a product with `L e`. -/
  finrank_hom : ∀ x y, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) →
    K.weight y ∈ C.alcove (orderOf (ζ ^ 2)) → Module.finrank ℂ (L y ⟶ L x ⊗ L e) =
      if (∃ v, v ⬝ᵥ v = 1 ∧ y = x + v) ∨ y = x ∧ x ∈ loop then 1 else 0

variable {ζ}

omit [DecidableEq I] in
/-- If there is a family, different vectors have different weights in the alcove. -/
theorem IsVectorFamily.eq_of_weight_eq (hC : C.IsSimple) {K : C.StandardCoordinates n}
    {e : Fin n → ℤ} {loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → quantumGroupCategory C ζ}
    (h : IsVectorFamily ζ K e loop L) {x y : Fin n → ℤ}
    (hx : K.weight x ∈ C.alcove (orderOf (ζ ^ 2))) (hxy : K.weight x = K.weight y) : x = y :=
  h.eq_of_iso x y hx (hxy ▸ hx) ((h.hasHighestWeight x hx).nonempty_iso hC ζ
    (hxy ▸ h.hasHighestWeight y (hxy ▸ hx)))

open scoped Classical in
/-- A family of simple objects from the fusion coefficients of the vector representation. -/
theorem exists_isVectorFamily (K : C.StandardCoordinates n) (hC : C.IsSimple)
    (hinj : Function.Injective K.weight) {e : Fin n → ℤ}
    (hea : K.weight e ∈ C.alcove (orderOf (ζ ^ 2))) {loop : Set (Fin n → ℤ)}
    (hrule : ∀ x, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) → ∀ z ∈ C.alcove (orderOf (ζ ^ 2)),
      ∀ Tx Te Tz : (quantumGroupCategory.tilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ (K.weight x) Tx.obj →
      IsIndecomposableTilting C ζ (K.weight e) Te.obj → IsIndecomposableTilting C ζ z Tz.obj →
      TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj Tx)
        ((quantumGroupCategory.functor C ζ).obj Te) ((quantumGroupCategory.functor C ζ).obj Tz) =
        if (∃ v, v ⬝ᵥ v = 1 ∧ z = K.weight x + K.weight v) ∨ z = K.weight x ∧ x ∈ loop
        then 1 else 0) :
    ∃ L, IsVectorFamily ζ K e loop L := by
  obtain ⟨hF, T, hT, hTinj, hsurj, hunit⟩ := quantumGroupCategory.exists_simple_family hC ζ hea
  refine ⟨fun x => (quantumGroupCategory.functor C ζ).obj (T (K.weight x)), ?_⟩
  constructor
  · rw [map_zero]
    exact hunit
  · exact fun x hx => (hT _ hx).2
  · exact fun x hx => ⟨_, (hT _ hx).1, ⟨Iso.refl _⟩⟩
  · exact fun x y hx hy h => hinj (hTinj _ hx _ hy h)
  · intro x hx Z hZ hnt
    obtain ⟨z, hz, ⟨i⟩⟩ := hsurj Z hZ
    have h := hrule x hx z hz _ _ _ (hT _ hx).1 (hT _ hea).1 (hT _ hz).1
    have hpos : TensorCat.fusionCoeff ℂ ((quantumGroupCategory.functor C ζ).obj (T (K.weight x)))
        ((quantumGroupCategory.functor C ζ).obj (T (K.weight e)))
        ((quantumGroupCategory.functor C ζ).obj (T z)) ≠ 0 := by
      have hfin := TensorCat.IsLocallyFinite.finite_hom (k := ℂ) Z
        ((quantumGroupCategory.functor C ζ).obj (T (K.weight x)) ⊗
          (quantumGroupCategory.functor C ζ).obj (T (K.weight e)))
      refine ((Linear.homCongr ℂ i (Iso.refl _)).finrank_eq.symm.trans_ne ?_)
      exact (Module.finrank_pos (R := ℂ)).ne'
    rw [h] at hpos
    rcases not_not.1 fun h => hpos (if_neg h) with ⟨v, hv, rfl⟩ | ⟨rfl, -⟩
    · refine ⟨x + v, ?_⟩
      rw [map_add]
      exact ⟨hz, ⟨i⟩⟩
    · exact ⟨x, hx, ⟨i⟩⟩
  · intro x y hx hy
    refine (hrule x hx _ hy _ _ _ (hT _ hx).1 (hT _ hea).1 (hT _ hy).1).trans ?_
    refine if_congr (or_congr ?_ (and_congr_left fun _ => hinj.eq_iff)) rfl rfl
    exact exists_congr fun v => and_congr_right fun _ => by rw [← map_add, hinj.eq_iff]

section Series

open ClassicalSeries (B D)
open StandardCoordinates

variable {S : ClassicalSeries} {C : CartanDatum (Fin (S.rank n))} {ζ : ℂˣ}

/-- **Products with the vector representation in the types `C` and `D`**: the weights of the
summands of `L x ⊗ V` are the `x + v`, `v` a unit vector. -/
theorem exists_isVectorFamily_of_ne_B (hS : S ≠ .A) (hB : S ≠ B) (hn : S.minParam ≤ n)
    (hcartan : C.cartan = S.cartanMatrix n) (hC : C.IsSimple) (h0 : 0 < n)
    (hω : (ofSeries hS hn hcartan).weight (Pi.single ⟨0, h0⟩ 1) ∈ C.alcove (orderOf (ζ ^ 2))) :
    ∃ L, IsVectorFamily ζ (ofSeries hS hn hcartan) (Pi.single ⟨0, h0⟩ 1) ∅ L := by
  classical
  refine exists_isVectorFamily _ hC (ofSeries_weight_injective hS hn hcartan) hω
    fun x hx z hz Tx Te Tz hTx hTe hTz => ?_
  rw [quantumGroupCategory.fusionCoeff_vector_of_minuscule ζ (ofSeries hS hn hcartan) hC
    (hC.zero_mem_alcove_of_mem hω) (ofSeries_weight_injective hS hn hcartan)
    (dotProduct_self_eq_one_iff.2 ⟨_, 1, rfl⟩)
    (fun v hv hd => eq_single_of_isDominant hS hn hcartan hv hd h0) hω hx hz hTx hTe hTz
    fun i => (ClassicalSeries.simpleRoot_dotProduct_self hS hn i).trans_ne
      (by rw [if_neg hB]; split_ifs <;> decide)]
  simp only [Set.mem_empty_iff_false, and_false, or_false]

/-- **Products with the vector representation in type `B`, of rank at least two**: the weights of
the summands of `L x ⊗ V` are the `x + v`, `v` a unit vector, and `x` itself if the last coordinate
of `x` is not zero. -/
theorem exists_isVectorFamily_typeB (hn : 1 < n) {C : CartanDatum (Fin (B.rank n))}
    (hcartan : C.cartan = B.cartanMatrix n) (hC : C.IsSimple)
    (hω : (ofSeries (S := B) (by decide) hn.le hcartan).weight (Pi.single ⟨0, hn.le⟩ 1) ∈
      C.alcove (orderOf (ζ ^ 2))) :
    ∃ L, IsVectorFamily ζ (ofSeries (S := B) (by decide) hn.le hcartan) (Pi.single ⟨0, hn.le⟩ 1)
      {x | x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0} L := by
  classical
  have hS : B ≠ .A := by decide
  set K := ofSeries hS hn.le hcartan
  have hroot : ∀ i, K.root i ⬝ᵥ K.root i = if (i : ℕ) + 1 = n then 1 else 2 := fun i =>
    ClassicalSeries.simpleRoot_dotProduct_self hS hn.le i
  have hlast : n - 1 + 1 = n := by omega
  refine exists_isVectorFamily K hC (ofSeries_weight_injective hS hn.le hcartan) hω
    fun x hx z hz Tx Te Tz hTx hTe hTz => ?_
  have h := quantumGroupCategory.fusionCoeff_vector_of_short ζ K hC
    (hC.zero_mem_alcove_of_mem hω) (ofSeries_weight_injective hS hn.le hcartan)
    (dotProduct_self_eq_one_iff.2 ⟨_, 1, rfl⟩)
    (fun v hv hd => eq_single_of_isDominant hS hn.le hcartan hv hd hn.le) hω hx hz hTx hTe hTz
    (i := ⟨n - 1, Nat.sub_lt hn.le one_pos⟩) ((hroot _).trans (if_pos hlast))
    (fun j hj => (hroot j).trans_ne (by
      rw [if_neg fun h => hj (Fin.ext (by simp only; omega))]
      decide)) ?_
  · have h1 := K.weight_apply_mul x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩
    have h2 : K.root ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ⬝ᵥ x = _ :=
      ClassicalSeries.simpleRoot_dotProduct_last (S := B) (Or.inl rfl) hlast x
    rw [(hroot _).trans (if_pos hlast), mul_one, h2, if_pos rfl, one_mul] at h1
    have h3 : K.weight x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0 ↔
        x ∈ {x : Fin n → ℤ | x ⟨n - 1, Nat.sub_lt hn.le one_pos⟩ ≠ 0} := by
      rw [h1, mul_ne_zero_iff_left two_ne_zero]
      rfl
    rw [h]
    simp only [h3]
    congr
  · obtain ⟨hl2, hθ, hφ⟩ := vector_highestRoot_typeB hn hcartan hC
    have hx' := (weight_mem_alcove_iff_typeB hn hcartan hC _ x).1 hx
    have h2 := corootPairing_of_dotProduct_eq_one hS hn.le hcartan
      hC.2.1 (hC.1.isGreatest_highestShortRoot hC.2.1).1.1 hφ.1 hφ.2 hn.le x
    rw [CartanDatum.alcoveRoot, CartanDatum.alcoveLevel, hl2]
    split_ifs with hd
    · intro h1
      exact absurd (hθ.1.symm.trans h1) (by decide)
    · intro _
      rw [if_neg hd] at hx'
      rw [h2, if_pos rfl]
      omega

end Series

end Tilting
