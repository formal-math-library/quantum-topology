import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.LanglandsSatake.Graph.JetDifferentials
import Canon.Lemmas.MainEquivalence.Irregular.JetBase

/-!
# Fields on jets over a base

The coordinates generate the functions on jets over a base.  So the fields that move the universal
jet by `1 + ε v t ^ s` are unique, and for `s > 0` they are locally nilpotent.

## Main results

* `SatakeTheory.MainEquivalence.adjoin_jetCoordinate_eq_top`: generators.
* `SatakeTheory.MainEquivalence.IsJetField.exists_iterate_eq_zero`: fields of positive order.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra TensorProduct

/-- A derivation is locally nilpotent on products. -/
theorem Derivation.exists_iterate_mul_eq_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {θ : Derivation k A A} {a b : A} (ha : ∃ n, θ^[n] a = 0) (hb : ∃ n, θ^[n] b = 0) :
    ∃ n, θ^[n] (a * b) = 0 := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := hb
  let θ' : Module.End k A := θ
  have h (n : ℕ) (a : A) : θ^[n] a = (θ' ^ n) a := (Module.End.pow_apply θ' n a).symm
  refine ⟨N + M, ?_⟩
  rw [h]
  refine (Module.End.pow_bilin (LinearMap.mul k A) (DA := θ') (DV := θ') (fun a b ↦ ?_) a b _).trans
    (Finset.sum_eq_zero fun ij hij ↦ ?_)
  · exact (θ.leibniz a b).trans (by
      rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
      rfl)
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases le_or_gt N ij.1 with hi | hi
    · rw [Module.End.pow_map_zero_of_le hi ((h N a).symm.trans hN), map_zero, LinearMap.zero_apply,
        smul_zero]
    · rw [Module.End.pow_map_zero_of_le (show M ≤ ij.2 by omega) ((h M b).symm.trans hM), map_zero,
        smul_zero]

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}
  {m : ℕ} {v : PointDerivation k H} {s : ℕ}

/-- The functions on the base are coordinates. -/
theorem jetCoordinate_zero_one (hm : 0 < m) (r : R) :
    jetCoordinate (H := H) (m := m) r 0 1 = (ofBase H R m).hom r := by
  simp [jetCoordinate, JetAlgebra.coordinate_one hm]

/-- The coordinates generate the functions on jets over a base. -/
theorem adjoin_jetCoordinate_eq_top (hm : 0 < m) : Algebra.adjoin k
    {p : jetBase H R m | ∃ (r : R) (a : H), ∃ n < m, jetCoordinate r n a = p} = ⊤ := by
  set S := Algebra.adjoin k
    {p : jetBase H R m | ∃ (r : R) (a : H), ∃ n < m, jetCoordinate r n a = p}
  have h : S.comap (ofJets H R m) = ⊤ := by
    refine top_le_iff.1 (LanglandsSatake.adjoin_range_coordinate.ge.trans (Algebra.adjoin_le ?_))
    rintro _ ⟨⟨a, n⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨1, a, n, n.2, by simp [jetCoordinate]⟩
  refine top_le_iff.1 fun p _ ↦ ?_
  induction p using TensorProduct.induction_on with
  | zero => exact zero_mem S
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | tmul r x =>
    have h1 : (r ⊗ₜ[k] x : jetBase H R m) = (ofBase H R m).hom r * ofJets H R m x :=
      ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])).symm
    rw [h1, ← jetCoordinate_zero_one hm]
    exact mul_mem (Algebra.subset_adjoin ⟨r, 1, 0, hm, rfl⟩) (h.ge trivial : x ∈ S.comap _)

/-- Fields on jets restrict to open sets. -/
theorem IsJetField.apply_algebraMap {B : Type u} [CommRing B] [Algebra k B]
    [Algebra (jetBase H R m) B] [IsScalarTower k (jetBase H R m) B] (hm : 0 < m)
    {θ : Derivation k (jetBase H R m) (jetBase H R m)} (hθ : IsJetField R m v s θ)
    {δ : Derivation k B B} (hδ : IsJetField R m v s δ) (p : jetBase H R m) :
    δ (algebraMap _ B p) = algebraMap _ B (θ p) := by
  have hp : p ∈ Algebra.adjoin k
      {p : jetBase H R m | ∃ (r : R) (a : H), ∃ n < m, jetCoordinate r n a = p} :=
    (adjoin_jetCoordinate_eq_top hm).ge trivial
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨r, a, n, hn, rfl⟩ := hp
    refine (hδ r a n hn).trans (Eq.trans ?_ (congrArg (algebraMap _ B) (hθ r a n hn)).symm)
    split_ifs
    · rfl
    · exact (map_zero _).symm
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, δ.map_algebraMap, θ.map_algebraMap, map_zero]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul p q _ _ hp hq =>
    rw [map_mul, δ.leibniz, hp, hq, θ.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul]

/-- Fields of positive order on jets are locally nilpotent. -/
theorem IsJetField.exists_iterate_eq_zero {θ : Derivation k (jetBase H R m) (jetBase H R m)}
    (hθ : IsJetField R m v s θ) (hs : 0 < s) (hm : 0 < m) (p : jetBase H R m) :
    ∃ n, θ^[n] p = 0 := by
  have hp : p ∈ Algebra.adjoin k
      {p : jetBase H R m | ∃ (r : R) (a : H), ∃ n < m, jetCoordinate r n a = p} :=
    (adjoin_jetCoordinate_eq_top hm).ge trivial
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨r, a, n, hn, rfl⟩ := hp
    clear p
    induction n using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      have h1 := hθ r a n hn
      by_cases hsn : s ≤ n
      · obtain ⟨N, hN⟩ := ih (n - s) (by omega) (PointDerivation.leftInvariant v a) (by omega)
        exact ⟨N + 1, (Function.iterate_succ_apply θ N _).trans
          ((congrArg θ^[N] (h1.trans (if_pos hsn))).trans hN)⟩
      · exact ⟨1, h1.trans (if_neg hsn)⟩
  | algebraMap c => exact ⟨1, θ.map_algebraMap c⟩
  | add p q _ _ hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨M, hM⟩ := hq
    let θ' : Module.End k (jetBase H R m) := θ
    have h (n : ℕ) (p) : θ^[n] p = (θ' ^ n) p := (Module.End.pow_apply θ' n p).symm
    exact ⟨max N M, by rw [h, map_add,
      Module.End.pow_map_zero_of_le (le_max_left _ _) ((h N p).symm.trans hN),
      Module.End.pow_map_zero_of_le (le_max_right _ _) ((h M q).symm.trans hM), add_zero]⟩
  | mul p q _ _ hp hq => exact Derivation.exists_iterate_mul_eq_zero hp hq

end SatakeTheory.MainEquivalence
