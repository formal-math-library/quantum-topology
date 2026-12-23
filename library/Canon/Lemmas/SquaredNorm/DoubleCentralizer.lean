/-
The double centralizer theorem for a normalised frame in a braided category.
-/
import Canon.Lemmas.SphericalCover.Braided
import Canon.Lemmas.SphericalCover.Basic
import Canon.Lemmas.SquaredNorm.Main
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.DoubleCentralizer

/-!
# Centralizers in a braided normalised frame

Let `X`, `Y`, `d` be a normalised frame (`SquaredNorm.IsNormalizedFrame`) of a braided linear
monoidal category.  No pivotal structure and no trace on the category is given; the sums
`∑ d i ^ 2` are the global dimensions, by squared norms, of the subcategories.

* `SquaredNorm.IsNormalizedFrame.mul_coeff_encircle_comm`: the number `d i * λ(i, j)`, with
  `λ(i, j)` the scalar of a loop coloured `X j` around `X i`, is symmetric in `i` and `j`.
* `SquaredNorm.IsNormalizedFrame.sum_mul_coeff_encircle`: the sum of `d i * λ(w, i)` over a
  closed set `K` is `∑ d i ^ 2` or `0`, as `X w` centralizes `K` or not.
* `SquaredNorm.IsNormalizedFrame.dimSq_mul_dimSq_centralizer`: for closed sets `K` and `L`,
  `dim K * dim (L ∩ K') = dim L * dim (K ∩ L')` (Drinfeld, Gelaki, Nikshych and Ostrik, *On
  braided fusion categories I*, Theorem 3.10 (i)).
* `SquaredNorm.IsNormalizedFrame.mem_of_centralizes_centralizer`: when only the unit
  centralizes the whole family and the characteristic is zero, `K'' = K` (part (ii) of the same
  theorem).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace SquaredNorm.IsNormalizedFrame

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable {I : Type*} {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)]
  [∀ i, ExactPairing (Y i) (X i)] {d : I → k} (h : IsNormalizedFrame X Y d)

include h

/-- The trace of the double braiding of two members of a normalised frame is symmetric. -/
theorem mul_coeff_encircle_comm (i j : I) :
    d i * coeff k (Pivotal.encircle (X j) (Y j) (X i)) =
      d j * coeff k (Pivotal.encircle (X i) (Y i) (X j)) := by
  have htr : ∀ a b : I,
      Pivotal.rightTrace (X a ⊗ X b) (Y b ⊗ Y a) (Pivotal.monodromy (X a) (X b)) =
        (d a * coeff k (Pivotal.encircle (X b) (Y b) (X a))) • 𝟙 (𝟙_ C) := by
    intro a b
    rw [Pivotal.rightTrace_monodromy]
    conv_lhs => rw [(h.frame.split a).eq_smul (Pivotal.encircle (X b) (Y b) (X a))]
    rw [Pivotal.rightTrace_smul, h.rightTrace_id, smul_smul, mul_comm]
  apply h.splitUnit.smul_id_injective
  rw [← htr i j, ← htr j i]
  have hcyc := rightTrace_comp (X j ⊗ X i) (Y i ⊗ Y j) (X i ⊗ X j) (Y j ⊗ Y i)
    (β_ (X j) (X i)).hom (β_ (X i) (X j)).hom
  rw [(TensorCat.matesAgree_iff_twist _).mp
    (Pivotal.matesAgree_braiding (X i) (Y i) (X j) (Y j))] at hcyc
  exact hcyc

variable (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
  (hdual : ∀ i, Nonempty (Y i ≅ X (dual i)))

include e1 hdual in
open Classical in
/-- The sum of the scalars of the loops coloured by a closed set of members around a member
`X w`, weighted by the dimensions, is the sum of the squares of the dimensions if `X w`
centralizes the set, and zero otherwise. -/
theorem sum_mul_coeff_encircle (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) (w : I) :
    ∑ i ∈ K, d i * coeff k (Pivotal.encircle (X i) (Y i) (X w)) =
      if ∀ i ∈ K, TensorCat.Centralize (X w) (X i) then ∑ i ∈ K, d i ^ 2 else 0 := by
  split_ifs with hw
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hl : Pivotal.encircle (X i) (Y i) (X w) = d i • 𝟙 (X w) := by
      rw [Pivotal.encircle_of_monodromy_eq_id (X i) (Y i) (hw i hi), h.rightTrace_id]
      simp
    rw [hl, (h.frame.split w).coeff_smul_id, sq]
  · obtain ⟨u, hu⟩ := not_forall.mp hw
    obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
    have hkill := Pivotal.sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X Y d
      h.leftTrace_id (fun i j hij => ⟨fun f g => by
        rw [h.frame.disjoint i j hij f, h.frame.disjoint i j hij g]⟩)
      (fun i => (h.frame.split i).exists_smul) (fun i => (h.frame.split i).id_ne_zero)
      one e1 dual hdual K hone hKdual hKdec (X w) u huK
    have hsum : ∑ i ∈ K, d i • Pivotal.encircle (X i) (Y i) (X w) =
        (∑ i ∈ K, d i * coeff k (Pivotal.encircle (X i) (Y i) (X w))) • 𝟙 (X w) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, ← (h.frame.split w).eq_smul]
    rw [hsum] at hkill
    by_contra hne
    refine hu (smul_right_injective _ hne ?_)
    simpa [TensorCat.Centralize, Pivotal.monodromy] using hkill

include e1 hdual in
/-- For closed sets `K` and `L` of members of a braided normalised frame, with `M = L ∩ K'` and
`N = K ∩ L'`, `dim K * dim M = dim L * dim N`. -/
theorem dimSq_mul_dimSq_centralizer (K L : Finset I)
    (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hone' : one ∈ L) (hLdual : ∀ i ∈ L, dual i ∈ L)
    (hLdec : ∀ y ∈ L, ∀ z ∈ L, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ L)
    (M N : Finset I)
    (hM : ∀ w, w ∈ M ↔ w ∈ L ∧ ∀ i ∈ K, TensorCat.Centralize (X w) (X i))
    (hN : ∀ w, w ∈ N ↔ w ∈ K ∧ ∀ i ∈ L, TensorCat.Centralize (X w) (X i)) :
    (∑ i ∈ K, d i ^ 2) * ∑ w ∈ M, d w ^ 2 = (∑ i ∈ L, d i ^ 2) * ∑ w ∈ N, d w ^ 2 := by
  classical
  obtain rfl : M = L.filter fun w => ∀ i ∈ K, TensorCat.Centralize (X w) (X i) :=
    Finset.ext fun w => by simp [hM]
  obtain rfl : N = K.filter fun w => ∀ i ∈ L, TensorCat.Centralize (X w) (X i) :=
    Finset.ext fun w => by simp [hN]
  have aux : ∀ (A B : Finset I), one ∈ A → (∀ i ∈ A, dual i ∈ A) →
      (∀ y ∈ A, ∀ z ∈ A, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ A) →
      (∑ i ∈ A, d i ^ 2) *
          ∑ w ∈ B.filter (fun w => ∀ i ∈ A, TensorCat.Centralize (X w) (X i)), d w ^ 2 =
        ∑ w ∈ B, ∑ i ∈ A, d i * d w * (d w * coeff k (Pivotal.encircle (X i) (Y i) (X w))) := by
    intro A B hA hAdual hAdec
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hr : ∑ i ∈ A, d i * d w * (d w * coeff k (Pivotal.encircle (X i) (Y i) (X w))) =
        d w ^ 2 * ∑ i ∈ A, d i * coeff k (Pivotal.encircle (X i) (Y i) (X w)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hr, h.sum_mul_coeff_encircle one e1 dual hdual A hA hAdual hAdec w]
    split_ifs <;> ring
  rw [aux K L hone hKdual hKdec, aux L K hone' hLdual hLdec, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [h.mul_coeff_encircle_comm w i]
  ring

omit [BraidedCategory C] in
/-- In characteristic zero the sum of the squares of the dimensions over a nonempty set of
members of a normalised frame is not zero. -/
theorem sum_sq_ne_zero [CharZero k] [Fintype I] (hD : ∀ V : C, Nonempty (Decomp X V))
    (K : Finset I) (hK : K.Nonempty) : ∑ i ∈ K, d i ^ 2 ≠ 0 := by
  have : Nonempty K := hK.to_subtype
  rw [← Finset.sum_coe_sort K fun i => d i ^ 2]
  classical
  exact sum_ne_zero_of_nonneg_roots _ (fun i => pow_ne_zero 2 (h.ne_zero i))
    fun i => h.exists_monic_aeval_sq hD i

include e1 hdual in
/-- **Double centralizer theorem for a braided normalised frame.**  In characteristic zero, if
the unit is the only member that centralizes every member, a member that centralizes the
centralizer of a closed set lies in the set. -/
theorem mem_of_centralizes_centralizer [CharZero k] [Fintype I]
    (hD : ∀ V : C, Nonempty (Decomp X V))
    (hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)))
    (hC : ∀ w, (∀ i, TensorCat.Centralize (X w) (X i)) → w = one)
    (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) {w : I}
    (hw : ∀ z, (∀ i ∈ K, TensorCat.Centralize (X z) (X i)) → TensorCat.Centralize (X w) (X z)) :
    w ∈ K := by
  classical
  have hcent1 : ∀ i, TensorCat.Centralize (X one) (X i) := fun i =>
    (TensorCat.centralize_unit_left (X i)).of_iso_left e1.symm
  have htop : ∀ A : Finset I, one ∈ A → (∀ i ∈ A, dual i ∈ A) →
      (∀ y ∈ A, ∀ z ∈ A, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ A) →
      (∑ i ∈ A, d i ^ 2) *
          ∑ z ∈ Finset.univ.filter (fun z => ∀ i ∈ A, TensorCat.Centralize (X z) (X i)), d z ^ 2 =
        (∑ i, d i ^ 2) * d one ^ 2 := by
    intro A hA hAdual hAdec
    rw [h.dimSq_mul_dimSq_centralizer one e1 dual hdual A Finset.univ hA hAdual hAdec
      (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
      (fun y _ z _ => ⟨(hdec y z).some, fun j => Finset.mem_univ _⟩) _ {one}
      (fun z => Finset.mem_filter) fun z => ?_, Finset.sum_singleton]
    rw [Finset.mem_singleton]
    exact ⟨fun hz => hz ▸ ⟨hA, fun i _ => hcent1 i⟩, fun hz => hC z fun i =>
      hz.2 i (Finset.mem_univ i)⟩
  let K' : Finset I := Finset.univ.filter fun z => ∀ i ∈ K, TensorCat.Centralize (X z) (X i)
  let K'' : Finset I := Finset.univ.filter fun z => ∀ i ∈ K', TensorCat.Centralize (X z) (X i)
  have hK' : ∀ z, z ∈ K' ↔ ∀ i ∈ K, TensorCat.Centralize (X z) (X i) := fun z => by simp [K']
  have hone' : one ∈ K' := (hK' one).mpr fun i _ => hcent1 i
  have h1 := htop K hone hKdual hKdec
  have h2 := htop K' hone'
    (fun z hz => (hK' (dual z)).mpr
      (Pivotal.dual_mem_of_forall_monodromy_eq_id X Y dual hdual K z ((hK' z).mp hz)))
    (fun y hy z hz => ⟨(hdec y z).some, fun j => (hK' _).mpr
      (Pivotal.idx_mem_of_forall_monodromy_eq_id X K y z ((hK' y).mp hy) ((hK' z).mp hz) _ j)⟩)
  have hne := h.sum_sq_ne_zero hD K' ⟨one, hone'⟩
  have hle : K ⊆ K'' := fun i hi => by
    simp only [K'', Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun z hz => ((hK' z).mp hz i hi).symm
  have heq : ∑ i ∈ K, d i ^ 2 = ∑ i ∈ K'', d i ^ 2 := by
    refine mul_left_cancel₀ hne ?_
    exact ((mul_comm _ _).trans h1).trans h2.symm
  have hdiff : ∑ i ∈ K'' \ K, d i ^ 2 = 0 := by
    have hs := Finset.sum_sdiff hle (f := fun i => d i ^ 2)
    rw [← heq] at hs
    exact left_eq_add.mp ((add_comm _ _).trans hs).symm
  by_contra hwK
  refine h.sum_sq_ne_zero hD (K'' \ K) ⟨w, Finset.mem_sdiff.mpr ⟨?_, hwK⟩⟩ hdiff
  simp only [K'', Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun z hz => hw z ((hK' z).mp hz)

end SquaredNorm.IsNormalizedFrame
