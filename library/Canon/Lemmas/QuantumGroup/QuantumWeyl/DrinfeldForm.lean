/-
The multiplicative R-matrix of the h-adic quantum group has Drinfeld's form.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.Data.List.Perm.Basic

/-!
# Drinfeld's form of the multiplicative R-matrix

The closure of a submodule of an algebra over `k⟦X⟧` that is closed under products is closed
under products, and the closure of any submodule contains the sums of its families.  The root
vectors of a reduced word are polynomials in the `E_i`, respectively in the `F_i`, and have the
weights `γ` and `-γ` for the `H_i`; as the Cartan matrix of finite type is invertible, the weight
determines the letters of a monomial, so the product of the `q`-exponentials of the
multiplicative formula is `1 ⊗̂ 1` plus a series in products of the `E_i` tensor products of the
`F_i` with the same letters.

## Main results

* `Hadic.mul_mem_closure`, `Hadic.mem_closure_of_hasSum`: closures under products and sums.
* `QuantumGroup.UhB.mem_span_prod_of_weight`: a polynomial in the `E_i`, or in the `F_i`, of a
  weight is a combination of the monomials of that weight.
* `QuantumGroup.UhB.hasDrinfeldForm_multiplicativeRMatrix`: Drinfeld's form along a reduced word.
* `QuantumGroup.UhB.mem_closure_span_tmul_prod_of_sub_one`: the series of Drinfeld's form lie in
  the closed span of all tensors of monomials.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k]

/-- The closure of a submodule closed under products is closed under products. -/
theorem mul_mem_closure {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {W : Submodule k⟦X⟧ A}
    (hW : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W) {a b : A} (ha : a ∈ closure k W) (hb : b ∈ closure k W) :
    a * b ∈ closure k W := by
  intro n
  obtain ⟨u, hu, y, hy⟩ := ha n
  obtain ⟨v, hv, z, hz⟩ := hb n
  refine ⟨u * v, hW u hu v hv, y * b + u * z, ?_⟩
  rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← hy, ← hz, sub_mul, mul_sub]
  abel

/-- A submodule lies in its closure. -/
theorem mem_closure_of_mem {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {W : Submodule k⟦X⟧ V}
    {x : V} (hx : x ∈ W) : x ∈ closure k W :=
  fun _ => ⟨x, hx, 0, by rw [sub_self, smul_zero]⟩

/-- The closure of a submodule contains the sums of its families. -/
theorem mem_closure_of_hasSum {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {W : Submodule k⟦X⟧ V} {ι : Type*} {x : ι → V} {s : V} (hs : HasSum k x s)
    (hx : ∀ i, x i ∈ W) : s ∈ closure k W := fun n => by
  obtain ⟨F, hF⟩ := hs n
  obtain ⟨y, hy⟩ := hF F subset_rfl
  exact ⟨∑ i ∈ F, x i, sum_mem fun i _ => hx i, y, hy⟩

end Hadic

namespace QuantumGroup

namespace UhB

section Words

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The span of the tensors of a non-empty word in the `E i` and a rearrangement of it in the
`F i` is closed under products. -/
theorem mul_mem_span_tmul_prod_perm {x y : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hx : x ∈ Submodule.span k⟦X⟧ {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod})
    (hy : y ∈ Submodule.span k⟦X⟧ {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod}) :
    x * y ∈ Submodule.span k⟦X⟧ {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod} := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨v, w, hv, hvw, rfl⟩ := hx
    obtain ⟨v', w', -, hvw', rfl⟩ := hy
    refine Submodule.subset_span ⟨v ++ v', w ++ w', by simp [hv], hvw.append hvw', ?_⟩
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
      Hadic.tmul_mul_tmul]
  | zero_left y _ => rw [zero_mul]; exact zero_mem _
  | zero_right x _ => rw [mul_zero]; exact zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | add_right x y z _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

/-- The series of Drinfeld's form lie in the closed span of all the tensors of a word in the
`E i` and a word in the `F i`. -/
theorem mem_closure_span_tmul_prod_of_sub_one
    {Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (h : Θ - 1 ∈ Hadic.closure k (Submodule.span k⟦X⟧ {x | ∃ v w : List I, v ≠ [] ∧ v.Perm w ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod})) :
    Θ ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {x | ∃ v w : List I, x = Hadic.tmul k (v.map (E k C t)).prod (w.map (F k C t)).prod}) := by
  intro n
  obtain ⟨u, hu, y, hy⟩ := h n
  refine ⟨u + 1, add_mem (Submodule.span_mono ?_ hu) (Submodule.subset_span ⟨[], [], ?_⟩), y, ?_⟩
  · rintro _ ⟨v, w, -, -, rfl⟩
    exact ⟨v, w, rfl⟩
  · rw [List.map_nil, List.map_nil, List.prod_nil, Hadic.tmul_one_one]
  · rw [← hy]; abel

end Words

section Weight

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The number of occurrences of each letter of a word, as an element of the root lattice,
determines the word up to order. -/
theorem perm_of_sum_single_eq {v w : List I}
    (h : (v.map fun j => Finsupp.single j (1 : ℤ)).sum =
      (w.map fun j => Finsupp.single j (1 : ℤ)).sum) : v.Perm w := by
  have hc : ∀ (u : List I) (a : I),
      ((u.map fun j => Finsupp.single j (1 : ℤ)).sum) a = (u.count a : ℤ) := by
    intro u a
    induction u with
    | nil => simp
    | cons j u ih =>
      rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
        Finsupp.single_apply]
      by_cases hja : j = a <;> simp [hja, add_comm]
  exact List.perm_iff_count.mpr fun a => Int.ofNat_inj.mp (by rw [← hc v a, ← hc w a, h])

omit [DecidableEq I] in
/-- In finite type, an element of the root lattice is determined by its weights under the
`H_i`. -/
theorem cartanWeight_ext [Fintype I] (hC : C.IsFiniteType) {μ ν : I →₀ ℤ}
    (h : ∀ i, cartanWeight C i μ = cartanWeight C i ν) : μ = ν := by
  classical
  have hi : ∀ (i : I) (ρ : I →₀ ℤ), cartanWeight C i ρ = ∑ j, C.cartan i j * ρ j := by
    intro i ρ
    rw [cartanWeight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine sub_eq_zero.mp (DFunLike.coe_injective (F := I →₀ ℤ)
    (Matrix.eq_zero_of_mulVec_eq_zero hC.det_cartan_pos.ne' (funext fun i => ?_)))
  show ∑ j, C.cartan i j * (μ - ν) j = 0
  rw [← hi, map_sub, h, sub_self]

variable {k C t}

/-- For generators `x j` of weights `d α_j` under the `H_i`, a polynomial in the `x j` of weight
`d μ` is a combination of the monomials with the letters of `μ`. -/
theorem mem_span_prod_of_weight [Fintype I] (hC : C.IsFiniteType) (x : I → UhB k C t) {d : ℤ}
    (hd : d ≠ 0) (hx : ∀ i j, x j ∈ adWeight k⟦X⟧ (H k C t i) (d • cartanWeight C i)
      (Finsupp.single j 1)) {μ : I →₀ ℤ} {a : UhB k C t}
    (ha : a ∈ Algebra.adjoin k⟦X⟧ (Set.range x))
    (hμ : ∀ i, a ∈ adWeight k⟦X⟧ (H k C t i) (d • cartanWeight C i) μ) :
    a ∈ Submodule.span k⟦X⟧ {y | ∃ v : List I,
      (v.map fun j => Finsupp.single j (1 : ℤ)).sum = μ ∧ y = (v.map x).prod} := by
  let W : (I →₀ ℤ) → Submodule k⟦X⟧ (UhB k C t) := fun c => Submodule.span k⟦X⟧
    {y | ∃ v : List I, (v.map fun j => Finsupp.single j (1 : ℤ)).sum = c ∧ y = (v.map x).prod}
  have hW : ∀ (i : I) (c : I →₀ ℤ),
      W c ≤ adWeight k⟦X⟧ (H k C t i) (d • cartanWeight C i) c := by
    refine fun i c => Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl, rfl⟩
    induction v with
    | nil => exact SetLike.GradedOne.one_mem
    | cons j v ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
      exact SetLike.GradedMul.mul_mem (hx i j) ih
  -- a sum of monomials of finitely many degrees that has weight `d μ` is one of degree `μ`
  have key : ∀ (S : Finset (I →₀ ℤ)) (b : UhB k C t), b ∈ S.sup W →
      (∀ i, b ∈ adWeight k⟦X⟧ (H k C t i) (d • cartanWeight C i) μ) → b ∈ W μ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro b hb _
      rw [Finset.sup_empty, Submodule.mem_bot] at hb
      rw [hb]
      exact zero_mem _
    | insert c S _ ih =>
      intro b hb hbμ
      rw [Finset.sup_insert, Submodule.mem_sup] at hb
      obtain ⟨y, hy, z, hz, rfl⟩ := hb
      by_cases hc : c = μ
      · subst hc
        refine add_mem hy (ih z hz fun i => ?_)
        have h := sub_mem (hbμ i) (hW i c hy)
        rwa [add_sub_cancel_left] at h
      obtain ⟨i, hi⟩ : ∃ i, cartanWeight C i μ ≠ cartanWeight C i c := by
        by_contra! h
        exact hc (cartanWeight_ext C hC h).symm
      have hstep : ∀ u ∈ S.sup W, H k C t i * u - u * H k C t i ∈ S.sup W := by
        intro u hu
        rw [Finset.sup_eq_iSup, iSup_subtype'] at hu
        induction hu using Submodule.iSup_induction' with
        | mem c' u hu =>
          rw [mem_adWeight.mp (hW i _ hu)]
          exact zsmul_mem (Finset.le_sup (f := W) c'.2 hu) _
        | zero => rw [mul_zero, zero_mul, sub_zero]; exact zero_mem _
        | add u v _ _ hu hv =>
          rw [mul_add, add_mul, add_sub_add_comm]
          exact add_mem hu hv
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (d • cartanWeight C i) μ - (d • cartanWeight C i) c := ⟨_, rfl⟩
      have hn0 : n ≠ 0 := by
        rw [hn, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_sub]
        exact mul_ne_zero hd (sub_ne_zero.mpr hi)
      have hsum : n • (y + z) ∈ S.sup W := by
        have h := sub_mem (hstep z hz) (zsmul_mem hz ((d • cartanWeight C i) c))
        have e : n • (y + z) =
            H k C t i * z - z * H k C t i - (d • cartanWeight C i) c • z := by
          rw [hn, sub_smul, ← mem_adWeight.mp (hbμ i), smul_add, ← mem_adWeight.mp (hW i c hy),
            mul_add, add_mul]
          abel
        rwa [e]
      have hu : IsUnit ((n : k⟦X⟧)) := by
        have hq : IsUnit (algebraMap ℚ k⟦X⟧ (n : ℚ)) :=
          (IsUnit.mk0 _ (Int.cast_ne_zero.mpr hn0)).map _
        rwa [map_intCast] at hq
      obtain ⟨u, hu⟩ := hu
      refine ih _ ?_ hbμ
      have h := Submodule.smul_mem (S.sup W) ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) hsum
      rwa [← Int.cast_smul_eq_zsmul k⟦X⟧ n, ← hu, smul_smul, Units.inv_mul, one_smul] at h
  classical
  have hsup : ∃ S : Finset (I →₀ ℤ), a ∈ S.sup W := by
    clear hμ key
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv⟩ : ∃ v : List I, y = (v.map x).prod := by
        induction hy using Submonoid.closure_induction with
        | mem z hz => obtain ⟨j, rfl⟩ := hz; exact ⟨[j], by simp⟩
        | one => exact ⟨[], rfl⟩
        | mul z z' _ _ hz hz' =>
          obtain ⟨v, rfl⟩ := hz
          obtain ⟨v', rfl⟩ := hz'
          exact ⟨v ++ v', by rw [List.map_append, List.prod_append]⟩
      exact ⟨{(v.map fun j => Finsupp.single j (1 : ℤ)).sum},
        by rw [Finset.sup_singleton]; exact Submodule.subset_span ⟨v, rfl, hv⟩⟩
    | zero => exact ⟨∅, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨S, hS⟩ := hy
      obtain ⟨T, hT⟩ := hz
      exact ⟨S ∪ T, by rw [Finset.sup_union]; exact Submodule.add_mem_sup hS hT⟩
    | smul r y _ hy =>
      obtain ⟨S, hS⟩ := hy
      exact ⟨S, Submodule.smul_mem _ r hS⟩
  obtain ⟨S, hS⟩ := hsup
  exact key S a hS hμ

end Weight

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The tensor of the root vectors at a position of a reduced word is a combination of tensors
of a non-empty word in the `E i` and a rearrangement of it in the `F i`. -/
theorem tmul_rootVector_mem_span (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) :
    Hadic.tmul k (posRootVector k C t w r) (negRootVector k C t w r) ∈
      Submodule.span k⟦X⟧ {x | ∃ v u : List I, v ≠ [] ∧ v.Perm u ∧
        x = Hadic.tmul k (v.map (E k C t)).prod (u.map (F k C t)).prod} := by
  have hg : ∀ i j, Commute (H k C t i) ((K k C t j : (UhB k C t)ˣ) : UhB k C t) :=
    fun i j => (K_commute_H k C t j i).symm
  have hginv : ∀ i j, Commute (H k C t i) (((K k C t j)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
    fun i j => (K_commute_H k C t j i).symm.units_inv_right
  have hpos := mem_span_prod_of_weight (μ := C.wordRoot w r) hC (E k C t) (d := 1) one_ne_zero
    (fun i j => by rw [mem_adWeight, one_smul, cartanWeight_single, one_mul, H_mul_E_sub])
    (posRootVector_mem_adjoin_E hC ht hw r) fun i => by
      rw [mem_adWeight, one_smul]
      exact H_mul_rootVectorE_sub k C t _ _ _ hg hginv w r i
  have hneg := mem_span_prod_of_weight (μ := C.wordRoot w r) hC (F k C t) (d := -1) (by decide)
    (fun i j => by
      rw [mem_adWeight, neg_one_zsmul, AddMonoidHom.neg_apply, cartanWeight_single, one_mul,
        H_mul_F_sub, neg_smul])
    (negRootVector_mem_adjoin_F hC ht hw r) fun i => by
      rw [mem_adWeight, neg_one_zsmul, AddMonoidHom.neg_apply, neg_smul]
      exact H_mul_rootVectorF_sub k C t _ _ _ hg hginv w r i
  generalize posRootVector k C t w r = a at hpos ⊢
  generalize negRootVector k C t w r = b at hneg ⊢
  induction hpos, hneg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hy
    refine Submodule.subset_span ⟨v, u, ?_, perm_of_sum_single_eq (hv.trans hu.symm), rfl⟩
    rintro rfl
    exact CartanDatum.wordRoot_ne_zero C w r hv.symm
  | zero_left y _ =>
    rw [Hadic.tmul, TensorProduct.zero_tmul, map_zero]; exact zero_mem _
  | zero_right x _ =>
    rw [Hadic.tmul, TensorProduct.tmul_zero, map_zero]; exact zero_mem _
  | add_left x y z _ _ _ hx hy =>
    rw [Hadic.tmul, TensorProduct.add_tmul, map_add]; exact add_mem hx hy
  | add_right x y z _ _ _ hx hy =>
    rw [Hadic.tmul, TensorProduct.tmul_add, map_add]; exact add_mem hx hy
  | smul_left r x y _ _ h =>
    rw [Hadic.tmul, ← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ r h
  | smul_right r x y _ _ h =>
    rw [Hadic.tmul, TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ r h

/-- **Drinfeld's form of the multiplicative R-matrix** along a reduced word. -/
theorem hasDrinfeldForm_multiplicativeRMatrix (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsReducedWord w) :
    HasDrinfeldForm k C t hC (multiplicativeRMatrix k C t hC w) := by
  refine ⟨_, ?_, rfl⟩
  refine List.prod_induction (fun x => x - 1 ∈ Hadic.closure k _) (fun a b ha hb => ?_)
    (by rw [sub_self]; exact zero_mem _) fun x hx => ?_
  · have hab := Hadic.mul_mem_closure
      (fun x hx y hy => mul_mem_span_tmul_prod_perm k C t hx hy) ha hb
    have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul]
      abel
    rw [e]
    exact add_mem (add_mem hab ha) hb
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span k⟦X⟧ {x | ∃ v u : List I, v ≠ [] ∧ v.Perm u ∧
      x = Hadic.tmul k (v.map (E k C t)).prod (u.map (F k C t)).prod} := ⟨_, rfl⟩
  have hmem := tmul_rootVector_mem_span k C t hC ht hw r
  rw [← hS] at hmem ⊢
  intro n
  obtain ⟨T, hT⟩ := Hadic.hasSum_qExp k (A := Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
    (exists_q_pow_sub_inv_smul_eq k t (C.d (w.get r))
      (Hadic.tmul k (posRootVector k C t w r) (negRootVector k C t w r))) n
  obtain ⟨y, hy⟩ := hT (insert 0 T) (Finset.subset_insert 0 T)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 T)] at hy
  refine ⟨∑ m ∈ (insert 0 T).erase 0, Hadic.qExpTerm k
    (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
    ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        Hadic.tmul k (posRootVector k C t w r) (negRootVector k C t w r)) m,
    sum_mem fun m hm => ?_, y, (Eq.trans ?_ hy)⟩
  · rw [Hadic.qExpTerm_eq_smul k _ (Hadic.isUnit_prod_sum_range_pow_of_forall
      (isUnit_sum_range_zpow_neg_two k (isUnit_qFactorial_q_pow k t (C.d (w.get r)))) m), smul_pow,
      smul_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.ne_of_mem_erase hm)
    clear hm
    induction m with
    | zero => rwa [pow_one]
    | succ m ih =>
      rw [pow_succ, hS]
      exact mul_mem_span_tmul_prod_perm k C t (hS ▸ ih) (hS ▸ hmem)
  · rw [Hadic.qExpTerm_eq_smul k _ (Hadic.isUnit_prod_sum_range_pow_of_forall
      (isUnit_sum_range_zpow_neg_two k (isUnit_qFactorial_q_pow k t (C.d (w.get r)))) 0)]
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, Ring.inverse_one, one_smul]
    abel

end UhB

end QuantumGroup
