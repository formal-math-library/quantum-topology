import Canon.Lemmas.WFoam.Structure.SemiDirect
import Canon.Lemmas.Jacobi.Wheeling.GraftModel

/-!
# Series of trees and wheels

The trees of a tuple of series of Lie polynomials form a map of Lie algebras from the tangential
derivations, which acts on the wheels through the action on cyclic words, and lowering the trees
costs the wheels of the divergence (Bar-Natan–Dancso II, Propositions 3.19, 3.21 and 3.27).

## Main definitions

* `WFoamB.StrandWords.treeSeries a`: the trees of a tuple of series.
* `WFoamB.StrandWords.lowerSeries a`: the lowered trees of a tuple of series.

## Main results

* `WFoamB.StrandWords.treeSeries_eq_upper`: the series of trees is `u`.
* `WFoamB.StrandWords.lie_treeSeries`: the bracket of two series of trees.
* `WFoamB.StrandWords.lie_treeSeries_wheelSum`: the bracket of trees and wheels.
* `WFoamB.StrandWords.lie_wheelSum_wheelSum`: the wheels commute.
* `WFoamB.StrandWords.lowerSeries_eq`: lower trees are upper trees plus the divergence.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

theorem treeMap_mem_degreePart {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ gradedPart K (Fin n) d) (j : Fin n) :
    treeMap K j p ∈ ArrowAlgebra.degreePart K n d := by
  rw [map_eq_sum_repr _ hp]
  refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
  rw [treeMap_basis]
  exact Submodule.subset_span
    ⟨_, by rw [(StrandDiagram.tree_val j _).2, List.length_ofFn], rfl⟩

theorem lowerMap_mem_degreePart {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ gradedPart K (Fin n) d) (j : Fin n) :
    lowerMap K j p ∈ ArrowAlgebra.degreePart K n d := by
  rw [map_eq_sum_repr _ hp]
  refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
  rw [lowerMap_basis]
  exact Submodule.subset_span
    ⟨_, by rw [(StrandDiagram.lowerTree_val j _).2, List.length_ofFn], rfl⟩

/-- The trees of a tuple of series: the `j`-th series has its heads on strand `j`, above the
tails. -/
noncomputable def treeSeries :
    (Fin n → KV.Ass K (Fin n)) →ₗ[K] GradedCompletion (ArrowAlgebra.degreePart K n) where
  toFun a := GradedCompletion.mk _ fun d =>
    ⟨∑ j, treeMap K j (component (gradedPart K (Fin n)) d (a j)),
      Submodule.sum_mem _ fun j _ => treeMap_mem_degreePart (KV.Ass.component_mem d _) j⟩
  map_add' a b := GradedCompletion.ext fun d => by
    simp only [GradedCompletion.component_mk, map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r a := GradedCompletion.ext fun d => by
    simp only [GradedCompletion.component_mk, map_smul, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]

/-- The lowered trees of a tuple of series: the `j`-th series has its heads on strand `j`, below
the tails. -/
noncomputable def lowerSeries :
    (Fin n → KV.Ass K (Fin n)) →ₗ[K] GradedCompletion (ArrowAlgebra.degreePart K n) where
  toFun a := GradedCompletion.mk _ fun d =>
    ⟨∑ j, lowerMap K j (component (gradedPart K (Fin n)) d (a j)),
      Submodule.sum_mem _ fun j _ => lowerMap_mem_degreePart (KV.Ass.component_mem d _) j⟩
  map_add' a b := GradedCompletion.ext fun d => by
    simp only [GradedCompletion.component_mk, map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r a := GradedCompletion.ext fun d => by
    simp only [GradedCompletion.component_mk, map_smul, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]

theorem component_treeSeries (a : Fin n → KV.Ass K (Fin n)) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (treeSeries a) =
      ∑ j, treeMap K j (component (gradedPart K (Fin n)) d (a j)) :=
  GradedCompletion.component_mk _ d

theorem component_lowerSeries (a : Fin n → KV.Ass K (Fin n)) (d : ℕ) :
    component (ArrowAlgebra.degreePart K n) d (lowerSeries a) =
      ∑ j, lowerMap K j (component (gradedPart K (Fin n)) d (a j)) :=
  GradedCompletion.component_mk _ d

/-- The series of trees of the tuple of `(D, α)` is `u(D, α)`. -/
theorem treeSeries_eq_upper (D : KV.tder K n) (α : Fin n → K) :
    treeSeries (fun j => (D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j) =
      ArrowAlgebra.upper D α :=
  GradedCompletion.ext fun d => by rw [component_treeSeries, component_upper]

theorem component_mem_lieColour {f : KV.Ass K (Fin n)} (hf : f ∈ KV.lie K (Fin n)) (d : ℕ) :
    component (gradedPart K (Fin n)) d f ∈ lieColour K n d :=
  mem_lieColour (KV.mem_lie_iff.1 hf d) (KV.Ass.component_mem d f)

/-- The bracket of the terms of two series of trees. -/
theorem lie_sum_treeMap {d e : ℕ} {p q : Fin n → FreeAlgebra K (Fin n)}
    (hp : ∀ i, p i ∈ lieColour K n d) (hq : ∀ i, q i ∈ lieColour K n e) :
    ⁅∑ i, treeMap K i (p i), ∑ j, treeMap K j (q j)⁆ =
      (∑ i, treeMap K i ⁅p i, q i⁆) + (∑ j, treeMap K j (KV.polyTupleDer p (q j))) -
        ∑ i, treeMap K i (KV.polyTupleDer q (p i)) := by
  simp only [sum_lie, lie_sum, lie_treeMap_treeMap (hp _) (hq _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single]

/-- The bracket of two series of trees is the series of the bracket of their derivations. -/
theorem lie_treeSeries {a b : Fin n → KV.Ass K (Fin n)} (ha : ∀ k, a k ∈ KV.lie K (Fin n))
    (hb : ∀ k, b k ∈ KV.lie K (Fin n)) :
    ⁅treeSeries a, treeSeries b⁆ = treeSeries (fun k =>
      KV.tupleDer a (b k) - KV.tupleDer b (a k) + (a k * b k - b k * a k)) := by
  refine GradedCompletion.ext fun d => ?_
  have hswap : ∀ k, component (gradedPart K (Fin n)) d (KV.tupleDer b (a k)) =
      ∑ p ∈ Finset.antidiagonal d, KV.polyTupleDer
        (fun i => component (gradedPart K (Fin n)) p.2 (b i))
        (component (gradedPart K (Fin n)) p.1 (a k)) := fun k => by
    rw [KV.component_tupleDer, ← Finset.Nat.sum_antidiagonal_swap]
    rfl
  rw [component_treeSeries, Ring.lie_def, map_sub, GradedCompletion.component_mul,
    GradedCompletion.component_mul, ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
      component (ArrowAlgebra.degreePart K n) p.1 (treeSeries b) *
        component (ArrowAlgebra.degreePart K n) p.2 (treeSeries a)), ← Finset.sum_sub_distrib]
  simp only [Prod.fst_swap, Prod.snd_swap, component_treeSeries, ← Ring.lie_def,
    lie_sum_treeMap (fun i => component_mem_lieColour (ha i) _)
      (fun i => component_mem_lieColour (hb i) _),
    map_add, map_sub (component (gradedPart K (Fin n)) d) (KV.tupleDer a _), KV.component_tupleDer,
    hswap, KV.Ass.component_lie, map_sub, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.antidiagonal d), Finset.sum_comm (s := Finset.antidiagonal d),
    Finset.sum_comm (s := Finset.antidiagonal d)]
  abel

variable [CharZero K]

/-- Trees act on wheels by their derivation. -/
theorem lie_treeSeries_wheelSum {a : Fin n → KV.Ass K (Fin n)}
    (ha : ∀ k, a k ∈ KV.lie K (Fin n)) (f : KV.Ass K (Fin n)) :
    ⁅treeSeries a, ArrowAlgebra.wheelsOfTr (KV.tr.mk f)⁆ =
      ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.tupleDer a f)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wheelSum, KV.component_tupleDer, map_sum, Ring.lie_def, map_sub,
    GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
      component (ArrowAlgebra.degreePart K n) p.1 (ArrowAlgebra.wheelsOfTr (KV.tr.mk f)) *
        component (ArrowAlgebra.degreePart K n) p.2 (treeSeries a)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, component_treeSeries, component_wheelSum,
    ← Ring.lie_def, sum_lie, lie_treeMap_wheelMap (component_mem_lieColour (ha _) _)]
  rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, Finset.univ_sum_single]

/-- The wheels commute. -/
theorem lie_wheelSum_wheelSum (x y : KV.tr K (Fin n)) :
    ⁅ArrowAlgebra.wheelsOfTr x, ArrowAlgebra.wheelsOfTr y⁆ = 0 := by
  obtain ⟨f, rfl⟩ := KV.tr.mk_surjective x
  obtain ⟨g, rfl⟩ := KV.tr.mk_surjective y
  refine GradedCompletion.ext fun d => ?_
  rw [Ring.lie_def, map_sub, GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
      component (ArrowAlgebra.degreePart K n) p.1 (ArrowAlgebra.wheelsOfTr (KV.tr.mk g)) *
        component (ArrowAlgebra.degreePart K n) p.2 (ArrowAlgebra.wheelsOfTr (KV.tr.mk f))),
    ← Finset.sum_sub_distrib, map_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, component_wheelSum, ← Ring.lie_def,
    lie_wheelMap_wheelMap]

/-- The wheels of the words ending with a letter, through the partial derivative. -/
theorem wheelMap_endsLetter (j : Fin n) (p : FreeAlgebra K (Fin n)) :
    wheelMap K (endsLetter K j p) =
      wheelMap K (FreeAlgebra.ι K j * KV.polyPartialDeriv K j p) := by
  rw [← wheelMap_mul_comm]
  congr 1
  refine LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => ?_ :
    endsLetter K j = LinearMap.mulRight K (FreeAlgebra.ι K j) ∘ₗ KV.polyPartialDeriv K j) p
  obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
  rw [endsLetter_basis, LinearMap.comp_apply, LinearMap.mulRight_apply, KV.polyPartialDeriv,
    Module.Basis.constr_basis, FreeMonoid.toList_ofList]
  split_ifs with h
  · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h
    rw [List.dropLast_concat, FreeMonoid.ofList_append, FreeAlgebra.basisFreeMonoid_apply,
      FreeAlgebra.basisFreeMonoid_apply, map_mul]
    rfl
  · rw [zero_mul]

/-- Lowering the trees costs the wheels of the divergence. -/
theorem lowerSeries_eq {a : Fin n → KV.Ass K (Fin n)} (ha : ∀ k, a k ∈ KV.lie K (Fin n)) :
    lowerSeries a = treeSeries a + ArrowAlgebra.wheelsOfTr (KV.div a) := by
  rw [KV.div_apply]
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, component_lowerSeries, component_treeSeries, component_wheelSum, ← sub_eq_iff_eq_add',
    ← Finset.sum_sub_distrib]
  simp only [lowerMap_sub_treeMap (component_mem_lieColour (ha _) _), wheelMap_endsLetter]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases d with
  | zero =>
    rw [KV.Ass.component_zero_gen_mul,
      (KV.Ass.component_zero_eq_zero_iff (f := a j)).2 (KV.coeff_nil_of_mem_lie (ha j))]
    simp
  | succ d => rw [KV.Ass.component_gen_mul, KV.Ass.component_partialDeriv]

end StrandWords

end WFoamB
