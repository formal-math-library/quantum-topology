import Canon.WFoam.AlgStructure
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The powers of the augmentation ideal by outputs of expressions

The `m`-th power of the augmentation ideal `I` of an algebraic structure is spanned by the outputs
of the algebraic expressions that have at least `m` inputs in `I`.

## Main results

* `AlgStructure.augPow_iff_mem_span`: the powers `AlgStructure.AugPow` are these spans.
-/

universe u w x

namespace AlgStructure

variable {S : AlgSignature.{u}} (O : AlgStructure.{u, w} S) (k : Type x) [CommRing k]

/-- The combination `f` is the output of an algebraic expression, that is, of a composition of
operations, with `n` inputs in the augmentation ideal, the others being any combinations. -/
inductive IsOutput : ℕ → ∀ α : S.Kind, (O.Obj α →₀ k) → Prop
  | input (α : S.Kind) (f : O.Obj α →₀ k) : IsOutput 0 α f
  | ideal (α : S.Kind) (f : O.Obj α →₀ k) (hf : (f.sum fun _ c => c) = 0) : IsOutput 1 α f
  | op (β : S.Op) (n : Fin (S.dom β).length → ℕ)
      (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k)
      (hf : ∀ i, IsOutput (n i) ((S.dom β).get i) (f i)) :
      IsOutput (∑ i, n i) (S.cod β) (O.opLin k β f)

variable {O k}

/-- An operation with one input varying. -/
theorem opLin_update {β : S.Op}
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) {i : Fin (S.dom β).length}
    {g : O.Obj ((S.dom β).get i) →₀ k} {t : Finset (O.Obj ((S.dom β).get i))}
    (ht : g.support ⊆ t) :
    O.opLin k β (Function.update f i g) =
      ∑ a ∈ Fintype.piFinset (Function.update (fun j => (f j).support) i t),
        g (a i) • (∏ j ∈ Finset.univ.erase i, f j (a j)) • Finsupp.single (O.op β a) 1 := by
  have hp (a : ∀ j, O.Obj ((S.dom β).get j)) : ∏ j, Function.update f i g j (a j) =
      g (a i) * ∏ j ∈ Finset.univ.erase i, f j (a j) := by
    have h : ∀ j ∈ Finset.univ.erase i, Function.update f i g j (a j) = f j (a j) := fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_congr rfl h]
  rw [opLin]
  refine (Finset.sum_subset (Fintype.piFinset_subset _ _ fun j => ?_) fun a _ ha => ?_).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  · rcases eq_or_ne j i with rfl | hj
    · rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · obtain ⟨j, hj⟩ := not_forall.1 fun h => ha (Fintype.mem_piFinset.2 h)
    have h : ∏ j, Function.update f i g j (a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Finsupp.notMem_support_iff.1 hj)
    rw [h, zero_smul]
  · rw [hp, mul_smul]

variable (O k) in
/-- The extension of an operation to combinations of objects is linear in each input. -/
noncomputable def opMultilinearMap (β : S.Op) :
    MultilinearMap k (fun i : Fin (S.dom β).length => O.Obj ((S.dom β).get i) →₀ k)
      (O.Obj (S.cod β) →₀ k) where
  toFun := O.opLin k β
  map_update_add' {inst} f i x y := by
    classical
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
    rw [opLin_update f (t := x.support ∪ y.support) Finsupp.support_add,
      opLin_update f (Finset.subset_union_left (s₂ := y.support)),
      opLin_update f (Finset.subset_union_right (s₁ := x.support)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => add_smul _ _ _
  map_update_smul' {inst} f i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
    rw [opLin_update f (t := x.support) Finsupp.support_smul, opLin_update f subset_rfl,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _

/-- An operation sends spans to the span of its values. -/
theorem opLin_mem_of_mem_span {β : S.Op} {W : Submodule k (O.Obj (S.cod β) →₀ k)}
    {s : ∀ i : Fin (S.dom β).length, Set (O.Obj ((S.dom β).get i) →₀ k)}
    (hs : ∀ g, (∀ i, g i ∈ s i) → O.opLin k β g ∈ W)
    {f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k}
    (hf : ∀ i, f i ∈ Submodule.span k (s i)) : O.opLin k β f ∈ W := by
  have key (t : Finset (Fin (S.dom β).length)) : ∀ f, (∀ i ∈ t, f i ∈ Submodule.span k (s i)) →
      (∀ i ∉ t, f i ∈ s i) → O.opLin k β f ∈ W := by
    induction t using Finset.induction_on with
    | empty => exact fun f _ h => hs f fun i => h i (Finset.notMem_empty i)
    | insert i t hi ih =>
      intro f hf hf'
      rw [← Function.update_eq_self i f]
      let L := (opMultilinearMap O k β).toLinearMap f i
      show L (f i) ∈ W
      refine Submodule.span_induction (p := fun x _ => L x ∈ W)
        (fun x hx => ih _ (fun j hj => ?_) fun j hj => ?_) ?_ (fun x y _ _ hx hy => ?_)
        (fun c x _ hx => ?_) (hf i (Finset.mem_insert_self i t))
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hf j (Finset.mem_insert_of_mem hj)
      · rcases eq_or_ne j i with rfl | hji
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hf' j fun h => (Finset.mem_insert.1 h).elim hji hj
      · exact (map_zero L).symm ▸ W.zero_mem
      · exact (map_add L x y).symm ▸ W.add_mem hx hy
      · exact (map_smul L c x).symm ▸ W.smul_mem c hx
  exact key Finset.univ f (fun i _ => hf i) fun i hi => (hi (Finset.mem_univ i)).elim

/-- The output of an expression with `n` inputs in the augmentation ideal lies in its powers up to
the `n`-th. -/
theorem IsOutput.augPow {m n : ℕ} {α : S.Kind} {f : O.Obj α →₀ k} (hf : IsOutput O k n α f)
    (hm : m ≤ n) : AugPow O k m α f := by
  refine Nat.decreasingInduction' (P := fun n => AugPow O k n α f) (fun _ _ _ h => .anti _ _ _ h)
    hm ?_
  clear hm
  induction hf with
  | input α f => exact .all α f
  | ideal α f hf => exact .aug α f hf
  | op β n f _ ih => exact .op β n f ih

/-- **The powers of the augmentation ideal** `I`: the `m`-th one is spanned by the outputs of the
algebraic expressions that have at least `m` inputs in `I`. -/
theorem augPow_iff_mem_span {m : ℕ} {α : S.Kind} {f : O.Obj α →₀ k} :
    AugPow O k m α f ↔ f ∈ Submodule.span k {g | ∃ n, m ≤ n ∧ IsOutput O k n α g} := by
  refine ⟨fun h => ?_, fun h => (Submodule.span_le (p := O.augSubmodule k m α)).2 ?_ h⟩
  swap
  · exact fun g ⟨n, hn, hg⟩ => hg.augPow hn
  induction h with
  | zero => exact Submodule.zero_mem _
  | all α f => exact Submodule.subset_span ⟨0, le_rfl, .input α f⟩
  | aug α f hf => exact Submodule.subset_span ⟨1, le_rfl, .ideal α f hf⟩
  | op β m f _ ih =>
    refine opLin_mem_of_mem_span (fun g hg => ?_) ih
    choose n hn hg using hg
    exact Submodule.subset_span ⟨_, Finset.sum_le_sum fun i _ => hn i, .op β n g hg⟩
  | add _ _ _ _ _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul _ _ c _ _ hf => exact Submodule.smul_mem _ c hf
  | anti m α f _ ih =>
    refine Submodule.span_mono ?_ ih
    exact fun g ⟨n, hn, hg⟩ => ⟨n, (Nat.le_succ m).trans hn, hg⟩

end AlgStructure
