import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The bar construction of a topological monoid

For a topological monoid `Γ` and a left `Γ`-space `P` the bar construction `B(∗, Γ, P)` is the
simplicial space with `Γᵏ × P` as its space of `k`-simplices. A simplicial operator multiplies the
entries of a chain `(m₁, …, mₖ)` between the values of a monotone map.

## Main definitions

* `segment`: the product of the entries of a chain between two positions.
* `monoidBar`: the simplicial space `B(∗, Γ, P)`.

## Main results

* `segment_sigma`: the product of a concatenation of chains is the product of their products.
* `monoidBar_δ_zero`, `monoidBar_δ_inner`, `monoidBar_δ_last`, `monoidBar_σ`: the faces and the
  degeneracies.
-/

universe w

open CategoryTheory Opposite Simplicial

noncomputable section

namespace AdditionalLemmas

/-- The value of `Fin.succAbove`. -/
theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 1 := by
  rw [Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The value of `Fin.predAbove`. -/
theorem val_predAbove {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (i.predAbove j : ℕ) = if (i : ℕ) < j then (j : ℕ) - 1 else j := by
  rw [Fin.predAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

section Segment

variable {Γ : Type w} [Monoid Γ] {k l : ℕ}

/-- The product `mᵢ ⋯ mⱼ₋₁` of the entries of `m` from `i` to `j`. -/
def segment (m : Fin k → Γ) (i j : ℕ) : Γ :=
  ((List.range' i (j - i)).map fun n => if h : n < k then m ⟨n, h⟩ else 1).prod

/-- The empty product is `1`. -/
theorem segment_self (m : Fin k → Γ) (i : ℕ) : segment m i i = 1 := by
  simp [segment]

/-- The product of a single entry. -/
theorem segment_succ (m : Fin k → Γ) (i : Fin k) : segment m i (i + 1) = m i := by
  simp [segment]

/-- The product of a single entry, with positions known only up to equality. -/
theorem segment_eq {a b : ℕ} (m : Fin k → Γ) (i : Fin k) (ha : a = i) (hb : b = i + 1) :
    segment m a b = m i := by
  subst ha hb
  exact segment_succ m i

/-- The products of adjacent parts of a chain multiply to the product of both parts. -/
theorem segment_mul (m : Fin k → Γ) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    segment m i j * segment m j n = segment m i n := by
  have h : List.range' i (j - i) ++ List.range' j (n - j) = List.range' i (n - i) := by
    have := List.range'_append_1 (s := i) (m := j - i) (n := n - j)
    rw [Nat.add_sub_cancel' hij] at this
    rw [this]
    congr 1
    omega
  rw [segment, segment, ← List.prod_append, ← List.map_append, h, segment]

/-- The product of a chain of length two. -/
theorem segment_pair (x y : Γ) : segment ![x, y] 0 2 = x * y := by
  rw [← segment_mul _ zero_le_one one_le_two]
  exact congrArg₂ (· * ·) (segment_succ ![x, y] 0) (segment_succ ![x, y] 1)

/-- The chain `θ^* m`, whose entries are the products of the entries of `m` between the values of
`θ`. -/
def pullback (θ : Fin (l + 1) →o Fin (k + 1)) (m : Fin k → Γ) (i : Fin l) : Γ :=
  segment m (θ i.castSucc) (θ i.succ)

/-- The products of the chain `θ^* m` are those of `m` between the values of `θ`. -/
theorem segment_pullback (θ : Fin (l + 1) →o Fin (k + 1)) (m : Fin k → Γ) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l + 1) :
    segment (pullback θ m) i j = segment m (θ ⟨i, hij.trans_lt hj⟩) (θ ⟨j, hj⟩) := by
  induction j, hij using Nat.le_induction with
  | base => rw [segment_self, segment_self]
  | succ j hij ih =>
    have h1 := segment_succ (pullback θ m) ⟨j, by omega⟩
    rw [← segment_mul _ hij j.le_succ, ih (by omega), h1]
    exact segment_mul m (θ.monotone (Fin.mk_le_mk.2 hij)) (θ.monotone (Fin.mk_le_mk.2 j.le_succ))

/-- The products of a chain depend continuously on its entries. -/
theorem continuous_segment [TopologicalSpace Γ] [ContinuousMul Γ] (i j : ℕ) :
    Continuous fun m : Fin k → Γ => segment m i j := by
  refine continuous_list_prod _ fun n _ => ?_
  by_cases h : n < k
  · simpa only [h, dite_true] using continuous_apply _
  · simpa only [h, dite_false] using continuous_const

/-- The entries of `m` with positions `a, …, a + b - 1` have the product of their own chain. -/
theorem segment_add (m : Fin k → Γ) {a b : ℕ} (y : Fin b → Γ)
    (hy : ∀ l : Fin b, ∃ h : a + l < k, m ⟨a + l, h⟩ = y l) :
    segment m a (a + b) = segment y 0 b := by
  rw [segment, segment, Nat.add_sub_cancel_left, Nat.sub_zero, List.range'_eq_map_range,
    List.range'_eq_map_range, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  obtain ⟨h, hl'⟩ := hy ⟨l, List.mem_range.1 hl⟩
  simp only [Function.comp_apply, Nat.zero_add, dif_pos (show a + l < k from h),
    dif_pos (List.mem_range.1 hl)]
  exact hl'

/-- The product of a concatenation of chains is the product of their products. -/
theorem segment_sigma (ns : Fin k → ℕ) (x : ∀ i, Fin (ns i) → Γ) :
    segment (fun j : Fin (∑ i, ns i) => x (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2)
      0 (∑ i, ns i) = segment (fun i => segment (x i) 0 (ns i)) 0 k := by
  let M : ℕ → ℕ := fun r => if h : r < k then ns ⟨r, h⟩ else 0
  have hM (r : Fin k) : M r = ns r := dif_pos r.2
  have hpos (i : Fin k) (l : Fin (ns i)) :
      (finSigmaFinEquiv ⟨i, l⟩ : ℕ) = ∑ r ∈ Finset.range i, M r + l := by
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    exact congrArg (· + (l : ℕ)) (Finset.sum_congr rfl fun r _ => (hM _).symm)
  have key (j : ℕ) (hj : j ≤ k) :
      segment (fun j : Fin (∑ i, ns i) => x (finSigmaFinEquiv.symm j).1
        (finSigmaFinEquiv.symm j).2) 0 (∑ r ∈ Finset.range j, M r) =
        segment (fun i => segment (x i) 0 (ns i)) 0 j := by
    induction j with
    | zero => rw [Finset.sum_range_zero, segment_self, segment_self]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← segment_mul _ (Nat.zero_le _) (Nat.le_add_right _ _),
        ← segment_mul _ (Nat.zero_le j) j.le_succ, ih (Nat.le_of_succ_le hj)]
      refine congrArg _ (Eq.trans ?_ (segment_succ (fun i => segment (x i) 0 (ns i)) ⟨j, hj⟩).symm)
      rw [hM ⟨j, hj⟩]
      refine segment_add _ _ fun l => ?_
      have h := hpos ⟨j, hj⟩ l
      refine ⟨h ▸ Fin.is_lt _, ?_⟩
      have e : (⟨∑ r ∈ Finset.range j, M r + l, h ▸ Fin.is_lt _⟩ : Fin (∑ i, ns i)) =
        finSigmaFinEquiv ⟨⟨j, hj⟩, l⟩ := Fin.ext h.symm
      refine (congrArg (fun t => x (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2) e).trans
        (congrArg (fun p : Σ i, Fin (ns i) => x p.1 p.2) (Equiv.symm_apply_apply _ _))
  have hs : ∑ r ∈ Finset.range k, M r = ∑ i, ns i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ => hM r
  have h := key k le_rfl
  rwa [hs] at h

end Segment

variable (Γ P : Type w) [Monoid Γ] [MulAction Γ P]

/-- The simplicial operator `θ^*` on `B(∗, Γ, P)`. -/
def monoidBarMap {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) (z : (Fin k → Γ) × P) :
    (Fin l → Γ) × P :=
  (pullback θ z.1, segment z.1 (θ (Fin.last l)) k • z.2)

variable [TopologicalSpace Γ] [TopologicalSpace P] [ContinuousMul Γ] [ContinuousSMul Γ P]

/-- The simplicial operators on `B(∗, Γ, P)` are continuous. -/
theorem continuous_monoidBarMap {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) :
    Continuous (monoidBarMap Γ P θ) :=
  (continuous_pi fun _ => (continuous_segment _ _).comp continuous_fst).prodMk
    (((continuous_segment _ _).comp continuous_fst).smul continuous_snd)

/-- The bar construction `B(∗, Γ, P)` of a topological monoid `Γ` and a left `Γ`-space `P`, with
`Γᵏ × P` as its space of `k`-simplices. -/
def monoidBar : SimplicialObject TopCat.{w} where
  obj n := TopCat.of ((Fin n.unop.len → Γ) × P)
  map θ := TopCat.ofHom ⟨monoidBarMap Γ P θ.unop.toOrderHom, continuous_monoidBarMap Γ P _⟩
  map_id n := TopCat.hom_ext <| ContinuousMap.ext fun z => by
    refine Prod.ext (funext fun i => ?_) ?_
    · exact segment_succ z.1 i
    · exact (congrArg (· • z.2) (segment_self z.1 n.unop.len)).trans (one_smul Γ z.2)
  map_comp {n n' n''} θ ψ := TopCat.hom_ext <| ContinuousMap.ext fun z => by
    refine Prod.ext (funext fun i => ?_) ?_
    · exact (segment_pullback θ.unop.toOrderHom z.1 (ψ.unop.toOrderHom.monotone
        (Fin.castSucc_lt_succ.le)) (Fin.is_lt _)).symm
    · refine Eq.trans ?_ (mul_smul _ _ _)
      refine congrArg (· • z.2) ?_
      have h := segment_pullback θ.unop.toOrderHom z.1 (ψ.unop.toOrderHom (Fin.last _)).is_le
        (Nat.lt_succ_self _)
      refine Eq.trans ?_ (congrArg (· * _) h.symm)
      exact (segment_mul z.1 (θ.unop.toOrderHom.monotone (Fin.le_last _)) (Fin.is_le _)).symm

variable {Γ P}

/-- The first face forgets the first entry of the chain. -/
theorem monoidBar_δ_zero (k : ℕ) (m : Fin (k + 1) → Γ) (p : P) :
    ((monoidBar Γ P).δ 0).hom (m, p) = (Fin.tail m, p) := by
  refine Prod.ext (funext fun n => ?_) ?_
  · exact segment_eq m n.succ (val_succAbove _ _) (val_succAbove _ _)
  · refine (congrArg (· • p) (?_ : _ = (1 : Γ))).trans (one_smul Γ p)
    exact (congrArg (segment m · _) (val_succAbove _ _)).trans (segment_self m (k + 1))

/-- The last face lets the last entry of the chain act on `P`. -/
theorem monoidBar_δ_last (k : ℕ) (m : Fin (k + 1) → Γ) (p : P) :
    ((monoidBar Γ P).δ (Fin.last (k + 1))).hom (m, p) = (Fin.init m, m (Fin.last k) • p) := by
  refine Prod.ext (funext fun n => ?_) ?_
  · refine segment_eq m n.castSucc ((val_succAbove _ _).trans (if_pos ?_))
      ((val_succAbove _ _).trans (if_pos ?_))
    · exact n.2.trans (Nat.lt_succ_self k)
    · exact Nat.succ_lt_succ n.2
  · refine congrArg (· • p) (segment_eq m (Fin.last k) ((val_succAbove _ _).trans (if_pos ?_)) rfl)
    exact Nat.lt_succ_self k

/-- An inner face multiplies two adjacent entries of the chain. -/
theorem monoidBar_δ_inner (k : ℕ) (i : Fin k) (m : Fin (k + 1) → Γ) (p : P) :
    ((monoidBar Γ P).δ i.succ.castSucc).hom (m, p) =
      (Fin.contractNth i.castSucc (· * ·) m, p) := by
  refine Prod.ext (funext fun n : Fin k => ?_) ?_
  · have h1 : (i.succ.castSucc.succAbove n.castSucc : ℕ) = if (n : ℕ) < i + 1 then (n : ℕ) else n + 1 :=
      val_succAbove _ _
    have h2 : (i.succ.castSucc.succAbove n.succ : ℕ) =
        if (n : ℕ) + 1 < i + 1 then (n : ℕ) + 1 else n + 1 + 1 :=
      val_succAbove _ _
    change segment m (i.succ.castSucc.succAbove n.castSucc) (i.succ.castSucc.succAbove n.succ) = _
    rw [h1, h2]
    rcases lt_trichotomy (n : ℕ) i with h | h | h
    · rw [if_pos (by omega), if_pos (by omega)]
      exact (segment_succ m n.castSucc).trans (Fin.contractNth_apply_of_lt i.castSucc _ m n h).symm
    · rw [if_pos (by omega), if_neg (by omega), ← segment_mul m (Nat.le_succ n) (Nat.le_succ _)]
      exact (congrArg₂ (· * ·) (segment_succ m n.castSucc) (segment_succ m n.succ)).trans
        (Fin.contractNth_apply_of_eq i.castSucc _ m n h).symm
    · rw [if_neg (by omega), if_neg (by omega)]
      exact (segment_succ m n.succ).trans (Fin.contractNth_apply_of_gt i.castSucc _ m n h).symm
  · refine (congrArg (· • p) (?_ : _ = (1 : Γ))).trans (one_smul Γ p)
    refine (congrArg (segment m · _) ((val_succAbove _ _).trans (if_neg ?_))).trans
      (segment_self m (k + 1))
    exact not_lt.2 i.2

/-- A degeneracy inserts the unit into the chain. -/
theorem monoidBar_σ (k : ℕ) (j : Fin (k + 1)) (m : Fin k → Γ) (p : P) :
    ((monoidBar Γ P).σ j).hom (m, p) = (Fin.insertNth (α := fun _ => Γ) j 1 m, p) := by
  have hv (n : Fin (k + 2)) : (j.predAbove n : ℕ) = if (j : ℕ) < n then (n : ℕ) - 1 else n :=
    val_predAbove _ _
  refine Prod.ext (Fin.eq_insertNth_iff.2 ⟨?_, funext fun n => ?_⟩) ?_
  · change segment m (j.predAbove j.castSucc) (j.predAbove j.succ) = 1
    rw [hv, hv, Fin.val_castSucc, Fin.val_succ, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    exact segment_self m j
  · change segment m (j.predAbove (j.succAbove n).castSucc) (j.predAbove (j.succAbove n).succ) = m n
    rw [hv, hv, Fin.val_castSucc, Fin.val_succ, val_succAbove]
    refine segment_eq m n ?_ ?_ <;> split_ifs <;> omega
  · refine (congrArg (· • p) (?_ : _ = (1 : Γ))).trans (one_smul Γ p)
    refine (congrArg (segment m · _) (hv _)).trans ?_
    rw [if_pos (show (j : ℕ) < Fin.last (k + 1) from j.2)]
    exact segment_self m k

section Maps

variable (Γ : Type w) [Monoid Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
  {P Q : Type w} [TopologicalSpace P] [MulAction Γ P] [ContinuousSMul Γ P]
  [TopologicalSpace Q] [MulAction Γ Q] [ContinuousSMul Γ Q]

/-- The map `B(∗, Γ, P) → B(∗, Γ, Q)` of an equivariant map `P → Q`. -/
def monoidBarHom (f : C(P, Q)) (hf : ∀ (m : Γ) p, f (m • p) = m • f p) :
    monoidBar Γ P ⟶ monoidBar Γ Q where
  app _ := TopCat.ofHom ⟨Prod.map id f, continuous_id.prodMap f.continuous⟩
  naturality _ _ _ := TopCat.hom_ext <| ContinuousMap.ext fun z =>
    Prod.ext rfl (hf _ z.2)

/-- Right multiplication by `y` on `B(∗, Γ, Γ)`. -/
def monoidBarMulRight (y : Γ) : monoidBar Γ Γ ⟶ monoidBar Γ Γ :=
  monoidBarHom Γ ⟨(· * y), continuous_mul_const y⟩ fun m p => mul_assoc m p y

end Maps

end AdditionalLemmas
