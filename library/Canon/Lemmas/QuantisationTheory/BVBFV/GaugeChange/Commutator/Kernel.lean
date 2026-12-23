/-
The kernel of the commutator of the boundary operator with an operator of degree zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Commutator.Collapse

/-!
# The kernel of `Ω' + Ω τ - τ Ω`

Let `κ'` and `τ` be collapsing fields of composite boundary fields, `τ` of degree zero, extended
by doing nothing on residual coordinates.  To each order of the vertex variable `Ω' + Ω τ - τ Ω`,
with `Ω'` the operator of `κ'`, is a sum over divisions of the list with one kernel on the first
part.  This kernel is a combination of constants and composite fields, does not see residual
data and vanishes on lists with a residual coordinate.

## Main definitions

* `QuantisationTheory.BVBFV.IsWordKernel`: a collapse gives constants or composite fields.
* `QuantisationTheory.BVBFV.liftKernel`: a field of boundary variables among all variables.
* `QuantisationTheory.BVBFV.commutatorValue`: the kernel.

## Main results

* `QuantisationTheory.BVBFV.collapseField_add_commutator_eq_splitSum`
* `QuantisationTheory.BVBFV.commutatorValue_inclusion`,
  `QuantisationTheory.BVBFV.commutatorValue_eq_zero_of_mem`
* `QuantisationTheory.BVBFV.exists_combination_commutatorValue`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N)

/-- Every collapse gives a constant or a composite field. -/
def IsWordKernel
    (κ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)) : Prop :=
  ∀ S, ∀ c ∈ κ S, c.2 = [] ∨ ∃ inA J q α, c.2 = [wordPoint inA J q α]

/-- A collapsing field of boundary variables among all variables: it does nothing on residual
coordinates. -/
def liftKernel
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (S : List (G.variables ι).Point) : List (StateRing × List (G.variables ι).Point) :=
  if S.all fun x => (boundaryPart? G G.eta x).isSome then
    (κ (S.filterMap (boundaryPart? G G.eta))).map fun c =>
      (c.1, c.2.map (boundaryInclusion G G.eta))
  else []

variable {G}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On boundary variables it is the field. -/
theorem liftKernel_map_inclusion
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (S : List ((G.boundaryData G.eta).variables ι).Point) :
    liftKernel G κ (S.map (boundaryInclusion G G.eta)) =
      (κ S).map fun c => (c.1, c.2.map (boundaryInclusion G G.eta)) := by
  have hp : ∀ x : ((G.boundaryData G.eta).variables ι).Point,
      boundaryPart? G G.eta (boundaryInclusion G G.eta x) = some x := by
    rintro ⟨⟨_, _, r⟩ | c, α⟩
    · exact (r : Empty).elim
    · rfl
  have hall : ((S.map (boundaryInclusion G G.eta)).all fun x =>
      (boundaryPart? G G.eta x).isSome) = true := by
    simp [hp]
  rw [liftKernel, if_pos hall, List.filterMap_map]
  congr 2
  induction S with
  | nil => rfl
  | cons x S ih => simp_all

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its values are those of the field. -/
theorem listKernelValue_liftKernel
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (S : List ((G.boundaryData G.eta).variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    listKernelValue (liftKernel G κ (S.map (boundaryInclusion G G.eta))) F =
      listKernelValue (κ S) fun m => F (m.map (boundaryInclusion G G.eta)) := by
  rw [liftKernel_map_inclusion, listKernelValue, listKernelValue, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It does nothing where a residual coordinate stands. -/
theorem liftKernel_eq_nil_of_mem
    (κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    {S : List (G.variables ι).Point} (h : ∃ x ∈ S, CompositeIndex.block? x.1 = none) :
    liftKernel G κ S = [] := by
  obtain ⟨x, hx, hb⟩ := h
  refine if_neg fun hall => ?_
  have h := List.all_eq_true.1 hall x hx
  obtain ⟨c | c, v⟩ := x
  · simp [boundaryPart?] at h
  · simp [CompositeIndex.block?] at hb

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A collapse of the extended field is one of the field. -/
theorem exists_of_mem_liftKernel
    {κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    {S : List (G.variables ι).Point} {c : StateRing × List (G.variables ι).Point}
    (hc : c ∈ liftKernel G κ S) :
    ∃ S' : List ((G.boundaryData G.eta).variables ι).Point,
      S'.map (boundaryInclusion G G.eta) = S ∧
      ∃ c' ∈ κ S', c = (c'.1, c'.2.map (boundaryInclusion G G.eta)) := by
  have hno : ∀ x ∈ S, CompositeIndex.block? x.1 ≠ none := fun x hx hb => by
    rw [liftKernel_eq_nil_of_mem κ ⟨x, hx, hb⟩] at hc
    exact List.not_mem_nil hc
  obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S hno
  rw [liftKernel_map_inclusion] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact ⟨S', rfl, c', hc', rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An extended field gives constants or composite fields. -/
theorem isWordKernel_liftKernel
    {κ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    (hκ : IsWordKernel (G.boundaryData G.eta) κ) : IsWordKernel G (liftKernel G κ) := by
  intro S c hc
  obtain ⟨S', -, c', hc', rfl⟩ := exists_of_mem_liftKernel hc
  rcases hκ S' c' hc' with h | ⟨inA, J, q, α, h⟩
  · exact .inl (by simp [h])
  · exact .inr ⟨inA, J, q, α, by simp only [h, List.map_cons, List.map_nil]; rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An extended field has degree zero when the field has it. -/
theorem isEvenKernel_liftKernel
    {τ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point)}
    (hτ : ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsEvenKernel τ g)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    IsEvenKernel (liftKernel G τ) f := by
  have hlist : ∀ S : List ((G.boundaryData G.eta).variables ι).Point,
      (G.variables ι).listDegree (S.map (boundaryInclusion G G.eta)) =
        ((G.boundaryData G.eta).variables ι).listDegree S := fun S => by
    simp [GradedSpace.listDegree, Function.comp_def, (degree_boundaryInclusion G _).1]
  intro S c hc
  obtain ⟨S', rfl, c', hc', rfl⟩ := exists_of_mem_liftKernel hc
  refine ⟨by simpa using (hτ 0 (Submodule.zero_mem _) S' c' hc').1, ?_⟩
  by_cases hd : ((G.boundaryData G.eta).variables ι).listDegree c'.2 =
      ((G.boundaryData G.eta).variables ι).listDegree S'
  · exact .inl (by rw [hlist, hlist]; exact hd)
  refine .inr fun pre post => ?_
  have hins : ∀ (p : List (G.variables ι).Point),
      ∀ F ∈ formalFunctionals (G.variables ι) StateRing,
        (fun m => F (p ++ m)) ∈ formalFunctionals (G.variables ι) StateRing := by
    intro p
    induction p with
    | nil => exact fun F hF => hF
    | cons x p ih => exact fun F hF => ih _ (insertion_mem hF x)
  have hg := mem_formalFunctionals_inclusion_append G (hins pre f hf) post
  simpa using ((hτ _ hg S' c' hc').2.resolve_left hd) [] []

variable (G) (hA : IsClopen G.aPart) (V : Interaction n M ι) [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)

/-- **The kernel of `Ω' + Ω τ - τ Ω`** up to the order `K`. -/
def commutatorValue
    (κ' τ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point))
    (U : List (G.variables ι).Point) (g : List (G.variables ι).Point → StateRing) : StateRing :=
  listKernelValue (κ' U) g +
    constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      (derivation (boundaryMap G hA) (fun S => listKernelValue (τ S) g) U -
        listKernelValue (τ U)
          (singleValue fun y => (((boundaryMap G hA).apply y).map fun z => g [z]).sum)) +
    (nestedPairValue (operatorKernel V G oN K) τ U g -
      nestedPairValue τ (operatorKernel V G oN K) U g)

variable {κ' τ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω' + Ω τ - τ Ω` is the sum over divisions of its kernel.** -/
theorem collapseField_add_commutator_eq_splitSum (hn : n ≠ 0)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (hτ : IsEvenKernel τ f)
    (l : List (G.variables ι).Point) :
    collapseField κ' f l + truncatedOperator G V hA oN K (collapseField τ f) l -
        collapseField τ (truncatedOperator G V hA oN K f) l =
      splitSum (fun U T => commutatorValue G hA V oN K κ' τ U fun m => f (m ++ T)) l := by
  set κ := operatorKernel V G oN K
  set D := boundaryMap (ι := ι) G hA
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  have hκ : IsOddKernel κ f := isOddKernel_operatorKernel V G hn oN K hf
  have h₁ := collapseField_comp (fun S e he => (hκ S e he).1) τ f l
  have h₂ := collapseField_comp (fun S e he => (hτ S e he).1) κ f l
  have h₃ := tripleSum_disjointValue_comm hf hκ hτ l
  have h₄ := derivation_collapseField_of_even D hτ l
  have hsub : ∀ Φ Ψ : List (G.variables ι).Point → List (G.variables ι).Point → StateRing,
      splitSum (fun U T => Φ U T - Ψ U T) l = splitSum Φ l - splitSum Ψ l := fun Φ Ψ =>
    eq_sub_of_add_eq (by rw [← splitSum_add]; simp)
  have hC : collapseField κ' f l =
      splitSum (fun U T => listKernelValue (κ' U) fun m => f (m ++ T)) l := rfl
  simp only [commutatorValue, splitSum_add, hsub, splitSum_const_mul]
  simp only [truncatedOperator, collapseField_add, collapseField_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, List.singleton_append]
  linear_combination hC + h₁ - h₂ + h₃ + c * h₄

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel does not see residual fields.** -/
theorem commutatorValue_inclusion [Fintype ι]
    (κ' τ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    (U : List ((G.boundaryData G.eta).variables ι).Point)
    (F : List (G.variables ι).Point → StateRing) :
    commutatorValue G hA V oN K (liftKernel G κ') (liftKernel G τ)
        (U.map (boundaryInclusion G G.eta)) F =
      commutatorValue (G.boundaryData G.eta) hA V oN K κ' τ U
        fun m => F (m.map (boundaryInclusion G G.eta)) := by
  have hdeg : ∀ x : ((G.boundaryData G.eta).variables ι).Point,
      (G.variables ι).degree (boundaryInclusion G G.eta x).1 =
        ((G.boundaryData G.eta).variables ι).degree x.1 :=
    fun x => (degree_boundaryInclusion G x).1
  simp only [commutatorValue, nestedPairValue]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (listKernelValue_liftKernel κ' U F)
    (congrArg (_ * ·) (congrArg₂ (· - ·) ?_ ?_))) (congrArg₂ (· - ·) ?_ ?_)
  · rw [derivation_map (boundaryMap G hA) (boundaryMap (G.boundaryData G.eta) hA) _ hdeg
      (apply_boundaryMap_inclusion G hA)]
    exact congrArg (fun f => derivation (boundaryMap (G.boundaryData G.eta) hA) f U)
      (funext fun S => listKernelValue_liftKernel τ S F)
  · rw [listKernelValue_liftKernel]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · simp only [List.map_cons, List.map_nil, singleValue]
      rw [apply_boundaryMap_inclusion, List.map_map]
      rfl
    · rfl
  · rw [splitSum_map _ hdeg]
    refine splitSum_congr fun S T _ => ?_
    rw [listKernelValue_operatorKernel_inclusion]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · simp only [List.map_cons, List.map_nil, singleValue]
      rw [← listKernelValue_liftKernel τ (y :: T) F, List.map_cons]
    · rfl
  · rw [splitSum_map _ hdeg]
    refine splitSum_congr fun S T _ => ?_
    rw [listKernelValue_liftKernel]
    refine listKernelValue_congr fun c _ => ?_
    obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
    · rfl
    · simp only [List.map_cons, List.map_nil, singleValue]
      rw [← listKernelValue_operatorKernel_inclusion G (y :: T) oN K F, List.map_cons]
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel vanishes on lists with a residual coordinate.** -/
theorem commutatorValue_eq_zero_of_mem
    (κ' τ : List ((G.boundaryData G.eta).variables ι).Point →
      List (StateRing × List ((G.boundaryData G.eta).variables ι).Point))
    {U : List (G.variables ι).Point} (hU : ∃ x ∈ U, CompositeIndex.block? x.1 = none)
    (g : List (G.variables ι).Point → StateRing) :
    commutatorValue G hA V oN K (liftKernel G κ') (liftKernel G τ) U g = 0 := by
  have hL : ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 = none →
      (boundaryMap G hA).apply x = [] := by
    rintro ⟨_ | c, α⟩ hb
    · rfl
    · cases hb
  have hnest : ∀ κ₁ κ₂ : List (G.variables ι).Point →
      List (StateRing × List (G.variables ι).Point),
      (∀ S, (∃ x ∈ S, CompositeIndex.block? x.1 = none) → κ₁ S = []) →
      (∀ S, (∃ x ∈ S, CompositeIndex.block? x.1 = none) → κ₂ S = []) →
      nestedPairValue κ₁ κ₂ U g = 0 := by
    intro κ₁ κ₂ h₁ h₂
    refine splitSum_eq_zero_of_mem (fun S T ⟨x, hx, hb⟩ => ?_) hU
    rcases List.mem_append.1 hx with hx | hx
    · rw [h₁ S ⟨x, hx, hb⟩]
      rfl
    · refine listKernelValue_eq_zero _ fun c _ => ?_
      obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := c
      · rfl
      · show listKernelValue _ _ = 0
        rw [h₂ _ ⟨x, List.mem_cons_of_mem _ hx, hb⟩]
        rfl
      · rfl
  have hop : ∀ S, (∃ x ∈ S, CompositeIndex.block? x.1 = none) →
      operatorKernel V G oN K S = [] := fun S hS => operatorKernel_eq_nil_of_mem V G oN K hS
  have hd : derivation (boundaryMap G hA)
      (fun S => listKernelValue (liftKernel G τ S) g) U = 0 :=
    derivation_eq_zero_of_mem _ hL
      (fun m hm => by rw [liftKernel_eq_nil_of_mem τ hm]; rfl) hU
  simp [commutatorValue, hd, hnest _ _ hop (fun S => liftKernel_eq_nil_of_mem τ),
    hnest _ _ (fun S => liftKernel_eq_nil_of_mem τ) hop, liftKernel_eq_nil_of_mem κ' hU,
    liftKernel_eq_nil_of_mem τ hU]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel is a combination of constants and composite fields.** -/
theorem exists_combination_commutatorValue (hκ' : IsWordKernel G κ') (hτ : IsWordKernel G τ)
    (U : List (G.variables ι).Point) :
    ∃ p : List (StateRing × List (G.variables ι).Point),
      (∀ e ∈ p, e.2 = [] ∨ ∃ inA J q α, e.2 = [wordPoint inA J q α]) ∧
      ∀ g, commutatorValue G hA V oN K κ' τ U g = listKernelValue p g := by
  let P : List (G.variables ι).Point → Prop :=
    fun m => m = [] ∨ ∃ inA J q α, m = [wordPoint inA J q α]
  have hzero : IsCombination P fun _ => (0 : StateRing) := ⟨[], by simp, fun g => by simp⟩
  have hκ : IsWordKernel G (operatorKernel V G oN K) := fun S c hc =>
    shape_of_mem_operatorKernel V G oN K hc
  have hsub : ∀ {Φ Ψ : (List (G.variables ι).Point → StateRing) → StateRing},
      IsCombination P Φ → IsCombination P Ψ → IsCombination P fun g => Φ g - Ψ g :=
    fun {Φ Ψ} hΦ hΨ => by
      simpa [sub_eq_add_neg] using hΦ.add (hΨ.const_mul (-1))
  have hnest : ∀ κ₁ κ₂, IsWordKernel G κ₁ → IsWordKernel G κ₂ →
      IsCombination P fun g => nestedPairValue κ₁ κ₂ U g := by
    intro κ₁ κ₂ h₁ h₂
    simp only [nestedPairValue, splitSum]
    refine IsCombination.list_sum _ fun t _ =>
      (IsCombination.listKernelValue _ fun c hc => ?_).const_mul t.2.2
    rcases h₁ _ c hc with h | ⟨inA, J, q, α, h⟩ <;> simp only [h, singleValue]
    · exact hzero
    · exact ⟨_, h₂ _, fun g => rfl⟩
  show IsCombination P fun g => commutatorValue G hA V oN K κ' τ U g
  simp only [commutatorValue]
  refine ((IsCombination.add ⟨κ' U, hκ' U, fun g => rfl⟩
    ((hsub (isCombination_derivation (P := P) (boundaryMap G hA) τ hτ U)
      (IsCombination.listKernelValue _ fun c hc => ?_)).const_mul _))).add
    (hsub (hnest _ _ hκ hτ) (hnest _ _ hτ hκ))
  rcases hτ _ c hc with h | ⟨inA, J, q, α, h⟩ <;> simp only [h, singleValue]
  · exact hzero
  · refine IsCombination.list_sum _ fun z hz => ⟨[(1, [z])], fun e he => ?_, fun g => ?_⟩
    · obtain rfl := List.mem_singleton.1 he
      obtain rfl := List.mem_singleton.1 (show z ∈ [_] from hz)
      exact .inr ⟨_, _, _, _, rfl⟩
    · simp [BVBFV.listKernelValue]

end QuantisationTheory.BVBFV
