/-
The chain complex of an infinite orbifold group.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.PermutationModule
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The chain complex of an orbifold group

A group presented like the group of a two-dimensional orbifold has generators, some of finite
order, the cones, and one further relator, which passes twice over each free generator and once
over each cone. Its Cayley complex, with the cells about each coset of a cone collapsed to one
face, has an edge for each generator at each element and a face for each element and each coset
of a cone. It is exact at the edges by the universal property, and the boundary of the faces is
injective when the group is infinite, as the support of a cycle of faces passes from each face to
its neighbours.

## Main definitions

* `sides`: the edges along a word, each with its initial vertex.
* `IsOrbifoldSystem`: the hypotheses on generators, cones and relator.
* `edgeBoundary`, `faceBoundary`: the two boundary maps.

## Main results

* `IsOrbifoldSystem.exists_faceBoundary_eq`, `IsOrbifoldSystem.exists_edgeBoundary_eq`: exactness.
* `IsOrbifoldSystem.faceBoundary_injective`: injectivity for an infinite group.
-/

open Finset MulOpposite

namespace NormalSurfaces.SeifertClass

universe u

variable {Q : Type u} [Group Q] {n r : ℕ}

/-- The element of a letter: a generator or its inverse. -/
def letterValue {H : Type*} [Group H] (f : Fin n → H) (l : Fin n × Bool) : H :=
  if l.2 then f l.1 else (f l.1)⁻¹

/-- The product of a word. -/
def wordValue {H : Type*} [Group H] (f : Fin n → H) (L : List (Fin n × Bool)) : H :=
  (L.map (letterValue f)).prod

/-- The edges along a word from the identity: initial vertex, generator and direction. -/
def sides (gen : Fin n → Q) : List (Fin n × Bool) → List (Q × Fin n × Bool)
  | [] => []
  | l :: L => (if l.2 then 1 else (gen l.1)⁻¹, l) ::
      (sides gen L).map fun e => (letterValue gen l * e.1, e.2)

/-- Generators of a group, some of them cones of finite order, with a relator that passes twice
over each other generator and once over each cone, present the group, and its neighbouring faces
join all of it. -/
structure IsOrbifoldSystem (gen : Fin n → Q) (cone : Fin r → Fin n) (L : List (Fin n × Bool)) :
    Prop where
  cone_injective : Function.Injective cone
  closure_eq : Subgroup.closure (Set.range gen) = ⊤
  word_eq : wordValue gen L = 1
  isOfFinOrder : ∀ i, IsOfFinOrder (gen (cone i))
  universal : ∀ {H : Type u} [Group H] (f : Fin n → H), wordValue f L = 1 →
    (∀ i, f (cone i) ^ orderOf (gen (cone i)) = 1) → ∃ φ : Q →* H, ∀ j, φ (gen j) = f j
  free_sides : ∀ j, j ∉ Set.range cone →
    ∃ e e', (sides gen L).filter (fun s => s.2.1 = j) = [e, e']
  cone_side : ∀ i, ∃ e, (sides gen L).filter (fun s => s.2.1 = cone i) = [e]
  pairing : Subgroup.closure {x : Q | (∃ j e e', j ∉ Set.range cone ∧
      (sides gen L).filter (fun s => s.2.1 = j) = [e, e'] ∧ x = e.1 * e'.1⁻¹) ∨
    ∃ i e, (sides gen L).filter (fun s => s.2.1 = cone i) = [e] ∧
      x = e.1 * gen (cone i) * e.1⁻¹} = ⊤

/-- An edge: a generator at an element. -/
abbrev Edge (Q : Type u) (n : ℕ) : Type u := Σ _ : Fin n, Q

/-- A face: an element, for the relator, or a coset of a cone. -/
abbrev Face (gen : Fin n → Q) (cone : Fin r → Fin n) : Type u :=
  Q ⊕ Σ i : Fin r, Q ⧸ Subgroup.zpowers (gen (cone i))

variable (k : Type*) [CommRing k] (gen : Fin n → Q) (cone : Fin r → Fin n)
  (L : List (Fin n × Bool))

/-- The sign of a direction. -/
def signOf (b : Bool) : k := if b then 1 else -1

/-- The boundary of an edge: the end less the start. -/
noncomputable def edgeBoundary : (Edge Q n →₀ k) →ₗ[k] (Q →₀ k) :=
  Finsupp.linearCombination k fun e => Finsupp.single (e.2 * gen e.1) 1 - Finsupp.single e.2 1

/-- The edges along the relator from an element, with signs. -/
noncomputable def relatorChain (q : Q) (s : List (Q × Fin n × Bool)) : Edge Q n →₀ k :=
  (s.map fun e => Finsupp.single (⟨e.2.1, q * e.1⟩ : Edge Q n) (signOf k e.2.2)).sum

/-- The cycle of the edges of a cone from an element. -/
noncomputable def coneChain (i : Fin r) (q : Q) : Edge Q n →₀ k :=
  ∑ l ∈ range (orderOf (gen (cone i))),
    Finsupp.single (⟨cone i, q * gen (cone i) ^ l⟩ : Edge Q n) 1

/-- The boundary of a face. -/
noncomputable def faceBoundary : (Face gen cone →₀ k) →ₗ[k] (Edge Q n →₀ k) :=
  Finsupp.linearCombination k
    (Sum.elim (fun q => relatorChain k q (sides gen L)) fun F => coneChain k gen cone F.1 F.2.out)

variable {k gen cone L}

/-- The boundary of one edge. -/
theorem edgeBoundary_single (j : Fin n) (g : Q) :
    edgeBoundary k gen (Finsupp.single ⟨j, g⟩ 1) =
      Finsupp.single (g * gen j) 1 - Finsupp.single g 1 := by
  simp [edgeBoundary]

/-- The edges along a word join its ends. -/
theorem edgeBoundary_relatorChain (M : List (Fin n × Bool)) (q : Q) :
    edgeBoundary k gen (relatorChain k q (sides gen M)) =
      Finsupp.single (q * wordValue gen M) 1 - Finsupp.single q 1 := by
  induction M generalizing q with
  | nil => simp [relatorChain, sides, wordValue]
  | cons l M ih =>
    have hsplit : relatorChain k q (sides gen (l :: M)) =
        Finsupp.single (⟨l.1, q * if l.2 then 1 else (gen l.1)⁻¹⟩ : Edge Q n) (signOf k l.2) +
          relatorChain k (q * letterValue gen l) (sides gen M) := by
      simp [relatorChain, sides, Function.comp_def, mul_assoc]
    have hl : edgeBoundary k gen
        (Finsupp.single (⟨l.1, q * if l.2 then 1 else (gen l.1)⁻¹⟩ : Edge Q n) (signOf k l.2)) =
          Finsupp.single (q * letterValue gen l) 1 - Finsupp.single q 1 := by
      obtain ⟨j, b⟩ := l
      cases b <;> simp [edgeBoundary, signOf, letterValue, mul_assoc]
    rw [hsplit, map_add, hl, ih, show q * letterValue gen l * wordValue gen M =
      q * wordValue gen (l :: M) by simp [wordValue, mul_assoc]]
    abel

/-- The cycle of a cone starts anywhere in its coset. -/
theorem coneChain_mul_zpow (i : Fin r) (q : Q) (hfin : IsOfFinOrder (gen (cone i))) (m : ℕ) :
    coneChain k gen cone i (q * gen (cone i) ^ m) = coneChain k gen cone i q := by
  induction m with
  | zero => rw [pow_zero, mul_one]
  | succ m ih =>
    rw [← ih, pow_succ, ← mul_assoc]
    generalize q * gen (cone i) ^ m = q
    obtain ⟨N, hN⟩ : ∃ N, orderOf (gen (cone i)) = N + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hfin.orderOf_pos).symm⟩
    rw [coneChain, coneChain, hN, sum_range_succ,
      sum_range_succ' (fun l => Finsupp.single (⟨cone i, q * gen (cone i) ^ l⟩ : Edge Q n) (1 : k)),
      mul_assoc, ← pow_succ', ← hN, pow_orderOf_eq_one, pow_zero]
    simp only [mul_assoc, ← pow_succ']

/-- The boundary of a face of a cone. -/
theorem faceBoundary_single_inr (hfin : ∀ i, IsOfFinOrder (gen (cone i))) (i : Fin r) (q : Q) :
    faceBoundary k gen cone L (Finsupp.single (Sum.inr ⟨i, QuotientGroup.mk q⟩) 1) =
      coneChain k gen cone i q := by
  classical
  obtain ⟨⟨z, hz⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers (gen (cone i))) q
  rw [← (hfin i).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hz
  obtain ⟨m, rfl⟩ := hz
  simp only [faceBoundary, Finsupp.linearCombination_single, one_smul, Sum.elim_inr, hout]
  exact coneChain_mul_zpow i q (hfin i) m

/-- The boundary of a face of the relator. -/
theorem faceBoundary_single_inl (q : Q) :
    faceBoundary k gen cone L (Finsupp.single (Sum.inl q) 1) =
      relatorChain k q (sides gen L) := by
  simp [faceBoundary]

/-- The boundary of a face is closed. -/
theorem IsOrbifoldSystem.edgeBoundary_faceBoundary (h : IsOrbifoldSystem gen cone L)
    (c : Face gen cone →₀ k) : edgeBoundary k gen (faceBoundary k gen cone L c) = 0 := by
  suffices edgeBoundary k gen ∘ₗ faceBoundary k gen cone L = 0 from DFunLike.congr_fun this c
  refine Finsupp.lhom_ext fun F a => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  suffices (edgeBoundary k gen ∘ₗ faceBoundary k gen cone L) (Finsupp.single F 1) = 0 by
    rw [this, smul_zero]; simp
  rcases F with q | ⟨i, c⟩
  · rw [LinearMap.comp_apply, faceBoundary_single_inl, edgeBoundary_relatorChain, h.word_eq,
      mul_one, sub_self]
  · induction c using QuotientGroup.induction_on with
    | H q =>
      rw [LinearMap.comp_apply, faceBoundary_single_inr h.isOfFinOrder, coneChain, map_sum]
      simp only [edgeBoundary_single, mul_assoc, ← pow_succ]
      rw [sum_range_sub fun l => Finsupp.single (q * gen (cone i) ^ l) (1 : k),
        pow_orderOf_eq_one, pow_zero, sub_self]

/-- The boundary of edges commutes with the action. -/
theorem permute_edgeBoundary (g : Q) (y : Edge Q n →₀ k) :
    permute k g (edgeBoundary k gen y) = edgeBoundary k gen (permute k g y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single e a =>
    obtain ⟨j, q⟩ := e
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, edgeBoundary_single, permute_single, map_sub, smul_eq_mul]
    rw [show g • (⟨j, q⟩ : Edge Q n) = ⟨j, g * q⟩ from rfl, edgeBoundary_single, mul_assoc]

/-- The boundary of faces commutes with the action. -/
theorem IsOrbifoldSystem.permute_faceBoundary (h : IsOrbifoldSystem gen cone L) (g : Q)
    (c : Face gen cone →₀ k) :
    permute k g (faceBoundary k gen cone L c) = faceBoundary k gen cone L (permute k g c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single F a =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, permute_single]
    congr 1
    rcases F with q | ⟨i, c⟩
    · rw [show g • (Sum.inl q : Face gen cone) = Sum.inl (g * q) from rfl, faceBoundary_single_inl,
        faceBoundary_single_inl, relatorChain, relatorChain, map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [Function.comp_apply, permute_single]
      exact congrArg (fun x => Finsupp.single (⟨e.2.1, x⟩ : Edge Q n) _) (mul_assoc g q e.1).symm
    · induction c using QuotientGroup.induction_on with
      | H q =>
        rw [show g • (Sum.inr ⟨i, QuotientGroup.mk q⟩ : Face gen cone) =
          Sum.inr ⟨i, QuotientGroup.mk (g * q)⟩ from rfl, faceBoundary_single_inr h.isOfFinOrder,
          faceBoundary_single_inr h.isOfFinOrder, coneChain, coneChain, map_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [permute_single]
        exact congrArg (fun x => Finsupp.single (⟨cone i, x⟩ : Edge Q n) _)
          (mul_assoc g q _).symm

variable (k) in
/-- Every combination of elements is a boundary up to a multiple of the identity. -/
theorem IsOrbifoldSystem.exists_edgeBoundary_eq (h : IsOrbifoldSystem gen cone L) {z : Q →₀ k}
    (hz : z.sum (fun _ a => a) = 0) : ∃ y, edgeBoundary k gen y = z := by
  classical
  have hmem : ∀ g, Finsupp.single g (1 : k) - Finsupp.single 1 1 ∈
      LinearMap.range (edgeBoundary k gen) := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range gen) := h.closure_eq ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨Finsupp.single ⟨j, 1⟩ 1, by rw [edgeBoundary_single, one_mul]⟩
    | one => simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hy
      have : Finsupp.single (x * y) (1 : k) - Finsupp.single x 1 ∈
          LinearMap.range (edgeBoundary k gen) := by
        refine ⟨permute k x a, ?_⟩
        rw [← permute_edgeBoundary, ha, map_sub, permute_single, permute_single]
        simp [smul_eq_mul]
      simpa using add_mem this hx
    | inv x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨-permute k x⁻¹ a, ?_⟩
      rw [map_neg, ← permute_edgeBoundary, ha, map_sub, permute_single, permute_single]
      simp [smul_eq_mul]
  have hsum : z = ∑ g ∈ z.support, z g • (Finsupp.single g (1 : k) - Finsupp.single 1 1) := by
    simp only [smul_sub, Finsupp.smul_single_one, sum_sub_distrib, ← Finsupp.single_finsetSum]
    rw [show ∑ g ∈ z.support, z g = 0 from hz, Finsupp.single_zero, sub_zero]
    exact (Finsupp.sum_single z).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)

section Exact

variable (k gen cone L) in
/-- The edges modulo the boundaries of faces. -/
abbrev EdgeClasses : Type _ := (Edge Q n →₀ k) ⧸ LinearMap.range (faceBoundary k gen cone L)

/-- The step along a generator, recording the class of the edge passed. -/
noncomputable def stepPerm (j : Fin n) : Equiv.Perm (Q × EdgeClasses k gen cone L) where
  toFun p := (p.1 * gen j, p.2 + Submodule.Quotient.mk (Finsupp.single ⟨j, p.1⟩ 1))
  invFun p := (p.1 * (gen j)⁻¹,
    p.2 - Submodule.Quotient.mk (Finsupp.single ⟨j, p.1 * (gen j)⁻¹⟩ 1))
  left_inv p := by simp
  right_inv p := by simp

/-- The steps along a word record the classes of its edges. -/
theorem unop_wordValue_stepPerm (M : List (Fin n × Bool))
    (p : Q × EdgeClasses k gen cone L) :
    unop (wordValue (fun j => op (stepPerm j)) M) p =
      (p.1 * wordValue gen M, p.2 + Submodule.Quotient.mk (relatorChain k p.1 (sides gen M))) := by
  induction M generalizing p with
  | nil => simp [wordValue, relatorChain, sides]
  | cons l M ih =>
    have h1 : wordValue (fun j => op (stepPerm (k := k) (gen := gen) (cone := cone) (L := L) j))
        (l :: M) = letterValue (fun j => op (stepPerm j)) l *
          wordValue (fun j => op (stepPerm j)) M := by simp [wordValue]
    have h2 : unop (letterValue (fun j => op (stepPerm j)) l) p = (p.1 * letterValue gen l, p.2 +
        Submodule.Quotient.mk (Finsupp.single
          (⟨l.1, p.1 * if l.2 then 1 else (gen l.1)⁻¹⟩ : Edge Q n) (signOf k l.2))) := by
      obtain ⟨j, b⟩ := l
      cases b
      · simp [letterValue, signOf, stepPerm, sub_eq_add_neg]
      · simp [letterValue, signOf, stepPerm]
    rw [h1, MulOpposite.unop_mul, Equiv.Perm.mul_apply, h2, ih]
    refine Prod.ext (by simp [wordValue, mul_assoc]) ?_
    simp only [relatorChain, sides, List.map_cons, List.sum_cons, List.map_map,
      Submodule.Quotient.mk_add, Function.comp_def, mul_assoc]
    abel

/-- The powers of a step record a part of the cycle. -/
theorem stepPerm_pow_apply (j : Fin n) (m : ℕ) (p : Q × EdgeClasses k gen cone L) :
    (stepPerm j ^ m) p = (p.1 * gen j ^ m, p.2 + Submodule.Quotient.mk
      (∑ l ∈ range m, Finsupp.single (⟨j, p.1 * gen j ^ l⟩ : Edge Q n) (1 : k))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [stepPerm, sum_range_succ, pow_succ, mul_assoc, add_assoc]

/-- **A closed combination of edges bounds faces.** -/
theorem IsOrbifoldSystem.exists_faceBoundary_eq {k : Type} [CommRing k]
    (h : IsOrbifoldSystem gen cone L) {y : Edge Q n →₀ k} (hy : edgeBoundary k gen y = 0) :
    ∃ c, faceBoundary k gen cone L c = y := by
  let f : Fin n → (Equiv.Perm (Q × EdgeClasses k gen cone L))ᵐᵒᵖ := fun j => op (stepPerm j)
  obtain ⟨φ, hφ⟩ := h.universal f (unop_injective (Equiv.ext fun p => by
      rw [unop_wordValue_stepPerm, h.word_eq, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2
          ⟨Finsupp.single (Sum.inl p.1) 1, faceBoundary_single_inl p.1⟩), add_zero]
      rfl))
    fun i => unop_injective (Equiv.ext fun p => by
      rw [unop_pow, show unop (f (cone i)) = stepPerm (cone i) from rfl, stepPerm_pow_apply,
        pow_orderOf_eq_one, mul_one,
        (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2
          ⟨Finsupp.single (Sum.inr ⟨i, ↑p.1⟩) 1,
            faceBoundary_single_inr h.isOfFinOrder i p.1⟩), add_zero]
      rfl)
  have hfst : ∀ g (p : Q × EdgeClasses k gen cone L), (unop (φ g) p).1 = p.1 * g := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range gen) := h.closure_eq ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro p
      rw [hφ]
      rfl
    | one => simp
    | mul x y _ _ hx hy =>
      intro p
      rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]
    | inv x _ hx =>
      intro p
      have := hx (unop (φ x⁻¹) p)
      rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel,
        map_one] at this
      simp only [unop_one, Equiv.Perm.one_apply] at this
      exact eq_mul_inv_of_mul_eq this.symm
  let D : Q → EdgeClasses k gen cone L := fun g => (unop (φ g) (1, 0)).2
  have hD : ∀ g j, D (g * gen j) - D g = Submodule.Quotient.mk (Finsupp.single ⟨j, g⟩ 1) := by
    intro g j
    simp only [D, map_mul, hφ, f, MulOpposite.unop_mul, Equiv.Perm.mul_apply, unop_op]
    show (_ + _) - _ = _
    rw [hfst, one_mul, add_sub_cancel_left]
  have key : ∀ z, Submodule.Quotient.mk z =
      Finsupp.linearCombination k D (edgeBoundary k gen z) := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [Submodule.Quotient.mk_add, hx, hy, map_add]
    | single e a =>
      obtain ⟨j, g⟩ := e
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul,
        edgeBoundary_single, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, hD]
  exact (Submodule.Quotient.mk_eq_zero _).1 (by rw [key, hy, map_zero])

end Exact

/-- The coefficient of a boundary at an edge. -/
theorem IsOrbifoldSystem.faceBoundary_apply (h : IsOrbifoldSystem gen cone L)
    (c : Face gen cone →₀ k) (j : Fin n) (g : Q) :
    faceBoundary k gen cone L c ⟨j, g⟩ =
      (((sides gen L).filter fun s => s.2.1 = j).map fun s =>
          signOf k s.2.2 * c (Sum.inl (g * s.1⁻¹))).sum +
        ∑ i with cone i = j, c (Sum.inr ⟨i, QuotientGroup.mk g⟩) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, mul_add, List.sum_map_add, sum_add_distrib]
    abel
  | single F a =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rcases F with q | ⟨i₀, c⟩
    · rw [faceBoundary_single_inl, relatorChain]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, reduceCtorEq,
        if_false, sum_const_zero, add_zero]
      induction sides gen L with
      | nil => simp
      | cons s S ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, mul_add, ih, List.filter_cons]
        by_cases hs : s.2.1 = j
        · subst hs
          simp only [decide_true, if_true, List.map_cons, List.sum_cons, Finsupp.single_apply,
            Sigma.mk.inj_iff, heq_eq_eq, true_and, Sum.inl.injEq, eq_mul_inv_iff_mul_eq]
          congr 1
          split_ifs <;> ring
        · simp [hs]
    · induction c using QuotientGroup.induction_on with
      | H q =>
        rw [faceBoundary_single_inr h.isOfFinOrder, coneChain]
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, reduceCtorEq,
          if_false, mul_zero, List.map_const', List.sum_replicate, smul_zero, zero_add,
          Sum.inr.injEq, Finsupp.finsetSum_apply]
        by_cases hij : cone i₀ = j
        swap
        · rw [sum_eq_zero fun l _ => ?_, sum_eq_zero fun i hi => ?_, mul_zero]
          · refine if_neg fun e => hij ?_
            exact (congrArg (cone ∘ Sigma.fst) e).trans (mem_filter.1 hi).2
          · exact if_neg fun e => hij (congrArg Sigma.fst e)
        subst hij
        rw [show ({i | cone i = cone i₀} : Finset (Fin r)) = {i₀} by
          ext i; simp [h.cone_injective.eq_iff], sum_singleton]
        by_cases hg : (QuotientGroup.mk q : Q ⧸ Subgroup.zpowers (gen (cone i₀))) =
            QuotientGroup.mk g
        · rw [if_pos (by rw [hg])]
          have hz := QuotientGroup.eq.1 hg
          rw [← (h.isOfFinOrder i₀).mem_powers_iff_mem_zpowers,
            (h.isOfFinOrder i₀).mem_powers_iff_mem_range_orderOf] at hz
          obtain ⟨l, hl, hl'⟩ := mem_image.1 hz
          rw [sum_eq_single_of_mem l hl fun m hm hne => ?_,
            if_pos (by rw [hl', mul_inv_cancel_left]),
            mul_one]
          refine if_neg fun e => hne ?_
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
          refine pow_injOn_Iio_orderOf (mem_range.1 hm) (mem_range.1 hl) ?_
          exact mul_left_cancel (e.trans (by simp only [hl', mul_inv_cancel_left]))
        · rw [if_neg (fun e => hg (by simpa using e)), sum_eq_zero fun l _ => ?_, mul_zero]
          refine if_neg fun e => hg ?_
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
          rw [← e, QuotientGroup.eq, inv_mul_cancel_left]
          exact Subgroup.npow_mem_zpowers _ _

/-- **The boundary of faces is injective in an infinite group.** -/
theorem IsOrbifoldSystem.faceBoundary_injective [Infinite Q] (h : IsOrbifoldSystem gen cone L) :
    Function.Injective (faceBoundary k gen cone L) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have hunit : ∀ b (x : k), signOf k b * x = 0 → x = 0 := fun b x hx => by
    cases b <;> simpa [signOf] using hx
  have hcone : ∀ i e, (sides gen L).filter (fun s => s.2.1 = cone i) = [e] → ∀ g,
      signOf k e.2.2 * c (Sum.inl (g * e.1⁻¹)) + c (Sum.inr ⟨i, ↑g⟩) = 0 := fun i e he g => by
    have := h.faceBoundary_apply c (cone i) g
    rw [hc, he, show ({i' | cone i' = cone i} : Finset (Fin r)) = {i} by
      ext i'; simp [h.cone_injective.eq_iff], sum_singleton] at this
    simpa using this.symm
  let keeps : Subgroup Q :=
    { carrier := {x | ∀ q, c (Sum.inl q) = 0 ↔ c (Sum.inl (q * x)) = 0}
      one_mem' := fun q => by simp
      mul_mem' := fun {x y} hx hy q => (hx q).trans (by simpa [mul_assoc] using hy (q * x))
      inv_mem' := fun {x} hx q => by simpa using (hx (q * x⁻¹)).symm }
  have htop : keeps = ⊤ := by
    refine top_le_iff.1 (h.pairing.symm.le.trans ((Subgroup.closure_le _).2 ?_))
    rintro x (⟨j, e, e', hj, he, rfl⟩ | ⟨i, e, he, rfl⟩) q
    · have := h.faceBoundary_apply c j (q * e.1)
      rw [hc, he, sum_eq_zero fun i hi => absurd ⟨i, (mem_filter.1 hi).2⟩ hj] at this
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      rw [mul_inv_cancel_right, mul_assoc q e.1] at this
      constructor <;> intro hz
      · exact hunit e'.2.2 _ (by rw [hz, mul_zero, zero_add] at this; exact this.symm)
      · exact hunit e.2.2 _ (by rw [hz, mul_zero, add_zero] at this; exact this.symm)
    · have h₁ := hcone i e he (q * e.1)
      have h₂ := hcone i e he (q * e.1 * gen (cone i))
      rw [show (QuotientGroup.mk (q * e.1 * gen (cone i)) :
          Q ⧸ Subgroup.zpowers (gen (cone i))) = QuotientGroup.mk (q * e.1) from
        QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers _)] at h₂
      rw [mul_inv_cancel_right] at h₁
      have heq := add_right_cancel (h₁.trans h₂.symm)
      simp only [mul_assoc] at heq ⊢
      constructor <;> intro hz
      · exact hunit e.2.2 _ (heq.symm.trans (by rw [hz, mul_zero]))
      · exact hunit e.2.2 _ (heq.trans (by rw [hz, mul_zero]))
  have hinl : ∀ q, c (Sum.inl q) = 0 := fun q => by
    by_contra hq
    have hall : ∀ x, Sum.inl x ∈ c.support := fun x => by
      rw [Finsupp.mem_support_iff]
      intro hx
      exact hq (((htop ▸ Subgroup.mem_top (q⁻¹ * x) : q⁻¹ * x ∈ keeps) q).2
        (by rwa [mul_inv_cancel_left]))
    exact Set.infinite_range_of_injective Sum.inl_injective
      (c.support.finite_toSet.subset (Set.range_subset_iff.2 hall))
  ext (q | ⟨i, x⟩)
  · exact hinl q
  · induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨e, he⟩ := h.cone_side i
      have := hcone i e he g
      rwa [hinl, mul_zero, zero_add] at this

end NormalSurfaces.SeifertClass
