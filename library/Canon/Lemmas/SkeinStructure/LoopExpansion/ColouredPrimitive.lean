/-
Group-like series of diagrams with plain colours are exponentials of connected ones.
-/
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.KeepConnected
import Canon.Lemmas.Jacobi.OneLoop.Components
import Canon.Lemmas.Jacobi.SplitMap
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Group-like series of diagrams with plain colours

When every site is a plain colour, the sum of the products of the two parts over the splittings
of a diagram is the diagram times the number of its splittings. This is multiplicative, and an
element that it doubles is a combination of connected diagrams. A series that it squares is
therefore the exponential of a series of connected diagrams, namely of its connected part.
This is the argument of `Jacobi.OpenSpace` for any number of colours; on one colour the two
notions are those of the library (`connectedSpan_unit`, `splitDouble_unit`).

## Main results

* `SkeinStructure.LoopExpansion.ColouredPrimitive.mem_connectedSpan_of_splitDouble`: the doubled
  elements are connected.
* `SkeinStructure.LoopExpansion.ColouredPrimitive.component_log_mem_connectedSpan`: the logarithm
  of a series that the splittings square is connected.
* `SkeinStructure.LoopExpansion.ColouredPrimitive.component_log_eq_keepConnected`: it is the
  connected part of the series.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion.ColouredPrimitive

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- No site carries link relations. -/
theorem ne_circledAsterisk (s : S) : κ s ≠ SiteKind.circledAsterisk := by
  rcases hκ.out s with h | h <;> rw [h] <;> exact fun e => by cases e

/-- The two parts of a splitting stack to the diagram. -/
theorem of_part_mul_of_part (hast : ∀ s, κ s = SiteKind.asterisk) (D : TangleDiagram S)
    {c : D.V ⊕ D.L → Fin 2} (hc : D.IsNodeColoring c) :
    of k κ (D.part c hc 0) * of k κ (D.part c hc 1) = of k κ D := by
  rw [of_mul_of]
  let join : ∀ (α : Type) (d : α → Fin 2), {a // d a = 0} ⊕ {a // d a = 1} ≃ α := fun α d =>
    Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
      ⟨fun x y h => by
        rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
          obtain rfl : a = b := h <;>
          first | rfl | exact absurd (ha.symm.trans hb) (by decide),
      fun a => by
        rcases (by omega : d a = 0 ∨ d a = 1) with h | h
        · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩⟩
  refine (of_iso (D := (D.part c hc 0).stack (D.part c hc 1)) (E := D)
    (Iso.of_pair (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
      (fun x => ?_) fun t => ?_)).symm
  · obtain ⟨z | z, rfl⟩ := (Diagram.sumEquiv (D.part c hc 0).V (D.part c hc 1).V
      (D.part c hc 0).L (D.part c hc 1).L).surjective x
    · have key : ∀ y : HalfEdge (D.part c hc 0).V (D.part c hc 0).L,
          halfEdgeEquiv (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv _ (D.part c hc 1).V _ (D.part c hc 1).L (Sum.inl y)) =
            D.partIncl (fun a => c a = 0) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 0) z).symm.trans ((key _).symm.trans
          (congrArg _ (Diagram.sum_pair_inl (D.part c hc 0).graph (D.part c hc 1).graph z).symm)))
    · have key : ∀ y : HalfEdge (D.part c hc 1).V (D.part c hc 1).L,
          halfEdgeEquiv (join D.V fun v => c (Sum.inl v)) (join D.L fun l => c (Sum.inr l))
            (Diagram.sumEquiv (D.part c hc 0).V _ (D.part c hc 0).L _ (Sum.inr y)) =
            D.partIncl (fun a => c a = 1) y := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg D.graph.pair (key z)).trans
        ((D.partIncl_restrictGraph_pair _ (hc.isPart 1) z).symm.trans ((key _).symm.trans
          (congrArg _ (Diagram.sum_pair_inr (D.part c hc 0).graph (D.part c hc 1).graph z).symm)))
  · rw [hast]
    refine (List.perm_ext_iff_of_nodup (D.legs_nodup t)
      ((((D.part c hc 0).stack (D.part c hc 1)).legs_nodup t).map
        (join D.L fun l => c (Sum.inr l)).injective)).mpr fun l => ?_
    constructor
    · intro hl
      rcases (by omega : c (Sum.inr l) = 0 ∨ c (Sum.inr l) = 1) with h | h
      · exact List.mem_map.mpr ⟨Sum.inl ⟨l, h⟩, List.mem_append_left _
          (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨l, hl, dif_pos h⟩)), rfl⟩
      · exact List.mem_map.mpr ⟨Sum.inr ⟨l, h⟩, List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨l, hl, dif_pos h⟩)), rfl⟩
    · intro hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx <;>
        obtain ⟨a, ha, hay⟩ := List.mem_filterMap.mp hy <;>
        split_ifs at hay with h <;> cases hay <;> exact ha

variable (k κ) in
/-- The sum over the splittings of the products of the two parts. -/
def splitDouble : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  splitMap ne_circledAsterisk (LinearMap.mul k (TangleSpace k κ))

/-- The value on a diagram. -/
theorem splitDouble_of (hast : ∀ s, κ s = SiteKind.asterisk) (D : TangleDiagram S) :
    splitDouble k κ (of k κ D) = (D.colourCount : k) • of k κ D := by
  classical
  rw [splitDouble, splitMap_of, splitSum, colourCount, Nat.cast_smul_eq_nsmul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  · rw [dif_pos hc, if_pos hc, LinearMap.mul_apply']
    exact of_part_mul_of_part hast D hc
  · rw [dif_neg hc, if_neg hc]

omit hκ in
/-- The splittings of a stack are the pairs of splittings. -/
theorem colourCount_stack (D E : TangleDiagram S) :
    (D.stack E).colourCount = D.colourCount * E.colourCount := by
  rw [colourCount, colourCount, colourCount, ← Finset.card_product]
  refine Finset.card_equiv (stackColourings D.V E.V D.L E.L (Fin 2)) fun C => ?_
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact isNodeColoring_stack_iff D E C

omit hκ in
/-- The empty diagram has one splitting. -/
theorem colourCount_empty : (TangleDiagram.empty S).colourCount = 1 := by
  have : IsEmpty ((TangleDiagram.empty S).V ⊕ (TangleDiagram.empty S).L) :=
    ⟨fun a => a.elim (fun v => v.elim) fun l => l.elim⟩
  have h : ∀ c : (TangleDiagram.empty S).V ⊕ (TangleDiagram.empty S).L → Fin 2,
      (TangleDiagram.empty S).IsNodeColoring c := fun c x => this.elim (Diagram.vertexOf x)
  rw [colourCount, Finset.filter_true_of_mem fun c _ => h c, Finset.card_univ,
    Fintype.card_unique]

variable (k) in
/-- The sum over the splittings as a map of algebras. -/
def splitDoubleHom (hast : ∀ s, κ s = SiteKind.asterisk) :
    TangleSpace k κ →ₐ[k] TangleSpace k κ :=
  AlgHom.ofLinearMap (splitDouble k κ)
    (by rw [stack_one_def, splitDouble_of hast, colourCount_empty, Nat.cast_one, one_smul])
    fun a b => by
      induction a using TangleSpace.induction_on with
      | h0 => simp
      | hof D =>
        induction b using TangleSpace.induction_on with
        | h0 => simp
        | hof E =>
          rw [of_mul_of, splitDouble_of hast, splitDouble_of hast, splitDouble_of hast,
            colourCount_stack, Nat.cast_mul, smul_mul_smul_comm, of_mul_of]
        | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
        | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
      | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
      | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

variable (k κ) in
/-- The connected diagrams of one degree span this submodule; on one asterisk
this is `Jacobi.OpenSpace.connectedSpan`. -/
def connectedSpan (d : ℕ) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.graph.Connected ∧ D.degree = d ∧ x = of k κ D}

omit hκ in
/-- On one colour these are the connected open diagrams. -/
theorem connectedSpan_unit {k : Type*} [Field k] [Invertible (2 : k)]
    [Fact (∀ _ : Unit, SiteKind.asterisk = SiteKind.interval ∨
      SiteKind.asterisk = SiteKind.asterisk)] (d : ℕ) :
    connectedSpan k (fun _ : Unit => SiteKind.asterisk) d = OpenSpace.connectedSpan k d :=
  rfl

omit hκ in
/-- On one colour the sum over the splittings is the doubling of open diagrams. -/
theorem splitDouble_unit {k : Type*} [Field k] [CharZero k] [Invertible (2 : k)]
    [Fact (∀ _ : Unit, SiteKind.asterisk = SiteKind.interval ∨
      SiteKind.asterisk = SiteKind.asterisk)] :
    splitDouble k (fun _ : Unit => SiteKind.asterisk) = OpenSpace.doubling := by
  refine LinearMap.ext fun x => ?_
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [splitDouble_of (fun _ => rfl), OpenSpace.doubling_of]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, hx]

/-- The connected part of a combination of connected diagrams is the combination. -/
theorem keepConnected_of_mem {d : ℕ} {x : TangleSpace k κ} (hx : x ∈ connectedSpan k κ d) :
    keepConnected k κ x = x := by
  classical
  refine LinearMap.eqOn_span (f := keepConnected k κ) (g := LinearMap.id) ?_ hx
  rintro _ ⟨D, hD, -, rfl⟩
  rw [keepConnected_of, if_pos fun _ => hD]
  rfl

/-- The connected part kills the products of elements of positive degrees. -/
theorem keepConnected_mul_eq_zero (hast : ∀ s, κ s = SiteKind.asterisk) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) {x y : TangleSpace k κ} (hx : x ∈ degreePart k κ p) (hy : y ∈ degreePart k κ q) :
    keepConnected k κ (x * y) = 0 := by
  classical
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨D, hD, rfl⟩
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hy
    · rintro _ ⟨E, hE, rfl⟩
      rw [of_mul_of, keepConnected_of, if_neg fun h => ?_]
      have hne : ∀ {F : TangleDiagram S}, 0 < F.degree → Nonempty (F.V ⊕ F.L) := fun {F} hF => by
        rw [← Fintype.card_pos_iff, Fintype.card_sum]
        rw [TangleDiagram.degree] at hF
        omega
      obtain ⟨a⟩ := hne (hp.trans_eq hD.symm)
      obtain ⟨b⟩ := hne (hq.trans_eq hE.symm)
      let C : (D.stack E).V ⊕ (D.stack E).L → Fin 2 :=
        (stackColourings D.V E.V D.L E.L (Fin 2)).symm (fun _ => 0, fun _ => 1)
      have hC : (D.stack E).IsNodeColoring C := by
        rw [isNodeColoring_stack_iff]
        constructor <;> intro z <;> rcases Diagram.vertexOf z with v | l <;>
          rcases Diagram.vertexOf (Diagram.pair _ z) with v' | l' <;> rfl
      have e := hC.eq_of_linked ((h hast).2 (Sum.map Sum.inl Sum.inl a) (Sum.map Sum.inr Sum.inr b))
      rcases a with a | a <;> rcases b with b | b <;>
        exact absurd e (show (0 : Fin 2) ≠ 1 by decide)
    · rw [mul_zero, map_zero]
    · rw [mul_add, map_add, ha, hb, add_zero]
    · rw [mul_smul_comm, map_smul, ha, smul_zero]
  · rw [zero_mul, map_zero]
  · rw [add_mul, map_add, ha, hb, add_zero]
  · rw [smul_mul_assoc, map_smul, ha, smul_zero]

section field

variable {k : Type*} [Field k] [CharZero k]

/-- An element that the splittings double is a combination of connected diagrams. -/
theorem mem_connectedSpan_of_splitDouble (hast : ∀ s, κ s = SiteKind.asterisk)
    {d : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ degreePart k κ d) (h : splitDouble k κ x = (2 : k) • x) :
    x ∈ connectedSpan k κ d := by
  classical
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hx
  choose D hD hg using fun i => (g i).2
  let s : Finset ℕ := (Finset.univ.image fun i => (D i).colourCount).erase 2
  let T : Polynomial k := ∏ j ∈ s, (Polynomial.X - Polynomial.C (j : k))
  have hT : T.eval 2 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro e
    have e' : ((2 : ℕ) : k) = (j : k) := by exact_mod_cast e
    exact (Finset.mem_erase.mp hj).1 (Nat.cast_injective e').symm
  have heig : ∀ (y : TangleSpace k κ) (μ : k), splitDouble k κ y = μ • y →
      Polynomial.aeval (splitDouble k κ) T y = T.eval μ • y := fun y μ hy => by
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero, smul_zero]
    · exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hy, hy0⟩
  have hmem : Polynomial.aeval (splitDouble k κ) T x ∈ connectedSpan k κ d := by
    rw [← hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hg i, heig _ _ (splitDouble_of hast (D i))]
    by_cases h' : (D i).colourCount = 2
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨D i, connected_of_colourCount _ h', hD i, rfl⟩))
    · have h0 : T.eval ((D i).colourCount : k) = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h', Finset.mem_image.mpr
          ⟨i, Finset.mem_univ _, rfl⟩⟩) ?_
        simp
      rw [h0, zero_smul, smul_zero]
      exact Submodule.zero_mem _
  rw [heig x 2 h] at hmem
  exact (Submodule.smul_mem_iff _ hT).mp hmem

/-- **The logarithm of a series that the splittings square is connected.** -/
theorem component_log_mem_connectedSpan (hast : ∀ s, κ s = SiteKind.asterisk)
    {G : GradedCompletion (degreePart k κ)} (hG0 : GradedCompletion.component _ 0 G = 1)
    (hG : ∀ d, splitDouble k κ (GradedCompletion.component _ d G) =
      GradedCompletion.component _ d (G * G)) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log G) ∈ connectedSpan k κ d := by
  have hmem : ∀ n, ∀ a ∈ degreePart k κ n, splitDoubleHom k hast a ∈ degreePart k κ n :=
    fun n a ha => by
      refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ha
      · rintro _ ⟨D, hD, rfl⟩
        rw [splitDoubleHom, AlgHom.ofLinearMap_apply, splitDouble_of hast]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
      · rw [map_zero]
        exact zero_mem _
      · rw [map_add]
        exact add_mem ha hb
      · rw [map_smul]
        exact Submodule.smul_mem _ c ha
  have hsq : GradedCompletion.map (splitDoubleHom k hast) hmem G = G * G := by
    refine GradedCompletion.ext fun n => ?_
    rw [GradedCompletion.component_map]
    exact hG n
  have hlog : GradedCompletion.map (splitDoubleHom k hast) hmem (GradedCompletion.log G) =
      GradedCompletion.log G + GradedCompletion.log G := by
    rw [GradedCompletion.map_log, hsq, GradedCompletion.log_mul hG0 hG0 (Commute.refl G)]
  refine mem_connectedSpan_of_splitDouble hast (GradedCompletion.component_mem d _) ?_
  have h := congrArg (GradedCompletion.component _ d) hlog
  rw [GradedCompletion.component_map, map_add, ← two_smul k] at h
  exact h

/-- The connected part of the exponential of a series of connected diagrams is the series. -/
theorem keepConnected_component_exp (hast : ∀ s, κ s = SiteKind.asterisk)
    {L : GradedCompletion (degreePart k κ)} (h0 : GradedCompletion.component _ 0 L = 0)
    (hL : ∀ d, GradedCompletion.component _ d L ∈ connectedSpan k κ d) {d : ℕ} (hd : 0 < d) :
    keepConnected k κ (GradedCompletion.component _ d (GradedCompletion.exp L)) =
      GradedCompletion.component _ d L := by
  classical
  rw [GradedCompletion.component_exp, map_sum, Finset.sum_eq_single 1]
  · rw [pow_one, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul,
      keepConnected_of_mem (hL d)]
  · intro n _ hn
    rcases n with _ | _ | n
    · rw [pow_zero, GradedCompletion.component_one, if_neg hd.ne', smul_zero, map_zero]
    · exact absurd rfl hn
    · rw [map_smul, pow_succ, GradedCompletion.component_mul, map_sum,
        Finset.sum_eq_zero fun p _ => ?_, smul_zero]
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2, h0, mul_zero, map_zero]
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · rw [h1, pow_succ, GradedCompletion.component_zero_mul, h0, mul_zero, zero_mul, map_zero]
      exact keepConnected_mul_eq_zero hast h1 h2 (GradedCompletion.component_mem _ _)
        (GradedCompletion.component_mem _ _)
  · exact fun h => absurd (Finset.mem_range.2 (Nat.succ_lt_succ hd)) h

/-- **The logarithm of a series that the splittings square is its connected part.** -/
theorem component_log_eq_keepConnected (hast : ∀ s, κ s = SiteKind.asterisk)
    {G : GradedCompletion (degreePart k κ)} (hG0 : GradedCompletion.component _ 0 G = 1)
    (hG : ∀ d, splitDouble k κ (GradedCompletion.component _ d G) =
      GradedCompletion.component _ d (G * G)) {d : ℕ} (hd : 0 < d) :
    GradedCompletion.component _ d (GradedCompletion.log G) =
      keepConnected k κ (GradedCompletion.component _ d G) := by
  conv_rhs => rw [← GradedCompletion.exp_log hG0]
  exact (keepConnected_component_exp hast (GradedCompletion.component_zero_log G)
    (component_log_mem_connectedSpan hast hG0 hG) hd).symm

end field

end SkeinStructure.LoopExpansion.ColouredPrimitive

end
