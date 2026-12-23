/-
The grading of open Jacobi diagrams, connected or not, by the first Betti number of their graphs.
-/
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.OneLoop.Components
import Canon.Lemmas.Jacobi.OneLoop.LoopPart
import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Open diagrams by the number of loops

A cycle of a finite graph with rational coefficients is a flow: numbers on the half-edges that are
opposite on the two halves of every edge and add up to zero at every vertex.  The dimension of the
space of cycles is the first Betti number of the graph, the number of edges less the number of
vertices plus the number of components.  The relations AS and IHX are homogeneous for it, so it
grades the whole space of open Jacobi diagrams, and the numbers of loops add up in a disjoint
union.

## Main definitions

* `FurtherTheory.LoopGrading.firstBetti G`: the first Betti number of a uni-trivalent graph.
* `FurtherTheory.LoopGrading.bettiPart k n`: the part with `n` loops of a combination of open
  diagrams, connected or not.

## Main results

* `FurtherTheory.LoopGrading.two_mul_firstBetti_add`: the first Betti number from the numbers of
  vertices, legs and components.
* `FurtherTheory.LoopGrading.loopComponent_eq_bettiPart`: the loop degree of connected diagrams is
  their first Betti number.
* `FurtherTheory.LoopGrading.sum_pow_smul_bettiPart_exp`: the loops of an exponential.
-/

noncomputable section

namespace FurtherTheory.LoopGrading

open Finset

section Flows

variable {H N : Type*} [Fintype H]

open Classical in
/-- The flows on a graph given by its half-edges `H`, its vertices `N`, the involution `σ` that
exchanges the halves of an edge and the vertex `p x` of a half-edge `x`: the rational functions on
the half-edges that are opposite on the two halves of an edge and have the sum zero at every
vertex. -/
def flows (σ : H → H) (p : H → N) : Submodule ℚ (H → ℚ) where
  carrier := {f | (∀ x, f (σ x) = -f x) ∧ ∀ a, ∑ x with p x = a, f x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun x => by
    rw [Pi.add_apply, Pi.add_apply, hf.1, hg.1, neg_add], fun a => by
    simp only [Pi.add_apply, sum_add_distrib, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨fun x => by simp, fun a => by simp⟩
  smul_mem' := fun c f hf => ⟨fun x => by
    rw [Pi.smul_apply, Pi.smul_apply, hf.1, smul_neg], fun a => by
    simp only [Pi.smul_apply, ← smul_sum, hf.2, smul_zero]⟩

/-- The functions with opposite values on the two halves of every edge. -/
def oddFunctions (σ : H → H) : Submodule ℚ (H → ℚ) where
  carrier := {f | ∀ x, f (σ x) = -f x}
  add_mem' := fun {f g} hf hg x => by rw [Pi.add_apply, Pi.add_apply, hf, hg, neg_add]
  zero_mem' := fun x => by simp
  smul_mem' := fun c f hf x => by rw [Pi.smul_apply, Pi.smul_apply, hf, smul_neg]

/-- The differences of a function on the vertices along the half-edges. -/
def difference (σ : H → H) (p : H → N) : (N → ℚ) →ₗ[ℚ] (H → ℚ) :=
  LinearMap.funLeft ℚ ℚ p - LinearMap.funLeft ℚ ℚ (p ∘ σ)

variable {σ : H → H} {p : H → N}

omit [Fintype H] in
theorem difference_apply (g : N → ℚ) (x : H) : difference σ p g x = g (p x) - g (p (σ x)) := rfl

/-- There is one dimension of odd functions for each edge. -/
theorem two_mul_finrank_oddFunctions (hσ : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    2 * Module.finrank ℚ (oddFunctions σ) = Fintype.card H := by
  classical
  -- the sign of a half-edge, after a choice of one half of every edge
  let s : H → ℚ := fun x => if Fintype.equivFin H x < Fintype.equivFin H (σ x) then 1 else -1
  have hs : ∀ x, s (σ x) = -s x := fun x => by
    have h : Fintype.equivFin H (σ x) ≠ Fintype.equivFin H x :=
      fun h => hne x ((Fintype.equivFin H).injective h)
    simp only [s, hσ]
    rcases lt_or_gt_of_ne h with h | h
    · rw [if_pos h, if_neg h.not_gt, neg_neg]
    · rw [if_neg h.not_gt, if_pos h]
  have hss : ∀ x, s x * s x = 1 := fun x => by
    simp only [s]
    split_ifs <;> norm_num
  let P : Submodule ℚ (H → ℚ) :=
    { carrier := {f | ∀ x, f (σ x) = f x}
      add_mem' := fun {f g} hf hg x => by rw [Pi.add_apply, Pi.add_apply, hf, hg]
      zero_mem' := fun x => by simp
      smul_mem' := fun c f hf x => by rw [Pi.smul_apply, Pi.smul_apply, hf] }
  have hcompl : IsCompl (oddFunctions σ) P := by
    refine IsCompl.of_eq ?_ ?_
    · refine (Submodule.eq_bot_iff _).mpr fun f hf => funext fun x => ?_
      have h1 : f (σ x) = -f x := hf.1 x
      have h2 : f (σ x) = f x := hf.2 x
      have : f x = 0 := by linarith
      exact this
    · refine (Submodule.eq_top_iff').mpr fun f => Submodule.mem_sup.mpr
        ⟨fun x => (f x - f (σ x)) / 2, fun x => ?_, fun x => (f x + f (σ x)) / 2, fun x => ?_,
          funext fun x => ?_⟩
      · simp only [hσ]
        ring
      · simp only [hσ]
        ring
      · simp only [Pi.add_apply]
        ring
  let e : oddFunctions σ ≃ₗ[ℚ] P :=
    { toFun := fun f => ⟨fun x => s x * f.1 x, fun x => by
        change s (σ x) * f.1 (σ x) = s x * f.1 x
        rw [hs, show f.1 (σ x) = -f.1 x from f.2 x, neg_mul_neg]⟩
      invFun := fun f => ⟨fun x => s x * f.1 x, fun x => by
        change s (σ x) * f.1 (σ x) = -(s x * f.1 x)
        rw [hs, show f.1 (σ x) = f.1 x from f.2 x, neg_mul]⟩
      map_add' := fun f g => Subtype.ext (funext fun x => by simp [mul_add])
      map_smul' := fun c f => Subtype.ext (funext fun x => by simp [mul_left_comm])
      left_inv := fun f => Subtype.ext (funext fun x => by simp [← mul_assoc, hss])
      right_inv := fun f => Subtype.ext (funext fun x => by simp [← mul_assoc, hss]) }
  have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [Module.finrank_fintype_fun_eq_card, ← e.finrank_eq] at h1
  omega

variable [Fintype N]

omit [Fintype H] in
/-- The functions on the vertices without differences are those on the components. -/
theorem finrank_ker_difference {r : Setoid N} (hr : ∀ x, r (p x) (p (σ x)))
    (hr' : ∀ g : N → ℚ, (∀ x, g (p x) = g (p (σ x))) → ∀ a b, r a b → g a = g b) :
    Module.finrank ℚ (LinearMap.ker (difference σ p)) = Nat.card (Quotient r) := by
  classical
  let e : (Quotient r → ℚ) ≃ₗ[ℚ] LinearMap.ker (difference σ p) :=
    { toFun := fun g => ⟨fun a => g (Quotient.mk r a), LinearMap.mem_ker.mpr (funext fun x => by
        rw [difference_apply, Quotient.sound (hr x), sub_self]; rfl)⟩
      invFun := fun g => Quotient.lift g.1 (hr' g.1 fun x => by
        have h := congrFun (LinearMap.mem_ker.mp g.2) x
        exact sub_eq_zero.mp h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun g => funext fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun g => Subtype.ext (funext fun _ => rfl) }
  have : Fintype (Quotient r) := Fintype.ofFinite _
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- The dimension of the space of flows is the number of edges less the number of vertices plus
the number of components. -/
theorem two_mul_finrank_flows (hσ : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) {r : Setoid N}
    (hr : ∀ x, r (p x) (p (σ x)))
    (hr' : ∀ g : N → ℚ, (∀ x, g (p x) = g (p (σ x))) → ∀ a b, r a b → g a = g b) :
    2 * Module.finrank ℚ (flows σ p) + 2 * Fintype.card N =
      Fintype.card H + 2 * Nat.card (Quotient r) := by
  classical
  let B : LinearMap.BilinForm ℚ (H → ℚ) := dotProductBilin ℚ ℚ
  have hB : ∀ f g, B f g = ∑ x, f x * g x := fun f g => rfl
  have hrefl : B.IsRefl := fun f g h => by
    rw [hB] at h ⊢
    simpa only [mul_comm] using h
  set W := LinearMap.range (difference σ p) with hW
  have hdisj : Disjoint W (B.orthogonal W) := by
    refine Submodule.disjoint_def.mpr fun f hf hf' => ?_
    have h : B f f = 0 := hf' f hf
    exact dotProduct_self_eq_zero.mp h
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).mpr hdisj
  have hWA : W ≤ oddFunctions σ := by
    rintro _ ⟨g, rfl⟩ x
    rw [difference_apply, difference_apply, hσ, neg_sub]
  have hpair : ∀ f ∈ oddFunctions σ, ∀ g : N → ℚ,
      B (difference σ p g) f = 2 * ∑ a, g a * ∑ x with p x = a, f x := fun f hf g => by
    have h1 : ∑ x, g (p x) * f x = ∑ a, g a * ∑ x with p x = a, f x := by
      simp only [mul_sum]
      rw [← Finset.sum_fiberwise (s := univ) (g := p)]
      refine sum_congr rfl fun a _ => sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    have h2 : ∑ x, g (p (σ x)) * f x = -∑ x, g (p x) * f x := by
      rw [← sum_neg_distrib]
      let σ' : Equiv.Perm H := ⟨σ, σ, hσ, hσ⟩
      rw [← Equiv.sum_comp σ' fun x => -(g (p x) * f x)]
      refine sum_congr rfl fun x _ => ?_
      change _ = -(g (p (σ x)) * f (σ x))
      rw [hf x]
      ring
    rw [hB]
    simp only [difference_apply, sub_mul, sum_sub_distrib]
    rw [h2, h1]
    ring
  have hflow : flows σ p = B.orthogonal W ⊓ oddFunctions σ := by
    ext f
    constructor
    · intro hf
      refine ⟨?_, hf.1⟩
      rintro _ ⟨g, rfl⟩
      change B _ f = 0
      rw [hpair f hf.1]
      simp [hf.2]
    · rintro ⟨hf, hf'⟩
      refine ⟨hf', fun a => ?_⟩
      have h : B (difference σ p (Pi.single a 1)) f = 0 := hf _ ⟨_, rfl⟩
      rw [hpair f hf', Fintype.sum_eq_single a fun b hb => by
        rw [Pi.single_eq_of_ne hb, zero_mul], Pi.single_eq_same, one_mul] at h
      linarith
  have hsup : W ⊔ flows σ p = oddFunctions σ := by
    rw [hflow, ← sup_inf_assoc_of_le _ hWA, hc.sup_eq_top, top_inf_eq]
  have hinf : W ⊓ flows σ p = ⊥ := by
    rw [hflow, ← inf_assoc, hc.inf_eq_bot, bot_inf_eq]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (flows σ p)
  rw [hsup, hinf, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (difference σ p)
  rw [finrank_ker_difference hr hr', Module.finrank_fintype_fun_eq_card, ← hW] at h2
  have h3 := two_mul_finrank_oddFunctions hσ hne
  omega

end Flows

section Graph

open Jacobi Jacobi.Diagram

variable {V L W M : Type*} [Fintype V] [Fintype L] [Fintype W] [Fintype M]

/-- The **first Betti number** of a uni-trivalent graph: the dimension of the space of its cycles
with rational coefficients. -/
def firstBetti (G : Diagram V L) : ℕ :=
  Module.finrank ℚ (flows G.pair (vertexOf : HalfEdge V L → V ⊕ L))

omit [Fintype V] [Fintype L] in
/-- The relation of lying in the same component. -/
def componentSetoid (G : Diagram V L) : Setoid (V ⊕ L) :=
  ⟨G.Linked, Linked.refl G, Linked.symm, Linked.trans⟩

/-- The first Betti number from the numbers of vertices, legs and components. -/
theorem two_mul_firstBetti_add (G : Diagram V L) :
    2 * firstBetti G + Fintype.card L =
      Fintype.card V + 2 * Nat.card (Quotient (componentSetoid G)) := by
  have h := two_mul_finrank_flows (σ := G.pair) (p := vertexOf) G.pair_pair G.pair_ne
    (r := componentSetoid G) (fun x => G.linked_pair x) fun g hg a b hab => by
      induction hab with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨x, rfl, rfl⟩ := hbc
        exact ih.trans (hg x)
  have hH : Fintype.card (HalfEdge V L) = Fintype.card V * 3 + Fintype.card L := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hH, Fintype.card_sum] at h
  unfold firstBetti
  omega

/-- Graphs on the same vertices and legs with the same components have the same first Betti
number. -/
theorem firstBetti_congr {G G' : Diagram V L} (h : ∀ a b, G'.Linked a b ↔ G.Linked a b) :
    firstBetti G' = firstBetti G := by
  have e : componentSetoid G' = componentSetoid G := Setoid.ext h
  have h1 := two_mul_firstBetti_add G
  have h2 := two_mul_firstBetti_add G'
  rw [e] at h2
  omega

/-- Renaming vertices and legs keeps the first Betti number. -/
theorem firstBetti_map (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    firstBetti (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) =
      firstBetti G := by
  have h1 := two_mul_firstBetti_add G
  have h2 := two_mul_firstBetti_add
    (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))
  have e := Nat.card_congr (Quotient.congr (ra := componentSetoid G)
    (rb := componentSetoid (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)))
    (Equiv.sumCongr f g) fun a b => (linked_map_sumCongr_iff G f g a b).symm)
  rw [← e, ← Fintype.card_congr f, ← Fintype.card_congr g] at h2
  omega

/-- The numbers of loops add up in a disjoint union. -/
theorem firstBetti_sum (G : Diagram V L) (G' : Diagram W M) :
    firstBetti (G.sum G') = firstBetti G + firstBetti G' := by
  have h1 := two_mul_firstBetti_add G
  have h2 := two_mul_firstBetti_add G'
  have h3 := two_mul_firstBetti_add (G.sum G')
  let φ : Quotient (componentSetoid G) ⊕ Quotient (componentSetoid G') →
      Quotient (componentSetoid (G.sum G')) :=
    Sum.elim (Quotient.map (Sum.map Sum.inl Sum.inl) fun _ _ h => Linked.sum_inl G' h)
      (Quotient.map (Sum.map Sum.inr Sum.inr) fun _ _ h => Linked.sum_inr G h)
  have hφ : Function.Bijective φ := by
    constructor
    · have hl : Function.Injective (Sum.map Sum.inl Sum.inl : V ⊕ L → (V ⊕ W) ⊕ (L ⊕ M)) :=
        Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
      have hr : Function.Injective (Sum.map Sum.inr Sum.inr : W ⊕ M → (V ⊕ W) ⊕ (L ⊕ M)) :=
        Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩
      have hlr : ∀ (a : V ⊕ L) (b : W ⊕ M),
          (Sum.map Sum.inl Sum.inl a : (V ⊕ W) ⊕ (L ⊕ M)) ≠ Sum.map Sum.inr Sum.inr b := by
        rintro (a | a) (b | b) h <;> simp at h
      rintro (q | q) (q' | q') h <;> induction q, q' using Quotient.inductionOn₂ with | _ a b
      · obtain ⟨b', hb, hab⟩ := Linked.of_sum_inl (Quotient.exact h)
        rw [hl hb]
        exact congrArg Sum.inl (Quotient.sound hab)
      · obtain ⟨b', hb, -⟩ := Linked.of_sum_inl (Quotient.exact h)
        exact absurd hb.symm (hlr b' b)
      · obtain ⟨b', hb, -⟩ := Linked.of_sum_inr (Quotient.exact h)
        exact absurd hb (hlr b b')
      · obtain ⟨b', hb, hab⟩ := Linked.of_sum_inr (Quotient.exact h)
        rw [hr hb]
        exact congrArg Sum.inr (Quotient.sound hab)
    · intro q
      induction q using Quotient.inductionOn with | _ a
      rcases a with (v | w) | l | m
      · exact ⟨Sum.inl (Quotient.mk _ (Sum.inl v)), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ (Sum.inl w)), rfl⟩
      · exact ⟨Sum.inl (Quotient.mk _ (Sum.inr l)), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ (Sum.inr m)), rfl⟩
  have e := Nat.card_congr (Equiv.ofBijective φ hφ)
  have : Finite (Quotient (componentSetoid G)) := inferInstance
  have : Finite (Quotient (componentSetoid G')) := inferInstance
  rw [Nat.card_sum] at e
  rw [← e, Fintype.card_sum, Fintype.card_sum] at h3
  omega

end Graph

section Diagrams

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.TangleSpace

variable {S : Type}

/-- The loop degree of a diagram is defined when it is connected, and is its first Betti number. -/
theorem hasLoopDegree_iff (D : TangleDiagram S) (n : ℕ) :
    D.HasLoopDegree n ↔ D.graph.Connected ∧ firstBetti D.graph = n := by
  refine and_congr_right fun h => ?_
  have h1 := two_mul_firstBetti_add D.graph
  obtain ⟨a⟩ := h.1
  have : Subsingleton (Quotient (componentSetoid D.graph)) :=
    ⟨fun q q' => Quotient.inductionOn₂ q q' fun a b => Quotient.sound (h.2 a b)⟩
  have : Nonempty (Quotient (componentSetoid D.graph)) := ⟨Quotient.mk _ a⟩
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩] at h1
  omega

/-- The number of loops of a diagram is at most its degree. -/
theorem firstBetti_le_degree (D : TangleDiagram S) : firstBetti D.graph ≤ D.degree := by
  have h1 := two_mul_firstBetti_add D.graph
  have h2 : Nat.card (Quotient (componentSetoid D.graph)) ≤ Fintype.card D.L := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_surjective
      (fun l => Quotient.mk (componentSetoid D.graph) (Sum.inr l)) fun q => ?_
    induction q using Quotient.inductionOn with | _ a
    rcases a with v | l
    · obtain ⟨l, hl⟩ := D.linked_leg v
      exact ⟨l, Quotient.sound hl.symm⟩
    · exact ⟨l, rfl⟩
  unfold TangleDiagram.degree
  omega

/-- Identified diagrams have the same number of loops. -/
theorem firstBetti_iso {D E : TangleDiagram S} {κ : S → SiteKind} (h : Iso κ D E) :
    firstBetti E.graph = firstBetti D.graph := by
  obtain ⟨f, g, hg, -⟩ := h
  rw [hg, firstBetti_map]

/-- Reversing the cyclic order at a vertex keeps the number of loops. -/
theorem firstBetti_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) :
    firstBetti (D.swapSlots v i j).graph = firstBetti D.graph :=
  firstBetti_congr (linked_swapSlots_iff D v i j)

/-- The other two diagrams of an IHX relation have as many loops as the first. -/
theorem firstBetti_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    firstBetti (D.ihxSwap v w j hD hj).graph = firstBetti D.graph :=
  firstBetti_congr (linked_ihxSwap_iff D v w j hD hj)

variable (k : Type*) [CommRing k]

/-- The **part with `n` loops** of a combination of open diagrams: the diagrams whose graph,
connected or not, has first Betti number `n` are kept. -/
def bettiPart (n : ℕ) : OpenSpace k →ₗ[k] OpenSpace k :=
  TangleSpace.lift (fun D => if firstBetti D.graph = n then of k _ D else 0)
    (fun D E h => by
      rw [firstBetti_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      rw [firstBetti_swapSlots]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      rw [firstBetti_ihxSwap, firstBetti_ihxSwap]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with h | h <;> cases h)
    (fun _ _ _ hs _ => by cases hs)

/-- The value on a diagram. -/
theorem bettiPart_of (n : ℕ) (D : TangleDiagram Unit) :
    bettiPart k n (of k _ D) = if firstBetti D.graph = n then of k _ D else 0 :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- Multiplication of every diagram by a number `t`, as often as it has loops. -/
def scaleLoops (t : k) : OpenSpace k →ₗ[k] OpenSpace k :=
  TangleSpace.lift (fun D => t ^ firstBetti D.graph • of k _ D)
    (fun D E h => by rw [firstBetti_iso h, of_iso h])
    (fun D v i j hij => by rw [firstBetti_swapSlots, of_swapSlots D v hij, smul_neg])
    (fun D v w hD hvw => by
      rw [firstBetti_ihxSwap, firstBetti_ihxSwap, ← smul_add, ← of_ihx D hD hvw])
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with h | h <;> cases h)
    (fun _ _ _ hs _ => by cases hs)

/-- The value on a diagram. -/
theorem scaleLoops_of (t : k) (D : TangleDiagram Unit) :
    scaleLoops k t (of k _ D) = t ^ firstBetti D.graph • of k _ D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- The scaling is the sum of the parts with their factors. -/
theorem scaleLoops_eq_sum (t : k) {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    scaleLoops k t x = ∑ n ∈ range (d + 1), t ^ n • bettiPart k n x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [scaleLoops_of, sum_eq_single_of_mem (firstBetti D.graph)
      (mem_range.mpr (by have := firstBetti_le_degree D; omega)) fun n _ hn => by
        rw [bettiPart_of, if_neg hn.symm, smul_zero], bettiPart_of, if_pos rfl]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, smul_add, sum_add_distrib]
  | smul c a _ ha => simp only [map_smul, ha, smul_sum, smul_comm c]

/-- The parts are a grading: a combination of diagrams is the sum of its parts. -/
theorem sum_bettiPart {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    ∑ n ∈ range (d + 1), bettiPart k n x = x := by
  have h : scaleLoops k 1 = LinearMap.id :=
    TangleSpace.hom_ext fun D => by rw [scaleLoops_of, one_pow, one_smul, LinearMap.id_apply]
  have h1 := scaleLoops_eq_sum k 1 hx
  simp only [one_pow, one_smul, h, LinearMap.id_apply] at h1
  exact h1.symm

/-- On connected diagrams the part with `n` loops is the part of loop degree `n`. -/
theorem loopComponent_eq_bettiPart (n : ℕ) {x : OpenSpace k}
    (hx : x ∈ Submodule.span k {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ y = of k _ D}) :
    loopComponent k n x = bettiPart k n x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [loopComponent_of, bettiPart_of]
    exact if_congr ((hasLoopDegree_iff D n).trans (and_iff_right hD)) rfl rfl
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]

variable [Invertible (2 : k)]

/-- The scaling respects products. -/
theorem scaleLoops_mul (t : k) (x y : OpenSpace k) :
    scaleLoops k t (x * y) = scaleLoops k t x * scaleLoops k t y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [zero_mul, map_zero]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp only [mul_zero, map_zero]
    | hof E =>
      have h : firstBetti (unionAt () D E).graph = firstBetti D.graph + firstBetti E.graph :=
        firstBetti_sum D.graph E.graph
      rw [OpenSpace.of_mul_of, scaleLoops_of, scaleLoops_of, scaleLoops_of, h, smul_mul_smul_comm,
        OpenSpace.of_mul_of, pow_add]
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

/-- The scaling as an endomorphism of the algebra of open diagrams. -/
def scaleLoopsHom (t : k) : OpenSpace k →ₐ[k] OpenSpace k :=
  AlgHom.ofLinearMap (scaleLoops k t)
    (by
      have h : firstBetti (empty Unit).graph = 0 :=
        Nat.le_zero.mp (firstBetti_le_degree (empty Unit))
      rw [OpenSpace.one_def, scaleLoops_of, h, pow_zero, one_smul])
    (scaleLoops_mul k t)

/-- The scaling keeps the degree. -/
theorem scaleLoopsHom_mem_degreePart (t : k) (d : ℕ) (x : OpenSpace k)
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    scaleLoopsHom k t x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [show scaleLoopsHom k t (of k _ D) = _ from scaleLoops_of k t D]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

variable {k} [Algebra ℚ k]

/-- **The loops of an exponential.** If `X` is a series of connected diagrams, then the parts of
`exp X` with a given number of loops are those of the exponential of the loop parts of `X`, each
loop counted with a factor `t`. -/
theorem sum_pow_smul_bettiPart_exp (t : k)
    {X Y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hX : ∀ d, GradedCompletion.component _ d X ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ y = of k _ D})
    (hY : ∀ d, GradedCompletion.component _ d Y = ∑ n ∈ range (d + 1),
      t ^ n • GradedCompletion.component _ d (loopPart k n X)) (d : ℕ) :
    ∑ n ∈ range (d + 1), t ^ n • bettiPart k n (GradedCompletion.component _ d
      (GradedCompletion.exp X)) = GradedCompletion.component _ d (GradedCompletion.exp Y) := by
  have e : GradedCompletion.map (scaleLoopsHom k t) (scaleLoopsHom_mem_degreePart k t) X = Y := by
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_map, hY]
    refine (scaleLoops_eq_sum k t (GradedCompletion.component_mem _ _)).trans ?_
    refine sum_congr rfl fun n _ => ?_
    rw [loopPart, GradedCompletion.component_mapL, loopComponent_eq_bettiPart k n (hX d)]
  rw [← e, ← GradedCompletion.map_exp, GradedCompletion.component_map]
  exact (scaleLoops_eq_sum k t (GradedCompletion.component_mem _ _)).symm

end Diagrams

end FurtherTheory.LoopGrading

end
