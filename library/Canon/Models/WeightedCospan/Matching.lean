import Canon.Models.WeightedCospan.Surface
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace BordismSkeleton.Signed

open Finset Classical

variable {l m n : ℕ}

/-- The number of sources of the component `x` of `c`: positive incoming and negative outgoing
points mapped to `x`. -/
def nSrc (s₀ : Fin m → Bool) (s₁ : Fin n → Bool) (c : Cosp (Fin m) (Fin n)) (x : c.S) : ℕ :=
  #{a | s₀ a = true ∧ c.i a = x} + #{b | s₁ b = false ∧ c.o b = x}

/-- The number of sinks of the component `x` of `c`: negative incoming and positive outgoing
points mapped to `x`. -/
def nSnk (s₀ : Fin m → Bool) (s₁ : Fin n → Bool) (c : Cosp (Fin m) (Fin n)) (x : c.S) : ℕ :=
  #{a | s₀ a = false ∧ c.i a = x} + #{b | s₁ b = true ∧ c.o b = x}

/-- A matching: weight `0`, and every component has as many sources as sinks, at most one. -/
def IsMatching (s₀ : Fin m → Bool) (s₁ : Fin n → Bool) (c : Cosp (Fin m) (Fin n)) : Prop :=
  c.w = 0 ∧ ∀ x, nSrc s₀ s₁ c x = nSnk s₀ s₁ c x ∧ nSrc s₀ s₁ c x ≤ 1

theorem IsMatching.of_rel {s₀ : Fin m → Bool} {s₁ : Fin n → Bool} {c d : Cosp (Fin m) (Fin n)}
    (h : c.Rel d) (hc : IsMatching s₀ s₁ c) : IsMatching s₀ s₁ d := by
  obtain ⟨e, hi, ho, hw⟩ := h
  refine ⟨by rw [← hw, hc.1, Finsupp.mapDomain_zero], fun y => ?_⟩
  have ki : ∀ a, (c.i a = e.symm y ↔ d.i a = y) := fun a => by rw [Equiv.eq_symm_apply, hi]
  have ko : ∀ b, (c.o b = e.symm y ↔ d.o b = y) := fun b => by rw [Equiv.eq_symm_apply, ho]
  have h1 : nSrc s₀ s₁ d y = nSrc s₀ s₁ c (e.symm y) := by simp only [nSrc, ki, ko]
  have h2 : nSnk s₀ s₁ d y = nSnk s₀ s₁ c (e.symm y) := by simp only [nSnk, ki, ko]
  rw [h1, h2]; exact hc.2 _

theorem card_and_eq (P : Fin n → Prop) (x : Fin n) [DecidablePred fun a => P a ∧ a = x] :
    #{a | P a ∧ a = x} = if P x then 1 else 0 := by
  by_cases h : P x
  · rw [if_pos h, card_eq_one]; refine ⟨x, ?_⟩; ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
  · rw [if_neg h, card_eq_zero]; ext a
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    exact fun h' h'' => h (h'' ▸ h')

theorem isMatching_id (s : Fin n → Bool) : IsMatching s s (Cosp.id (Fin n)) := by
  refine ⟨rfl, fun (x : Fin n) => ?_⟩
  simp only [nSrc, nSnk]
  erw [card_and_eq, card_and_eq]
  cases s x <;> simp

theorem isMatching_graph {n' : ℕ} (s : Fin n → Bool) (s' : Fin n' → Bool) (σ : Fin n ≃ Fin n')
    (hσ : ∀ a, s' (σ a) = s a) : IsMatching s s' (Cosp.graph σ) := by
  refine IsMatching.of_rel (c := ⟨Fin n, id, σ.symm, 0⟩)
    ⟨σ, fun _ => rfl, fun b => σ.apply_symm_apply b, Finsupp.mapDomain_zero⟩ ?_
  refine ⟨rfl, fun (x : Fin n) => ?_⟩
  simp only [nSrc, nSnk, Equiv.symm_apply_eq]
  repeat erw [card_and_eq]
  rw [hσ x]
  cases s x <;> simp

theorem sum_card_fiber {α β γ : Type} [Fintype α] [Fintype β] (P : α → Prop) (f : α → β)
    (g : β → γ) (X : γ) [DecidablePred P] :
    ∑ x ∈ univ.filter (fun x => g x = X), #{a | P a ∧ f a = x} = #{a | P a ∧ g (f a) = X} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter (fun x => g x = X))]
  · refine sum_congr rfl fun x hx => ?_
    congr 1; ext a
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    constructor <;> intro h <;> aesop
  · intro a ha; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ha.2

theorem card_split {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (t : α → Bool) :
    #{b | t b = false ∧ Q b} + #{b | t b = true ∧ Q b} = #{b | Q b} := by
  rw [← card_union_of_disjoint]
  · congr 1; ext b; rcases Bool.eq_false_or_eq_true (t b) with h | h <;> simp [h]
  · rw [disjoint_filter]; intro b _ h h'; rw [h.1] at h'; exact Bool.false_ne_true h'.1

theorem card_filter_sum {α β : Type} [Fintype α] [Fintype β] (Q : α ⊕ β → Prop)
    [DecidablePred Q] :
    #{p | Q p} = #{x | Q (Sum.inl x)} + #{y | Q (Sum.inr y)} := by
  simp only [card_filter, Fintype.sum_sum_type]

/-- Closure under composition: a class of the pushout with `v` pieces glued at `e` points has as
many free sources as free sinks (each glued point joins a sink to a source), and at most
`v - e ≤ 1` of them (`graph_lemma`). -/
theorem IsMatching.comp {s₀ : Fin l → Bool} {s₁ : Fin m → Bool} {s₂ : Fin n → Bool}
    {c : Cosp (Fin l) (Fin m)} {d : Cosp (Fin m) (Fin n)} (hc : IsMatching s₀ s₁ c)
    (hd : IsMatching s₁ s₂ d) : IsMatching s₀ s₂ (c.comp d) := by
  have := Fintype.ofFinite c.S; have := Fintype.ofFinite d.S
  refine ⟨by simp only [Cosp.comp, hc.1, hd.1, Finsupp.mapDomain_zero, add_zero]; rfl,
    fun (X : Quot (Glue c d)) => ?_⟩
  obtain ⟨p₀, hX⟩ := Quot.exists_rep X
  let π : c.S ⊕ d.S → Quot (Glue c d) := Quot.mk _
  have hglue : ∀ b, π (Sum.inr (d.i b)) = π (Sum.inl (c.o b)) :=
    fun b => (Quot.sound (Glue.mk b)).symm
  have hsrc : ∑ x ∈ univ.filter (fun x => π (Sum.inl x) = X), nSrc s₀ s₁ c x +
      ∑ y ∈ univ.filter (fun y => π (Sum.inr y) = X), nSrc s₁ s₂ d y =
      nSrc s₀ s₂ (c.comp d) X + #{b | π (Sum.inl (c.o b)) = X} := by
    simp only [nSrc, sum_add_distrib]
    rw [sum_card_fiber _ c.i (fun x => π (Sum.inl x)),
      sum_card_fiber _ c.o (fun x => π (Sum.inl x)),
      sum_card_fiber _ d.i (fun x => π (Sum.inr x)),
      sum_card_fiber _ d.o (fun x => π (Sum.inr x))]
    simp only [hglue]
    have := card_split (fun b => π (Sum.inl (c.o b)) = X) s₁
    change _ = #{a | s₀ a = true ∧ π (Sum.inl (c.i a)) = X} +
      #{b | s₂ b = false ∧ π (Sum.inr (d.o b)) = X} + _
    omega
  have hsnk : ∑ x ∈ univ.filter (fun x => π (Sum.inl x) = X), nSnk s₀ s₁ c x +
      ∑ y ∈ univ.filter (fun y => π (Sum.inr y) = X), nSnk s₁ s₂ d y =
      nSnk s₀ s₂ (c.comp d) X + #{b | π (Sum.inl (c.o b)) = X} := by
    simp only [nSnk, sum_add_distrib]
    rw [sum_card_fiber _ c.i (fun x => π (Sum.inl x)),
      sum_card_fiber _ c.o (fun x => π (Sum.inl x)),
      sum_card_fiber _ d.i (fun x => π (Sum.inr x)),
      sum_card_fiber _ d.o (fun x => π (Sum.inr x))]
    simp only [hglue]
    have := card_split (fun b => π (Sum.inl (c.o b)) = X) s₁
    change _ = #{a | s₀ a = false ∧ π (Sum.inl (c.i a)) = X} +
      #{b | s₂ b = true ∧ π (Sum.inr (d.o b)) = X} + _
    omega
  have heq1 : ∑ x ∈ univ.filter (fun x => π (Sum.inl x) = X), nSrc s₀ s₁ c x =
      ∑ x ∈ univ.filter (fun x => π (Sum.inl x) = X), nSnk s₀ s₁ c x :=
    sum_congr rfl fun x _ => (hc.2 x).1
  have heq2 : ∑ y ∈ univ.filter (fun y => π (Sum.inr y) = X), nSrc s₁ s₂ d y =
      ∑ y ∈ univ.filter (fun y => π (Sum.inr y) = X), nSnk s₁ s₂ d y :=
    sum_congr rfl fun y _ => (hd.2 y).1
  have hle1 : ∑ x ∈ univ.filter (fun x => π (Sum.inl x) = X), nSrc s₀ s₁ c x ≤
      #{x | π (Sum.inl x) = X} := by
    simpa using sum_le_sum fun x (_ : x ∈ univ.filter (fun x => π (Sum.inl x) = X)) =>
      (hc.2 x).2
  have hle2 : ∑ y ∈ univ.filter (fun y => π (Sum.inr y) = X), nSrc s₁ s₂ d y ≤
      #{y | π (Sum.inr y) = X} := by
    simpa using sum_le_sum fun y (_ : y ∈ univ.filter (fun y => π (Sum.inr y) = X)) =>
      (hd.2 y).2
  let G := edgeGraph (fun b => (Sum.inl (c.o b) : c.S ⊕ d.S)) (fun b => Sum.inr (d.i b))
  have key : ∀ p q, π p = π q ↔ G.connectedComponentMk p = G.connectedComponentMk q := by
    intro p q
    constructor
    · intro h
      have hE := Quot.eqvGen_exact h
      clear h
      induction hE with
      | rel x y hxy =>
        obtain ⟨b⟩ := hxy
        refine SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable ?_)
        simp only [G, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
        exact ⟨⟨b, rfl⟩, Sum.inl_ne_inr⟩
      | refl => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    · intro h
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp h
      clear h
      induction w with
      | nil => rfl
      | cons hadj _ ih =>
        refine Eq.trans ?_ ih
        simp only [G, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range] at hadj
        obtain ⟨⟨b, hb⟩, -⟩ := hadj
        rcases Sym2.eq_iff.mp hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, hglue]
        · rw [← h1, ← h2, hglue]
  have hg := graph_lemma (fun b => (Sum.inl (c.o b) : c.S ⊕ d.S)) (fun b => Sum.inr (d.i b))
    (fun _ => Sum.inl_ne_inr) (G.connectedComponentMk p₀)
  have hv : Nat.card (G.connectedComponentMk p₀).supp =
      #{x | π (Sum.inl x) = X} + #{y | π (Sum.inr y) = X} := by
    rw [← card_filter_sum (fun p => π p = X), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← key]; exact ⟨fun h => h.trans hX,
        fun h => h.trans hX.symm⟩)
  have he : Nat.card {b // G.connectedComponentMk (Sum.inl (c.o b)) =
      G.connectedComponentMk p₀} = #{b | π (Sum.inl (c.o b)) = X} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      rw [← key]; exact ⟨fun h => h.trans hX, fun h => h.trans hX.symm⟩)
  rw [hv, he] at hg
  constructor <;> omega

/-- The objects: finite sequences of signs (`true` positive). -/
abbrev SObj : Type := Σ n : ℕ, Fin n → Bool

/-- A representative `Y₀ ⟶ Y₁`: a cospan `Fin Y₀.1 → Fin k ← Fin Y₁.1` of weight `0` which is a
matching (each component an arc from a source to a sink, or a circle). -/
structure SRep (Y₀ Y₁ : SObj) where
  /-- The number of components. -/
  k : ℕ
  /-- The incoming map. -/
  i : Fin Y₀.1 → Fin k
  /-- The outgoing map. -/
  o : Fin Y₁.1 → Fin k
  isMatching : IsMatching Y₀.2 Y₁.2 ⟨Fin k, i, o, 0⟩

/-- The underlying weighted cospan, of weight `0`. -/
def SRep.toCosp {Y₀ Y₁ : SObj} (W : SRep Y₀ Y₁) : Cosp (Fin Y₀.1) (Fin Y₁.1) :=
  ⟨Fin W.k, W.i, W.o, 0⟩

/-- A cospan with its apex enumerated as `Fin (Nat.card S)`, of weight `0`. -/
def enum {A B : Type} (c : Cosp A B) : Cosp A B :=
  ⟨Fin (Nat.card c.S), Finite.equivFin c.S ∘ c.i, Finite.equivFin c.S ∘ c.o, 0⟩

theorem rel_enum {A B : Type} (c : Cosp A B) (hw : c.w = 0) : c.Rel (enum c) :=
  ⟨Finite.equivFin c.S, fun _ => rfl, fun _ => rfl, by rw [hw, Finsupp.mapDomain_zero]; rfl⟩

/-- The representative of a matching cospan (its apex enumerated). -/
def SRep.ofCosp {Y₀ Y₁ : SObj} (c : Cosp (Fin Y₀.1) (Fin Y₁.1))
    (hc : IsMatching Y₀.2 Y₁.2 c) : SRep Y₀ Y₁ :=
  ⟨Nat.card c.S, Finite.equivFin c.S ∘ c.i, Finite.equivFin c.S ∘ c.o,
    hc.of_rel (rel_enum c hc.1)⟩

theorem SRep.rel_ofCosp {Y₀ Y₁ : SObj} (c : Cosp (Fin Y₀.1) (Fin Y₁.1))
    (hc : IsMatching Y₀.2 Y₁.2 c) : c.Rel (SRep.ofCosp c hc).toCosp :=
  rel_enum c hc.1

/-- The composite representative: the pushout of the cospans. -/
def SRep.comp {Y₀ Y₁ Y₂ : SObj} (W₁ : SRep Y₀ Y₁) (W₂ : SRep Y₁ Y₂) : SRep Y₀ Y₂ :=
  SRep.ofCosp (W₁.toCosp.comp W₂.toCosp) (W₁.isMatching.comp W₂.isMatching)

/-- The identity representative: one arc through each point. -/
def SRep.id (Y : SObj) : SRep Y Y := SRep.ofCosp (Cosp.id (Fin Y.1)) (isMatching_id Y.2)

theorem SRep.comp_rel {Y₀ Y₁ Y₂ : SObj} (W₁ : SRep Y₀ Y₁) (W₂ : SRep Y₁ Y₂) :
    (W₁.comp W₂).toCosp.Rel (W₁.toCosp.comp W₂.toCosp) :=
  Cosp.rel_symm (SRep.rel_ofCosp _ _)

/-- The disjoint union of sign sequences: concatenation. -/
abbrev SObj.tensor (Y Y' : SObj) : SObj := ⟨Y.1 + Y'.1, Fin.append Y.2 Y'.2⟩

/-- The disjoint union of two cospans, the ends reindexed along `finSumFinEquiv`. -/
def tensorCosp {m' n' : ℕ} (c : Cosp (Fin m) (Fin n)) (c' : Cosp (Fin m') (Fin n')) :
    Cosp (Fin (m + m')) (Fin (n + n')) :=
  (c.tensor c').relabel finSumFinEquiv.symm finSumFinEquiv.symm

theorem card_filter_fin_add {m' : ℕ} (Q : Fin (m + m') → Prop) [DecidablePred Q] :
    #{a | Q a} = #{x | Q (Fin.castAdd m' x)} + #{y | Q (Fin.natAdd m y)} := by
  simp only [card_filter, Fin.sum_univ_add]

theorem nSrc_tensor_inl {m' n' : ℕ} (s₀ : Fin m → Bool) (s₁ : Fin n → Bool)
    (s₀' : Fin m' → Bool) (s₁' : Fin n' → Bool) (c : Cosp (Fin m) (Fin n))
    (c' : Cosp (Fin m') (Fin n')) (x : c.S) :
    nSrc (Fin.append s₀ s₀') (Fin.append s₁ s₁') (tensorCosp c c') (Sum.inl x) =
      nSrc s₀ s₁ c x ∧
    nSnk (Fin.append s₀ s₀') (Fin.append s₁ s₁') (tensorCosp c c') (Sum.inl x) =
      nSnk s₀ s₁ c x := by
  simp only [nSrc, nSnk, card_filter_fin_add]
  simp [tensorCosp, Cosp.relabel, Cosp.tensor]

theorem nSrc_tensor_inr {m' n' : ℕ} (s₀ : Fin m → Bool) (s₁ : Fin n → Bool)
    (s₀' : Fin m' → Bool) (s₁' : Fin n' → Bool) (c : Cosp (Fin m) (Fin n))
    (c' : Cosp (Fin m') (Fin n')) (x : c'.S) :
    nSrc (Fin.append s₀ s₀') (Fin.append s₁ s₁') (tensorCosp c c') (Sum.inr x) =
      nSrc s₀' s₁' c' x ∧
    nSnk (Fin.append s₀ s₀') (Fin.append s₁ s₁') (tensorCosp c c') (Sum.inr x) =
      nSnk s₀' s₁' c' x := by
  simp only [nSrc, nSnk, card_filter_fin_add]
  simp [tensorCosp, Cosp.relabel, Cosp.tensor]

theorem IsMatching.tensor {m' n' : ℕ} {s₀ : Fin m → Bool} {s₁ : Fin n → Bool}
    {s₀' : Fin m' → Bool} {s₁' : Fin n' → Bool} {c : Cosp (Fin m) (Fin n)}
    {c' : Cosp (Fin m') (Fin n')} (hc : IsMatching s₀ s₁ c) (hc' : IsMatching s₀' s₁' c') :
    IsMatching (Fin.append s₀ s₀') (Fin.append s₁ s₁') (tensorCosp c c') := by
  refine ⟨by simp [tensorCosp, Cosp.relabel, Cosp.tensor, hc.1, hc'.1]; rfl, ?_⟩
  rintro (x | x)
  · rw [(nSrc_tensor_inl s₀ s₁ s₀' s₁' c c' x).1, (nSrc_tensor_inl s₀ s₁ s₀' s₁' c c' x).2]
    exact hc.2 x
  · rw [(nSrc_tensor_inr s₀ s₁ s₀' s₁' c c' x).1, (nSrc_tensor_inr s₀ s₁ s₀' s₁' c c' x).2]
    exact hc'.2 x

/-- The disjoint union of representatives. -/
def SRep.tensor {Y₀ Y₁ Y₀' Y₁' : SObj} (W : SRep Y₀ Y₁) (W' : SRep Y₀' Y₁') :
    SRep (Y₀.tensor Y₀') (Y₁.tensor Y₁') :=
  SRep.ofCosp (tensorCosp W.toCosp W'.toCosp) (W.isMatching.tensor W'.isMatching)

theorem tensorCosp_id (m' : ℕ) :
    (tensorCosp (Cosp.id (Fin m)) (Cosp.id (Fin m'))).Rel (Cosp.id (Fin (m + m'))) :=
  Cosp.rel_of_equiv _ _ finSumFinEquiv (fun a => by
      simp only [tensorCosp, Cosp.relabel, Cosp.tensor, Cosp.id, Function.comp_apply,
        Sum.map_id_id, id]
      exact Equiv.apply_symm_apply _ _) (fun a => by
      simp only [tensorCosp, Cosp.relabel, Cosp.tensor, Cosp.id, Function.comp_apply,
        Sum.map_id_id, id]
      exact Equiv.apply_symm_apply _ _)
    (by simp [tensorCosp, Cosp.relabel, Cosp.tensor, Cosp.id])

theorem relabel_comp {A B C A' B' C' : Type} (c : Cosp A B) (d : Cosp B C) (α : A' → A)
    (β : B' ≃ B) (γ : C' → C) :
    ((c.relabel α β).comp (d.relabel β γ)).Rel ((c.comp d).relabel α γ) := by
  refine Cosp.rel_of _ _ (Quot.map _root_.id ?_) (Quot.map _root_.id ?_) ?_ ?_
    (fun _ => rfl) (fun _ => rfl) ?_
  · rintro _ _ ⟨b⟩; exact Glue.mk (β b)
  · rintro _ _ ⟨b⟩
    convert Glue.mk (c := c.relabel α β) (d := d.relabel β γ) (β.symm b) using 2
    simp [Cosp.relabel]
  · rintro ⟨x⟩; rfl
  · rintro ⟨x⟩; rfl
  · simp only [Cosp.comp, Cosp.relabel, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]; rfl

/-- The cylinder of a sign-preserving bijection: its graph. -/
def grRep {Y Y' : SObj} (σ : Fin Y.1 ≃ Fin Y'.1) (hσ : ∀ a, Y'.2 (σ a) = Y.2 a) : SRep Y Y' :=
  SRep.ofCosp (Cosp.graph σ) (isMatching_graph Y.2 Y'.2 σ hσ)

/-- The disjoint union of two bijections of `Fin`, reindexed along `finSumFinEquiv`. -/
def sumFin {m' n' : ℕ} (σ : Fin m ≃ Fin n) (τ : Fin m' ≃ Fin n') : Fin (m + m') ≃ Fin (n + n') :=
  finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)

theorem sumFin_sign {Y₀ Y₁ Y₀' Y₁' : SObj} (σ : Fin Y₀.1 ≃ Fin Y₁.1)
    (τ : Fin Y₀'.1 ≃ Fin Y₁'.1) (hσ : ∀ a, Y₁.2 (σ a) = Y₀.2 a)
    (hτ : ∀ a, Y₁'.2 (τ a) = Y₀'.2 a) (a : Fin (Y₀.1 + Y₀'.1)) :
    (Y₁.tensor Y₁').2 (sumFin σ τ a) = (Y₀.tensor Y₀').2 a := by
  refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
    simp [sumFin, hσ, hτ]

theorem assoc_sign (X Y Z : SObj) (i : Fin (X.1 + Y.1 + Z.1)) :
    (X.tensor (Y.tensor Z)).2 (finCongr (Nat.add_assoc X.1 Y.1 Z.1) i) =
      ((X.tensor Y).tensor Z).2 i := by
  simp only [SObj.tensor, Fin.append_assoc, Function.comp_apply]; rfl

/-- The empty sign sequence, the unit of `⊔`. -/
abbrev SObj.unit : SObj := ⟨0, Fin.elim0⟩

/-- The object `+`. -/
abbrev plus : SObj := ⟨1, fun _ => true⟩

/-- The object `(+, -, +)`. -/
abbrev pmp : SObj := ⟨3, ![true, false, true]⟩

/-- The empty object. -/
abbrev empty : SObj := ⟨0, Fin.elim0⟩

/-- The object `(+, -)`. -/
abbrev pm : SObj := ⟨2, ![true, false]⟩

open Finset in
theorem isMatching_of_decide {m n : ℕ} (s₀ : Fin m → Bool) (s₁ : Fin n → Bool) (k : ℕ)
    (i : Fin m → Fin k) (o : Fin n → Fin k)
    (h : ∀ x : Fin k, (#{a | s₀ a = true ∧ i a = x} + #{b | s₁ b = false ∧ o b = x} =
      #{a | s₀ a = false ∧ i a = x} + #{b | s₁ b = true ∧ o b = x}) ∧
      #{a | s₀ a = true ∧ i a = x} + #{b | s₁ b = false ∧ o b = x} ≤ 1) :
    IsMatching s₀ s₁ ⟨Fin k, i, o, 0⟩ := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [nSrc, nSnk]
  convert h x using 0

/-- The left half of the zigzag: the identity of `+` beside the cup `∅ → (-, +)`. -/
def snakeA : SRep plus pmp :=
  ⟨2, ![0], ![0, 1, 1], isMatching_of_decide _ _ _ _ _ (by decide)⟩

/-- The right half of the zigzag: the cap `(+, -) → ∅` beside the identity of `+`. -/
def snakeB : SRep pmp plus :=
  ⟨2, ![0, 0, 1], ![1], isMatching_of_decide _ _ _ _ _ (by decide)⟩

/-- The circle `∅ → ∅`. -/
def circle : SRep empty empty :=
  ⟨1, Fin.elim0, Fin.elim0, isMatching_of_decide _ _ _ _ _ (by decide)⟩

/-- The cup `∅ → (+, -)`. -/
def cup : SRep empty pm :=
  ⟨1, Fin.elim0, ![0, 0], isMatching_of_decide _ _ _ _ _ (by decide)⟩

theorem sumFin_val {m n m' n' : ℕ} (σ : Fin m ≃ Fin n) (τ : Fin m' ≃ Fin n')
    (i : Fin (m + m')) : (sumFin σ τ i : ℕ) =
      if h : (i : ℕ) < m then (σ ⟨i, h⟩ : ℕ) else n + τ ⟨i - m, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp [sumFin]
  · simp [sumFin]

theorem tri_eq (x y : ℕ) :
    (finCongr (Nat.add_assoc x 0 y)).trans
      (sumFin (Equiv.refl (Fin x)) (finCongr (Nat.zero_add y))) =
      sumFin (finCongr (Nat.add_zero x)) (Equiv.refl (Fin y)) := by
  ext i
  simp only [Equiv.trans_apply, sumFin_val, finCongr_apply, Fin.val_cast, Equiv.refl_apply]
  split_ifs <;> simp_all

theorem assoc_equiv (a b c : ℕ) : finCongr (Nat.add_assoc a b c) =
    (finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin c)))).trans
      ((Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).trans
        (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)) := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left x => simp
    | right y => simp
  | right z => simp [Nat.add_assoc]

theorem left_equiv (n : ℕ) : finCongr (Nat.zero_add n) =
    (finSumFinEquiv.symm.trans
      ((Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0)).symm.sumCongr (Equiv.refl (Fin n)))).trans
      (Equiv.emptySum PEmpty.{1} (Fin n)) := by
  ext i
  induction i using Fin.addCases with
  | left j => exact j.elim0
  | right b =>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply, Equiv.emptySum_apply_inr, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, zero_add]

theorem right_equiv (n : ℕ) : finCongr (Nat.add_zero n) =
    (finSumFinEquiv.symm.trans
      ((Equiv.refl (Fin n)).sumCongr (Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0)).symm)).trans
      (Equiv.sumEmpty (Fin n) PEmpty.{1}) := by
  ext i
  induction i using Fin.addCases with
  | left j =>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, Equiv.sumEmpty_apply_inl, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd]
  | right b => exact b.elim0

theorem isCompl_range_comp {α β γ : Type} (e : α ⊕ β ≃ γ) :
    IsCompl (Set.range (e ∘ Sum.inl)) (Set.range (e ∘ Sum.inr)) := by
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun x => ?_)⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact Sum.inr_ne_inl (e.injective h)
  · rcases h : e.symm x with a | a
    · exact Or.inl ⟨a, by simp [← h]⟩
    · exact Or.inr ⟨a, by simp [← h]⟩

theorem isCompl_castAdd_natAdd (m n : ℕ) :
    IsCompl (Set.range (Fin.castAdd n : Fin m → Fin (m + n))) (Set.range (Fin.natAdd m)) := by
  have h := isCompl_range_comp (finSumFinEquiv (m := m) (n := n))
  rwa [show ⇑finSumFinEquiv ∘ Sum.inl = Fin.castAdd n from funext finSumFinEquiv_apply_left,
    show ⇑finSumFinEquiv ∘ Sum.inr = Fin.natAdd m from funext finSumFinEquiv_apply_right] at h

section

variable {Y₀ Y₁ Y₀' Y₁' : SObj} (W : SRep Y₀ Y₁) (W' : SRep Y₀' Y₁')

theorem tensor_i_inl : (Finite.equivFin (tensorCosp W.toCosp W'.toCosp).S ∘ Sum.inl) ∘ W.i =
    (SRep.tensor W W').i ∘ Fin.castAdd Y₀'.1 :=
  funext fun x => congrArg (Finite.equivFin _)
    (congrArg (Sum.map W.i W'.i) (finSumFinEquiv_symm_apply_castAdd x)).symm

theorem tensor_i_inr : (Finite.equivFin (tensorCosp W.toCosp W'.toCosp).S ∘ Sum.inr) ∘ W'.i =
    (SRep.tensor W W').i ∘ Fin.natAdd Y₀.1 :=
  funext fun x => congrArg (Finite.equivFin _)
    (congrArg (Sum.map W.i W'.i) (finSumFinEquiv_symm_apply_natAdd x)).symm

theorem tensor_o_inl : (Finite.equivFin (tensorCosp W.toCosp W'.toCosp).S ∘ Sum.inl) ∘ W.o =
    (SRep.tensor W W').o ∘ Fin.castAdd Y₁'.1 :=
  funext fun x => congrArg (Finite.equivFin _)
    (congrArg (Sum.map W.o W'.o) (finSumFinEquiv_symm_apply_castAdd x)).symm

theorem tensor_o_inr : (Finite.equivFin (tensorCosp W.toCosp W'.toCosp).S ∘ Sum.inr) ∘ W'.o =
    (SRep.tensor W W').o ∘ Fin.natAdd Y₁.1 :=
  funext fun x => congrArg (Finite.equivFin _)
    (congrArg (Sum.map W.o W'.o) (finSumFinEquiv_symm_apply_natAdd x)).symm

end

section

variable (a b c : ℕ)

theorem assoc_inl_inl (x : Fin a) :
    finCongr (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b x)) = Fin.castAdd (b + c) x :=
  Fin.ext (by simp)

theorem assoc_inr (z : Fin c) :
    finCongr (Nat.add_assoc a b c) (Fin.natAdd (a + b) z) = Fin.natAdd a (Fin.natAdd b z) :=
  Fin.ext (by simp [Nat.add_assoc])

theorem assoc_inl_inr (y : Fin b) :
    finCongr (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a y)) =
      Fin.natAdd a (Fin.castAdd c y) :=
  Fin.ext (by simp)

theorem left_inr (x : Fin a) : finCongr (Nat.zero_add a) (Fin.natAdd 0 x) = x :=
  Fin.ext (by simp)

theorem right_inl (x : Fin a) : finCongr (Nat.add_zero a) (Fin.castAdd 0 x) = x :=
  Fin.ext (by simp)

end

end BordismSkeleton.Signed
