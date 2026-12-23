import Canon.Models.WeightedCospan.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

namespace BordismSkeleton

open Finsupp

variable {A B C : Type}

section GraphLemma

open SimpleGraph

/-- The simple graph on `V` with an edge `s e — t e` for each `e`. -/
def edgeGraph {V E : Type} (s t : E → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun e => s(s e, t e))

/-- Graph lemma: a component with `v` vertices joined through `e` edges has `v ≤ e + 1`. -/
theorem graph_lemma {V E : Type} [Finite V] [Finite E] (s t : E → V) (hst : ∀ e, s e ≠ t e)
    (C : (edgeGraph s t).ConnectedComponent) :
    Nat.card C.supp ≤ Nat.card {e : E // (edgeGraph s t).connectedComponentMk (s e) = C} + 1 := by
  have h := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  refine h.trans (Nat.add_le_add_right ?_ 1)
  refine Nat.card_le_card_of_surjective
    (fun e => ⟨s(⟨s e.1, ?_⟩, ⟨t e.1, ?_⟩), ?_⟩) ?_
  · exact e.2
  · show (edgeGraph s t).connectedComponentMk (t e.1) = C
    exact ((ConnectedComponent.eq.mpr (Adj.reachable (by
      simp only [edgeGraph, fromEdgeSet_adj, Set.mem_range]
      exact ⟨⟨e.1, rfl⟩, hst e.1⟩))).symm).trans e.2
  · show (edgeGraph s t).Adj _ _
    simp only [edgeGraph, fromEdgeSet_adj, Set.mem_range]
    exact ⟨⟨e.1, rfl⟩, hst e.1⟩
  · rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | h u v =>
      have hadj : (edgeGraph s t).Adj u v := hx
      simp only [edgeGraph, fromEdgeSet_adj, Set.mem_range] at hadj
      obtain ⟨⟨e, he⟩, -⟩ := hadj
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨e, by rw [h1]; exact u.2⟩, ?_⟩
        apply Subtype.ext
        show s(⟨s e, _⟩, ⟨t e, _⟩) = s(u, v)
        exact congrArg₂ (fun a b => s(a, b)) (Subtype.ext h1) (Subtype.ext h2)
      · refine ⟨⟨e, by rw [h1]; exact v.2⟩, ?_⟩
        apply Subtype.ext
        show s(⟨s e, _⟩, ⟨t e, _⟩) = s(u, v)
        exact (congrArg₂ (fun a b => s(a, b)) (Subtype.ext h1) (Subtype.ext h2)).trans
          Sym2.eq_swap

end GraphLemma

/-- Kock's condition: each component `s` has weight `2 g s + #in s + #out s - 2` (that is,
`-χ`) for a genus `g s : ℕ`. Here `#in s` and `#out s` are `Nat.card` of the fibres of `c.i` and
`c.o` over `s`. Only the apex is required to be finite; the leg types `A` and `B` may be infinite,
and an infinite fibre then counts as `0`, so degenerate cospans such as `ℕ → Unit ← ∅` of weight
`-2` satisfy the condition with genus `0`. `KRep` uses `Fin m` and `Fin n` as leg types. -/
def Cosp.IsSurface (c : Cosp A B) : Prop :=
  ∃ g : c.S → ℕ, ∀ s, c.w s =
    2 * (g s : ℤ) + Nat.card {a // c.i a = s} + Nat.card {b // c.o b = s} - 2

theorem Cosp.IsSurface.of_rel {c d : Cosp A B} (h : c.Rel d) (hc : c.IsSurface) :
    d.IsSurface := by
  obtain ⟨e, hi, ho, hw⟩ := h
  obtain ⟨g, hg⟩ := hc
  refine ⟨fun s => g (e.symm s), fun s => ?_⟩
  have h1 : Nat.card {a // c.i a = e.symm s} = Nat.card {a // d.i a = s} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a => by rw [← hi, e.eq_symm_apply])
  have h2 : Nat.card {b // c.o b = e.symm s} = Nat.card {b // d.o b = s} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b => by rw [← ho, e.eq_symm_apply])
  rw [← h1, ← h2, ← hg, ← hw, mapDomain_equiv_apply]

theorem Cosp.isSurface_id (A : Type) [Finite A] : (Cosp.id A).IsSurface :=
  ⟨fun _ => 0, fun s => by
    have h : Nat.card {a : A // a = s} = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨⟨s, rfl⟩, fun ⟨_, ha⟩ => Subtype.ext ha⟩
    change (0 : A →₀ ℤ) s =
      _ + (Nat.card {a : A // a = s} : ℤ) + Nat.card {a : A // a = s} - 2
    rw [h]; rfl⟩

open SimpleGraph

theorem sum_card_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (P : β → Prop) [DecidablePred P] :
    ∑ y ∈ Finset.univ.filter P, Nat.card {a // f a = y} =
      (Finset.univ.filter fun a => P (f a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)
    (fun a ha => by simpa using ha)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  constructor
  · rintro rfl; exact ⟨hy, rfl⟩
  · exact fun h => h.2

theorem mapDomain_apply_sum {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (v : α →₀ ℤ)
    (b : β) : v.mapDomain f b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), v a := by
  classical
  rw [mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [single_apply]

/-- The gluing graph of `c` and `d`: an edge `inl (c.o b) — inr (d.i b)` for each `b`. -/
def glueGraph (c : Cosp A B) (d : Cosp B C) : SimpleGraph (c.S ⊕ d.S) :=
  edgeGraph (fun b => Sum.inl (c.o b)) (fun b => Sum.inr (d.i b))

/-- The component of the gluing graph of a class of the gluing relation. -/
def glueToComp (c : Cosp A B) (d : Cosp B C) :
    Quot (Glue c d) → (glueGraph c d).ConnectedComponent :=
  Quot.lift (glueGraph c d).connectedComponentMk fun _ _ h => by
    obtain ⟨b⟩ := h
    refine ConnectedComponent.eq.mpr (Adj.reachable ?_)
    simp only [glueGraph, edgeGraph, fromEdgeSet_adj, Set.mem_range]
    exact ⟨⟨b, rfl⟩, Sum.inl_ne_inr⟩

/-- The class of the gluing relation of a component of the gluing graph. -/
def compToGlue (c : Cosp A B) (d : Cosp B C) :
    (glueGraph c d).ConnectedComponent → Quot (Glue c d) :=
  Quot.lift (Quot.mk _) fun x y h => by
    have h' := (reachable_iff_reflTransGen x y).mp h
    clear h
    induction h' with
    | refl => rfl
    | tail _ hadj ih =>
      rw [ih]
      simp only [glueGraph, edgeGraph, fromEdgeSet_adj, Set.mem_range] at hadj
      obtain ⟨⟨b, hb⟩, -⟩ := hadj
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Quot.sound (Glue.mk b)
      · exact (Quot.sound (Glue.mk b)).symm

theorem mk_eq_iff (c : Cosp A B) (d : Cosp B C) (x : c.S ⊕ d.S) (q : Quot (Glue c d)) :
    Quot.mk _ x = q ↔ (glueGraph c d).connectedComponentMk x = glueToComp c d q := by
  constructor
  · rintro rfl; rfl
  · intro h
    have h' := congrArg (compToGlue c d) h
    induction q using Quot.ind
    exact h'

/-- Kock's condition is closed under composition: a glued component has genus the sum of the
genera plus the first Betti number of its gluing graph (nonnegative by `graph_lemma`). -/
theorem Cosp.IsSurface.comp [Finite A] [Finite B] [Finite C] {c : Cosp A B} {d : Cosp B C}
    (hc : c.IsSurface) (hd : d.IsSurface) : (c.comp d).IsSurface := by
  classical
  obtain ⟨g, hg⟩ := hc
  obtain ⟨g', hg'⟩ := hd
  have := Fintype.ofFinite A; have := Fintype.ofFinite B; have := Fintype.ofFinite C
  have := Fintype.ofFinite c.S; have := Fintype.ofFinite d.S
  set π : c.S ⊕ d.S → Quot (Glue c d) := Quot.mk _ with hπ
  have hglue : ∀ b, π (Sum.inl (c.o b)) = π (Sum.inr (d.i b)) := fun b => Quot.sound (Glue.mk b)
  refine ⟨fun q => ∑ x ∈ Finset.univ.filter (fun x => π x = q), Sum.elim g g' x +
    (Finset.univ.filter fun b => π (Sum.inl (c.o b)) = q).card + 1 -
    (Finset.univ.filter fun x => π x = q).card, fun q => ?_⟩
  change Quot (Glue c d) at q
  have hbd : (Finset.univ.filter fun x => π x = q).card ≤
      (Finset.univ.filter fun b => π (Sum.inl (c.o b)) = q).card + 1 := by
    have h := graph_lemma (fun b => (Sum.inl (c.o b) : c.S ⊕ d.S)) (fun b => Sum.inr (d.i b))
      (fun _ => Sum.inl_ne_inr) (glueToComp c d q)
    have e1 : Nat.card (glueToComp c d q).supp = (Finset.univ.filter fun x => π x = q).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [ConnectedComponent.mem_supp_iff]; exact (mk_eq_iff c d x q).symm)
    have e2 : Nat.card {b // (edgeGraph (fun b => (Sum.inl (c.o b) : c.S ⊕ d.S))
        (fun b => Sum.inr (d.i b))).connectedComponentMk (Sum.inl (c.o b)) = glueToComp c d q} =
        (Finset.univ.filter fun b => π (Sum.inl (c.o b)) = q).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (mk_eq_iff c d _ q).symm)
    rw [← e1, ← e2]; exact h
  have hsum : ∀ {X : Type} [Fintype X] (f : X → ℕ) (P : X → Prop) [DecidablePred P],
      (∑ x ∈ Finset.univ.filter P, (f x : ℤ)) = ((∑ x ∈ Finset.univ.filter P, f x : ℕ) : ℤ) :=
    fun f P _ => by push_cast; rfl
  have F1 : (c.comp d).w q = (∑ s ∈ Finset.univ.filter (fun s => π (Sum.inl s) = q), c.w s) +
      ∑ t ∈ Finset.univ.filter (fun t => π (Sum.inr t) = q), d.w t := by
    show (c.w.mapDomain (fun s => π (Sum.inl s)) + d.w.mapDomain (fun t => π (Sum.inr t)) :
      Quot (Glue c d) →₀ ℤ) q = _
    rw [Finsupp.add_apply, mapDomain_apply_sum, mapDomain_apply_sum]
  have F2 : (∑ s ∈ Finset.univ.filter (fun s => π (Sum.inl s) = q), c.w s) =
      2 * ((∑ s ∈ Finset.univ.filter (fun s => π (Sum.inl s) = q), g s : ℕ) : ℤ) +
      (Finset.univ.filter fun a => π (Sum.inl (c.i a)) = q).card +
      (Finset.univ.filter fun b => π (Sum.inl (c.o b)) = q).card -
      2 * (Finset.univ.filter (fun s => π (Sum.inl s) = q)).card := by
    rw [Finset.sum_congr rfl fun s _ => hg s]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsum, sum_card_fiber]
    push_cast; ring
  have F3 : (∑ t ∈ Finset.univ.filter (fun t => π (Sum.inr t) = q), d.w t) =
      2 * ((∑ t ∈ Finset.univ.filter (fun t => π (Sum.inr t) = q), g' t : ℕ) : ℤ) +
      (Finset.univ.filter fun b => π (Sum.inl (c.o b)) = q).card +
      (Finset.univ.filter fun k => π (Sum.inr (d.o k)) = q).card -
      2 * (Finset.univ.filter (fun t => π (Sum.inr t) = q)).card := by
    rw [Finset.sum_congr rfl fun s _ => hg' s]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsum, sum_card_fiber, hglue]
    push_cast; ring
  have F4 : ∑ x ∈ Finset.univ.filter (fun x => π x = q), Sum.elim g g' x =
      (∑ s ∈ Finset.univ.filter (fun s => π (Sum.inl s) = q), g s) +
      ∑ t ∈ Finset.univ.filter (fun t => π (Sum.inr t) = q), g' t := by
    simp only [Finset.sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have F5 : (Finset.univ.filter fun x => π x = q).card =
      (Finset.univ.filter (fun s => π (Sum.inl s) = q)).card +
      (Finset.univ.filter (fun t => π (Sum.inr t) = q)).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  have F6 : Nat.card {a // (c.comp d).i a = q} =
      (Finset.univ.filter fun a => π (Sum.inl (c.i a)) = q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have F7 : Nat.card {k // (c.comp d).o k = q} =
      (Finset.univ.filter fun k => π (Sum.inr (d.o k)) = q).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [F1, F2, F3, F6, F7, Nat.cast_sub (by omega), F4]
  rw [F5] at hbd ⊢
  push_cast; ring

variable {A' B' : Type}

theorem card_map_inl {S S' : Type} (f : A → S) (f' : A' → S') (s : S) :
    Nat.card {a // Sum.map f f' a = Sum.inl s} = Nat.card {a // f a = s} :=
  (Nat.card_congr (Equiv.ofBijective (fun a : {a // f a = s} =>
    (⟨Sum.inl a.1, by simp [a.2]⟩ : {a // Sum.map f f' a = Sum.inl s}))
    ⟨fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), by
      rintro ⟨(a | a), h⟩
      · exact ⟨⟨a, Sum.inl_injective h⟩, rfl⟩
      · simp at h⟩)).symm

theorem card_map_inr {S S' : Type} (f : A → S) (f' : A' → S') (s : S') :
    Nat.card {a // Sum.map f f' a = Sum.inr s} = Nat.card {a // f' a = s} :=
  (Nat.card_congr (Equiv.ofBijective (fun a : {a // f' a = s} =>
    (⟨Sum.inr a.1, by simp [a.2]⟩ : {a // Sum.map f f' a = Sum.inr s}))
    ⟨fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), by
      rintro ⟨(a | a), h⟩
      · simp at h
      · exact ⟨⟨a, Sum.inr_injective h⟩, rfl⟩⟩)).symm

/-- Kock's condition is closed under disjoint union. -/
theorem Cosp.IsSurface.tensor {c : Cosp A B} {d : Cosp A' B'} (hc : c.IsSurface)
    (hd : d.IsSurface) : (c.tensor d).IsSurface := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨g', hg'⟩ := hd
  refine ⟨Sum.elim g g', ?_⟩
  rintro (s | s)
  · show (c.w.mapDomain Sum.inl + d.w.mapDomain Sum.inr : c.S ⊕ d.S →₀ ℤ) (Sum.inl s) =
      2 * (g s : ℤ) + Nat.card {a // Sum.map c.i d.i a = (Sum.inl s : c.S ⊕ d.S)} +
        Nat.card {b // Sum.map c.o d.o b = (Sum.inl s : c.S ⊕ d.S)} - 2
    rw [card_map_inl, card_map_inl, ← hg s]
    simp [mapDomain_apply Sum.inl_injective, mapDomain_of_notMem_range]
  · show (c.w.mapDomain Sum.inl + d.w.mapDomain Sum.inr : c.S ⊕ d.S →₀ ℤ) (Sum.inr s) =
      2 * (g' s : ℤ) + Nat.card {a // Sum.map c.i d.i a = (Sum.inr s : c.S ⊕ d.S)} +
        Nat.card {b // Sum.map c.o d.o b = (Sum.inr s : c.S ⊕ d.S)} - 2
    rw [card_map_inr, card_map_inr, ← hg' s]
    simp [mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range]

/-- Kock's condition holds for the graph of a bijection. -/
theorem Cosp.isSurface_graph [Finite B] (σ : A ≃ B) : (Cosp.graph σ).IsSurface := by
  refine ⟨fun _ => 0, fun s => ?_⟩
  have h1 : Nat.card {a // (Cosp.graph σ).i a = s} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨σ.symm s, σ.apply_symm_apply s⟩,
      fun ⟨a, ha⟩ => Subtype.ext (by simp [Cosp.graph] at ha ⊢; rw [← ha]; simp)⟩
  have h2 : Nat.card {b // (Cosp.graph σ).o b = s} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨s, rfl⟩, fun ⟨_, ha⟩ => Subtype.ext ha⟩
  rw [h1, h2]; rfl

/-- Kock's condition is invariant under relabelling the legs along bijections. -/
theorem Cosp.IsSurface.relabel {c : Cosp A B} (hc : c.IsSurface) (α : A' ≃ A) (β : B' ≃ B) :
    (c.relabel α β).IsSurface := by
  obtain ⟨g, hg⟩ := hc
  refine ⟨g, fun s => ?_⟩
  have h1 : Nat.card {a // (c.relabel α β).i a = s} = Nat.card {a // c.i a = s} :=
    Nat.card_congr (α.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b // (c.relabel α β).o b = s} = Nat.card {b // c.o b = s} :=
    Nat.card_congr (β.subtypeEquiv fun _ => Iff.rfl)
  rw [h1, h2]; exact hg s

/-- Two cospans whose apexes are single points `s₀`, `t₀` of equal weight are equivalent. -/
theorem Cosp.rel_of_single {c d : Cosp A B} (s₀ : c.S) (t₀ : d.S) (hs : ∀ s, s = s₀)
    (ht : ∀ t, t = t₀) (hw : c.w s₀ = d.w t₀) : c.Rel d := by
  refine ⟨⟨fun _ => t₀, fun _ => s₀, fun s => (hs s).symm, fun t => (ht t).symm⟩,
    fun a => (ht _).symm, fun b => (ht _).symm, ?_⟩
  ext t
  rw [ht t, mapDomain_equiv_apply]
  exact hw

/-- The representatives of Kock's skeleton: cospans `Fin m → S ← Fin n` satisfying Kock's
condition. -/
abbrev KRep (m n : ℕ) : Type 1 := {c : Cosp (Fin m) (Fin n) // c.IsSurface}

/-- The glued representative `W₁ ∘ W₂`. -/
def KRep.comp {l m n : ℕ} (W₁ : KRep l m) (W₂ : KRep m n) : KRep l n :=
  ⟨W₁.1.comp W₂.1, W₁.2.comp W₂.2⟩

/-- The identity representative. -/
def KRep.id (n : ℕ) : KRep n n := ⟨Cosp.id _, Cosp.isSurface_id _⟩

/-- The graph of a bijection `Fin m ≃ Fin n`, a representative of Kock's skeleton. -/
def KRep.graph {m n : ℕ} (e : Fin m ≃ Fin n) : KRep m n :=
  ⟨Cosp.graph e, Cosp.isSurface_graph e⟩

/-- The disjoint union of two representatives, reindexed along `finSumFinEquiv`. -/
def KRep.tensor {m n m' n' : ℕ} (W : KRep m n) (W' : KRep m' n') : KRep (m + m') (n + n') :=
  ⟨(W.1.tensor W'.1).relabel finSumFinEquiv.symm finSumFinEquiv.symm,
    (W.2.tensor W'.2).relabel _ _⟩

/-- The associativity bijection `Fin (a + b + c) ≃ Fin (a + (b + c))`. -/
def assocE (a b c : ℕ) : Fin (a + b + c) ≃ Fin (a + (b + c)) :=
  finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr finSumFinEquiv).trans
      finSumFinEquiv)))

/-- The left unit bijection `Fin (0 + n) ≃ Fin n`. -/
def leftE (n : ℕ) : Fin (0 + n) ≃ Fin n :=
  finSumFinEquiv.symm.trans
    (((Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0)).symm.sumCongr (Equiv.refl _)).trans
      (Equiv.emptySum PEmpty.{1} _))

/-- The right unit bijection `Fin (n + 0) ≃ Fin n`. -/
def rightE (n : ℕ) : Fin (n + 0) ≃ Fin n :=
  finSumFinEquiv.symm.trans
    (((Equiv.refl _).sumCongr (Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0)).symm).trans
      (Equiv.sumEmpty _ PEmpty.{1}))

theorem bijective_castAdd_natAdd (m n : ℕ) :
    Function.Bijective (Sum.elim (Fin.castAdd n) (Fin.natAdd m)) := by
  convert (finSumFinEquiv (m := m) (n := n)).bijective using 1
  ext (x | x) <;> simp

theorem assocE_castAdd_castAdd (a b c : ℕ) (x : Fin a) :
    assocE a b c (Fin.castAdd c (Fin.castAdd b x)) = Fin.castAdd (b + c) x := by simp [assocE]

theorem assocE_natAdd (a b c : ℕ) (x : Fin c) :
    assocE a b c (Fin.natAdd (a + b) x) = Fin.natAdd a (Fin.natAdd b x) := by simp [assocE]

theorem assocE_castAdd_natAdd (a b c : ℕ) (x : Fin b) :
    assocE a b c (Fin.castAdd c (Fin.natAdd a x)) = Fin.natAdd a (Fin.castAdd c x) := by
  simp [assocE]

theorem leftE_natAdd (n : ℕ) (x : Fin n) : leftE n (Fin.natAdd 0 x) = x := by
  simp only [leftE, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.refl_apply, Equiv.emptySum_apply_inr]

theorem rightE_castAdd (n : ℕ) (x : Fin n) : rightE n (Fin.castAdd 0 x) = x := by
  simp only [rightE, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.refl_apply, Equiv.sumEmpty_apply_inl]

/-- The total weight `-χ` of a cospan. -/
def Cosp.tot (c : Cosp A B) : ℤ := c.w.sum fun _ z => z

theorem Cosp.tot_comp (c : Cosp A B) (d : Cosp B C) : (c.comp d).tot = c.tot + d.tot := by
  simp only [Cosp.tot, Cosp.comp]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem Cosp.tot_tensor (c : Cosp A B) (d : Cosp A' B') : (c.tensor d).tot = c.tot + d.tot := by
  simp only [Cosp.tot, Cosp.tensor]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem Cosp.tot_relabel (c : Cosp A B) (α : A' → A) (β : B' → B) :
    (c.relabel α β).tot = c.tot := rfl

theorem Cosp.tot_id (A : Type) [Finite A] : (Cosp.id A).tot = 0 := Finsupp.sum_zero_index

theorem Cosp.tot_graph [Finite B] (σ : A → B) : (Cosp.graph σ).tot = 0 := Finsupp.sum_zero_index

theorem Cosp.tot_conn (m n : ℕ) (w : ℤ) : (Cosp.conn m n w).tot = w := by
  simp [Cosp.tot, Cosp.conn]

theorem Cosp.tot_rel {c d : Cosp A B} (h : c.Rel d) : c.tot = d.tot := by
  obtain ⟨e, -, -, hw⟩ := h
  rw [Cosp.tot, Cosp.tot, ← hw, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem Cosp.w_eq_tot {c : Cosp A B} (s₀ : c.S) (hs : ∀ s, s = s₀) : c.w s₀ = c.tot := by
  rw [Cosp.tot, Finsupp.sum_eq_single s₀ (fun b _ hb => absurd (hs b) hb) (fun _ => rfl)]

/-- A cospan `Fin m → S ← Fin n` with a single component is the connected cospan of its total
weight. -/
theorem Cosp.rel_conn {m n : ℕ} {c : Cosp (Fin m) (Fin n)} (s₀ : c.S) (hs : ∀ s, s = s₀) (w : ℤ)
    (hw : c.tot = w) : c.Rel (Cosp.conn m n w) :=
  Cosp.rel_of_single s₀ () hs (fun _ => rfl)
    (by rw [Cosp.w_eq_tot s₀ hs, hw]; exact Finsupp.single_eq_same.symm)

theorem Cosp.comp_single_right {c : Cosp A B} {d : Cosp B C} (t₀ : d.S) (ht : ∀ t, t = t₀)
    (hc : Function.Surjective c.o) (q : (c.comp d).S) : q = Quot.mk _ (Sum.inr t₀) := by
  induction q using Quot.ind with
  | mk x =>
    rcases x with s | t
    · obtain ⟨b, rfl⟩ := hc s
      rw [← ht (d.i b)]; exact Quot.sound (Glue.mk b)
    · rw [ht t]

theorem Cosp.surjective_tensor_o {c : Cosp A B} {d : Cosp A' B'} (hc : Function.Surjective c.o)
    (hd : Function.Surjective d.o) {A'' B'' : Type} {α : A'' → A ⊕ A'}
    (β : B'' ≃ B ⊕ B') :
    Function.Surjective ((c.tensor d).relabel α β).o :=
  (Sum.map_surjective.mpr ⟨hc, hd⟩).comp β.surjective

/-- The connected representative of genus `g` from `m` to `n` circles. -/
def KRep.conn (m n g : ℕ) : KRep m n :=
  ⟨Cosp.conn m n (2 * g + m + n - 2), ⟨fun _ => g, fun s => by
    cases s
    have h1 : Nat.card {a : Fin m // () = ()} = m := by simp
    have h2 : Nat.card {b : Fin n // () = ()} = n := by simp
    refine Finsupp.single_eq_same.trans ?_
    change _ = 2 * (g : ℤ) + ((Nat.card {a : Fin m // () = ()} : ℕ) : ℤ) +
      ((Nat.card {b : Fin n // () = ()} : ℕ) : ℤ) - 2
    rw [h1, h2]⟩⟩

theorem conn_o_surjective (m n : ℕ) (w : ℤ) [NeZero n] :
    Function.Surjective (Cosp.conn m n w).o := fun _ => ⟨0, rfl⟩

theorem tensor_o_surjective {m n m' n' : ℕ} {W : KRep m n} {W' : KRep m' n'}
    (h : Function.Surjective W.1.o) (h' : Function.Surjective W'.1.o) :
    Function.Surjective (KRep.tensor W W').1.o :=
  Cosp.surjective_tensor_o h h' _

end BordismSkeleton
