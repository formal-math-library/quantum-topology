/-
The filtration of diagrams by the trivalent vertices in excess of the legs at some sites.
-/
import Canon.Lemmas.Jacobi.ClosedDeframe
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# The Euler filtration

For a set `A` of sites, the diagrams in which the trivalent vertices exceed the legs at `A` by
at least `p` span a filtration of the space of diagrams.  The relation STU can only raise it: a
merging of two legs adds a vertex and removes a leg.  So it is the same for free legs and for
legs on the skeleton, and stacking adds it.  A connected diagram whose legs at a free colour
outnumber its vertices has two of them at one vertex, so it vanishes.

## Main definitions

* `SkeinStructure.NullType.ExceedsBy A p D`: the condition on a diagram.
* `SkeinStructure.NullType.eulerSpan k κ A p`: the span.

## Main results

* `SkeinStructure.NullType.mul_mem_eulerSpan`: stacking adds the filtration.
* `SkeinStructure.NullType.symmetrization_mem_eulerSpan_iff`: symmetrisation on strands keeps it.
* `SkeinStructure.NullType.connectedSpan_le_eulerSpan`: connected diagrams of degree two or more
  with free legs.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S T : Type}

/-- The trivalent vertices of `D` exceed its legs at the sites of `A` by at least `p`. -/
def ExceedsBy (A : Finset S) (p : ℕ) (D : TangleDiagram S) : Prop :=
  p + ∑ s ∈ A, D.numLegs s ≤ Fintype.card D.V

/-- Merging two legs keeps the excess. -/
theorem ExceedsBy.fuse {A : Finset S} {p : ℕ} {D : TangleDiagram S} (h : ExceedsBy A p D)
    {a b : D.L} (hab : a ≠ b) : ExceedsBy A p (D.fuse a b hab) := by
  classical
  have hs : ∀ s, (D.fuse a b hab).numLegs s ≤ D.numLegs s := fun s => List.length_filterMap_le _ _
  change _ ≤ Fintype.card (Option D.V)
  rw [Fintype.card_option]
  exact le_trans (Nat.add_le_add le_rfl (Finset.sum_le_sum fun s _ => hs s))
    (Nat.le_succ_of_le h)

/-- Reordering the legs at a site keeps the excess. -/
theorem ExceedsBy.setLegs [DecidableEq S] {A : Finset S} {p : ℕ} {D : TangleDiagram S}
    (h : ExceedsBy A p D) (s : S) (m : List D.L) : ExceedsBy A p (D.setLegs s m) := by
  unfold ExceedsBy
  simp only [numLegs_setLegs]
  exact h

/-- The excesses of two stacked diagrams add up. -/
theorem ExceedsBy.stack {A : Finset S} {p q : ℕ} {D E : TangleDiagram S} (hD : ExceedsBy A p D)
    (hE : ExceedsBy A q E) : ExceedsBy A (p + q) (D.stack E) := by
  have hs : ∀ s, (D.stack E).numLegs s = D.numLegs s + E.numLegs s := fun s => by
    change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = _
    rw [List.length_append, List.length_map, List.length_map]
    rfl
  change _ ≤ Fintype.card (D.V ⊕ E.V)
  unfold ExceedsBy at hD hE
  rw [Fintype.card_sum, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib]
  omega

section span

variable (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- The classes of the diagrams with excess at least `p` over the legs at `A` span this
submodule. -/
def eulerSpan (A : Finset S) (p : ℕ) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, ExceedsBy A p D ∧ x = of k κ D}

variable {k κ} {A B : Finset S} {p q : ℕ}

/-- A diagram with enough excess lies in the span. -/
theorem of_mem_eulerSpan {D : TangleDiagram S} (h : ExceedsBy A p D) :
    of k κ D ∈ eulerSpan k κ A p :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- A linear map sends the span into a submodule as soon as it does so on diagrams. -/
theorem eulerSpan_le_comap {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleSpace k κ →ₗ[k] M) {N : Submodule k M}
    (h : ∀ D, ExceedsBy A p D → f (of k κ D) ∈ N) : eulerSpan k κ A p ≤ N.comap f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  exact h D hD

/-- The unit has excess zero. -/
theorem one_mem_eulerSpan [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] :
    (1 : TangleSpace k κ) ∈ eulerSpan k κ A 0 := by
  rw [stack_one_def]
  refine of_mem_eulerSpan (le_of_eq_of_le ?_ (Nat.zero_le _))
  rw [zero_add]
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- **Stacking adds the filtration.** -/
theorem mul_mem_eulerSpan [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    {x y : TangleSpace k κ} (hx : x ∈ eulerSpan k κ A p) (hy : y ∈ eulerSpan k κ A q) :
    x * y ∈ eulerSpan k κ A (p + q) := by
  refine eulerSpan_le_comap (LinearMap.mulRight k y) (N := eulerSpan k κ A (p + q))
    (fun D hD => ?_) hx
  refine eulerSpan_le_comap (LinearMap.mulLeft k (of k κ D)) (N := eulerSpan k κ A (p + q))
    (fun E hE => ?_) hy
  rw [LinearMap.mulLeft_apply, of_mul_of]
  exact of_mem_eulerSpan (hD.stack hE)

end span

section symmetrization

variable [DecidableEq S] {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind}
  {A : Finset S} {p : ℕ}

/-- **Symmetrisation on strands keeps the filtration, in both directions.** -/
theorem symmetrization_mem_eulerSpan_iff {l : List S} (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk)
    {x : TangleSpace k κ} :
    symmetrization k l κ κ' hl h hκ x ∈ eulerSpan k κ' A p ↔ x ∈ eulerSpan k κ A p := by
  refine ⟨fun hx => ?_, fun hx => symmetrization_mem_span hl h hκ (P := ExceedsBy A p)
    (fun _ s m hD _ => hD.setLegs s m) hx⟩
  have h1 := symmetrizationEquiv_symm_mem_span hl h hκ hno (P := ExceedsBy A p)
    (fun _ _ _ _ hpq hD _ _ _ => hD.fuse hpq) hx
  rwa [symmetrizationEquiv_symm_apply_eq hl h hκ hno rfl] at h1

variable {s : S}

end symmetrization

section connected

variable {k : Type*} [Field k] [CharZero k] {κ : S → SiteKind}

/-- A vertex with two legs of one free colour kills a diagram. -/
theorem of_eq_zero_of_two_legs_at {s : S} (hs : κ s = SiteKind.asterisk) (D : TangleDiagram S)
    (v : D.V) {i j : Fin 3} (hij : i ≠ j) {l l' : D.L} (hls : l ∈ D.legs s) (hls' : l' ∈ D.legs s)
    (hl : D.graph.pair (Sum.inl (v, i)) = Sum.inr l)
    (hl' : D.graph.pair (Sum.inl (v, j)) = Sum.inr l') : of k κ D = 0 := by
  classical
  have hfix : ∀ t, t ≠ s → ∀ a ∈ D.legs t, Equiv.swap l l' a = a := fun t ht a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun e => D.legs_disjoint t s ht ha (e ▸ hls))
      fun e => D.legs_disjoint t s ht ha (e ▸ hls')
  have hiso : Iso κ D (D.swapSlots v i j) := by
    refine Iso.of_pair (Equiv.refl _) (Equiv.swap l l') (fun x => ?_) fun t => ?_
    swap
    · change (κ t).SameLegs (D.legs t) ((D.legs t).map (Equiv.swap l l'))
      by_cases ht : t = s
      · subst ht
        rw [hs]
        refine (List.perm_ext_iff_of_nodup (D.legs_nodup t)
          ((D.legs_nodup t).map (Equiv.injective _))).mpr fun a => ?_
        have hmem : ∀ a ∈ D.legs t, Equiv.swap l l' a ∈ D.legs t := fun a ha => by
          rw [Equiv.swap_apply_def]
          split_ifs <;> assumption
        exact ⟨fun ha => List.mem_map.mpr ⟨_, hmem a ha, Equiv.swap_apply_self _ _ _⟩, fun ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact hmem b hb⟩
      · exact SiteKind.SameLegs.of_eq _ (TangleDiagram.map_eq_self (hfix t ht)).symm
    set σ : Equiv.Perm (HalfEdge D.V D.L) := Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) with hσ
    set τ : Equiv.Perm (HalfEdge D.V D.L) := Equiv.swap (Sum.inr l) (Sum.inr l') with hτ
    have he : ∀ y, halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap l l') y = τ y := by
      rintro (⟨w, m⟩ | m)
      · exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
      · change Sum.inr (Equiv.swap l l' m) = τ (Sum.inr m)
        exact Sum.inr_injective.swap_apply l l' m |>.symm
    have h1 : D.graph.pair (Sum.inr l) = Sum.inl (v, i) := by rw [← hl, D.graph.pair_pair]
    have h2 : D.graph.pair (Sum.inr l') = Sum.inl (v, j) := by rw [← hl', D.graph.pair_pair]
    have key : ∀ y, σ (D.graph.pair (σ (τ y))) = τ (D.graph.pair y) := by
      intro y
      by_cases a : y = Sum.inl (v, i)
      · subst a; simp [σ, τ, hl, hl', Equiv.swap_apply_def]
      by_cases b : y = Sum.inl (v, j)
      · subst b; simp [σ, τ, hl, hl', Equiv.swap_apply_def]
      by_cases c : y = Sum.inr l
      · subst c; simp [σ, τ, h1, h2, Equiv.swap_apply_def]
      by_cases d : y = Sum.inr l'
      · subst d; simp [σ, τ, h1, h2, Equiv.swap_apply_def]
      rw [Equiv.swap_apply_of_ne_of_ne c d, Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne]
      all_goals intro h
      all_goals
        first
        | exact a (D.graph.pair.injective (h.trans hl.symm))
        | exact b (D.graph.pair.injective (h.trans hl'.symm))
        | exact c (D.graph.pair.injective (h.trans h1.symm))
        | exact d (D.graph.pair.injective (h.trans h2.symm))
    change σ (D.graph.pair (σ.symm (halfEdgeEquiv _ _ x))) = halfEdgeEquiv _ _ (D.graph.pair x)
    rw [he, he, Equiv.symm_swap]
    exact key x
  have h := of_iso (k := k) hiso
  rw [of_swapSlots D v hij, neg_eq_iff_add_eq_zero, ← two_smul k] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- A connected diagram with a vertex and more legs at one free colour than vertices
vanishes. -/
theorem of_eq_zero_of_card_lt_numLegs {s : S} (hs : κ s = SiteKind.asterisk) (D : TangleDiagram S)
    (hc : D.graph.Connected) (v : D.V) (h : Fintype.card D.V < D.numLegs s) : of k κ D = 0 := by
  classical
  have hv : ∀ l : D.L, ∃ x : D.V × Fin 3, D.graph.pair (Sum.inr l) = Sum.inl x := fun l => by
    rcases e : D.graph.pair (Sum.inr l) with x | l'
    · exact ⟨x, rfl⟩
    · exact absurd e (pair_inr_ne_inr_of_connected hc v l l')
  choose x hx using hv
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (D.legs s).length => (x ((D.legs s).get a)).1)
    (by rw [Fintype.card_fin]; exact h)
  have hne' : (D.legs s).get a ≠ (D.legs s).get b := fun e =>
    hne ((D.legs_nodup s).injective_get e)
  refine of_eq_zero_of_two_legs_at hs D (x ((D.legs s).get a)).1
    (i := (x ((D.legs s).get a)).2) (j := (x ((D.legs s).get b)).2) (fun e => hne' ?_)
    (List.get_mem _ a) (List.get_mem _ b) ?_ ?_
  · exact Sum.inr_injective (D.graph.pair.injective
      ((hx _).trans ((congrArg Sum.inl (Prod.ext he e)).trans (hx _).symm)))
  · rw [Prod.mk.eta, ← hx, D.graph.pair_pair]
  · rw [he, Prod.mk.eta, ← hx, D.graph.pair_pair]

/-- A connected diagram without vertices has degree one. -/
theorem nonempty_vertices_of_two_le_degree {D : TangleDiagram S} (hc : D.graph.Connected)
    (hd : 2 ≤ D.degree) : Nonempty D.V := by
  classical
  by_contra hV
  rw [not_nonempty_iff] at hV
  obtain ⟨v | l⟩ := hc.1
  · exact hV.elim v
  let P : D.V ⊕ D.L → Prop := fun b =>
    b = Sum.inr l ∨ b = Diagram.vertexOf (D.graph.pair (Sum.inr l))
  have hclosed : ∀ b, D.graph.Linked (Sum.inr l) b → P b := fun b hb => by
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      obtain ⟨z, hz, hz'⟩ := hadj
      rcases z with ⟨u, -⟩ | m
      · exact hV.elim u
      rcases ih with e | e
      · rw [← hz'] at *
        obtain rfl : m = l := Sum.inr_injective (hz.trans e)
        exact Or.inr rfl
      · rcases hp : D.graph.pair (Sum.inr l) with ⟨u, -⟩ | l'
        · exact hV.elim u
        rw [hp] at e
        obtain rfl : m = l' := Sum.inr_injective (hz.trans e)
        rw [← hp, D.graph.pair_pair] at hz'
        exact Or.inl hz'.symm
  have hle : (Finset.univ : Finset (D.V ⊕ D.L)) ⊆
      {Sum.inr l, Diagram.vertexOf (D.graph.pair (Sum.inr l))} := fun b _ => by
    simpa [P] using hclosed b (hc.2 _ b)
  have hcard := (Finset.card_le_card hle).trans Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_sum] at hcard
  unfold TangleDiagram.degree at hd
  omega

variable [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

open LoopExpansion.ColouredPrimitive in
/-- **Connected diagrams of degree two or more with free legs** have at least as
many vertices as legs at a colour. -/
theorem connectedSpan_le_eulerSpan {s : S} (hs : κ s = SiteKind.asterisk) {d : ℕ} (hd : 2 ≤ d) :
    connectedSpan k κ d ≤ eulerSpan k κ {s} 0 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hc, rfl, rfl⟩
  obtain ⟨v⟩ := nonempty_vertices_of_two_le_degree hc hd
  by_cases h : Fintype.card D.V < D.numLegs s
  · rw [of_eq_zero_of_card_lt_numLegs hs D hc v h]
    exact Submodule.zero_mem _
  · exact of_mem_eulerSpan (by simpa [ExceedsBy] using Nat.le_of_not_lt h)

omit [CharZero k] in
open LoopExpansion.ColouredPrimitive in
/-- Connected diagrams of degree two or more have a trivalent vertex. -/
theorem connectedSpan_le_eulerSpan_one {d : ℕ} (hd : 2 ≤ d) :
    connectedSpan k κ d ≤ eulerSpan k κ ∅ 1 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hc, rfl, rfl⟩
  exact of_mem_eulerSpan (by
    simpa [ExceedsBy, Nat.one_le_iff_ne_zero, Fintype.card_eq_zero_iff] using
      nonempty_vertices_of_two_le_degree hc hd)

end connected

end SkeinStructure.NullType

end
