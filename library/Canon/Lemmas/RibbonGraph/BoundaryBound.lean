import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Lemmas.Graph.Components
import Canon.Lemmas.Graph.RankDeletionContraction
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.SwapCycles
import Canon.Lemmas.StateCircles.Basic

/-!
# Components and boundary circles of spanning subgraphs of a ribbon graph

* `Combinatorics.RibbonGraph.numComponentsOn_eq_card`: the components as classes of vertices.
* `Combinatorics.RibbonGraph.rank_add_numComponentsOn`: rank and components add up to the number
  of vertices.
* `Combinatorics.RibbonGraph.even_exponent`: `k + n - bc` is even.
* `Combinatorics.RibbonGraph.numBoundary_add_card_le`: a spanning subgraph with `f` edges and `k`
  components has at most `f + 2 k - |V|` boundary circles: its genus is not negative.
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- The components of a spanning subgraph are the classes of vertices under the linking by the
half-edges of its edges. -/
theorem card_linkClasses (F : Set G.Edge) :
    Nat.card (Quotient (Relation.EqvGen.setoid fun u v : G.underlyingGraph.vertexSet =>
        ∃ e ∈ F, G.underlyingGraph.IsLink e u v)) =
      Nat.card (Quotient (Relation.EqvGen.setoid fun u v : V =>
        ∃ h, G.edgeOf h ∈ F ∧ G.vert h = u ∧ G.vert (G.flip h) = v)) := by
  refine Relation.natCard_quotient_eqvGen_congr (Equiv.Set.univ V) ?_ ?_
  · rintro x x' ⟨e, he, h, rfl, hu, hv⟩
    exact Relation.EqvGen.rel _ _ ⟨h, he, hu, hv⟩
  · rintro y y' ⟨h, he, hu, hv⟩
    exact Relation.EqvGen.rel _ _ ⟨G.edgeOf h, he, h, rfl, hu, hv⟩

/-- The number of components of a spanning subgraph is the number of classes of vertices linked
by its edges. -/
theorem numComponentsOn_eq_card (F : Set G.Edge) :
    G.numComponentsOn F = Nat.card (Quotient (Relation.EqvGen.setoid fun u v : V =>
      ∃ h, G.edgeOf h ∈ F ∧ G.vert h = u ∧ G.vert (G.flip h) = v)) := by
  have hV : G.underlyingGraph.vertexSet.ncard = Nat.card V := Set.ncard_univ V
  rw [numComponentsOn, Graph.rank, hV, G.card_linkClasses F]
  have hle : Nat.card (Quotient (Relation.EqvGen.setoid fun u v : V =>
      ∃ h, G.edgeOf h ∈ F ∧ G.vert h = u ∧ G.vert (G.flip h) = v)) ≤ Nat.card V :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  omega

/-- The rank of a spanning subgraph and its number of components add up to the number of
vertices. -/
theorem rank_add_numComponentsOn (F : Set G.Edge) :
    G.underlyingGraph.rank F + G.numComponentsOn F = Nat.card V := by
  have hV : G.underlyingGraph.vertexSet.ncard = Nat.card V := Set.ncard_univ V
  have h : G.underlyingGraph.rank F ≤ Nat.card V := by
    rw [Graph.rank, hV]
    exact Nat.sub_le _ _
  rw [numComponentsOn]
  omega

/-- The components of the whole ribbon graph are those of its underlying graph. -/
theorem numComponentsB_underlyingGraph :
    G.underlyingGraph.numComponentsB = G.numComponentsOn Set.univ := by
  rw [numComponentsOn_eq_card, ← G.card_linkClasses Set.univ]
  simp [Graph.numComponentsB]

/-- The rank and the nullity of a spanning subgraph add up to its number of edges. -/
theorem nullity_add_rank (F : Set G.Edge) :
    G.underlyingGraph.nullity F + G.underlyingGraph.rank F = F.ncard := by
  have hE : G.underlyingGraph.edgeSet ∩ F = F := Set.univ_inter F
  have h := Graph.rank_le_ncard_edgeSet_inter (G := G.underlyingGraph) (Set.toFinite _)
    (Set.toFinite _) F
  rw [Graph.nullity]
  rw [hE] at h ⊢
  omega

open Classical in
/-- The exchange of the ends on the edges of a set, at a half-edge. -/
theorem flipOn_apply (F : Set G.Edge) (h : H) :
    G.flipOn F h = if G.edgeOf h ∈ F then G.flip h else h := rfl

/-- Without edges there is one boundary circle for each vertex. -/
theorem numBoundary_empty : G.numBoundary ∅ = Nat.card V := by
  have h1 : G.flipOn ∅ = 1 := Equiv.ext fun h => by simp [flipOn_apply]
  have hc : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.next)) = (Set.range G.vert).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_eq_of_bijective
      (Quotient.lift (fun h => (⟨G.vert h, h, rfl⟩ : Set.range G.vert)) fun a b hab =>
        Subtype.ext (Equiv.Perm.SameCycle.rel_of_forall_rel_apply
          (r := fun a b => G.vert a = G.vert b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
          (fun a => (G.vert_next a).symm) hab)) ⟨?_, ?_⟩
    · intro p q
      induction p using Quotient.inductionOn with
      | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
      intro h
      obtain ⟨n, hn⟩ := G.exists_pow_next_eq a b (congrArg Subtype.val h)
      exact Quotient.sound (show G.next.SameCycle a b from ⟨n, by rw [zpow_natCast, hn]⟩)
    · rintro ⟨_, a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
  rw [numBoundary, h1, mul_one, hc]
  exact Set.ncard_add_ncard_compl _

/-- Following the boundary of a spanning subgraph stays in one of its components. -/
theorem eqvGen_vert_of_sameCycle (F : Set G.Edge) {a b : H}
    (h : (G.next * G.flipOn F).SameCycle a b) :
    Relation.EqvGen (fun u v : V => ∃ h, G.edgeOf h ∈ F ∧ G.vert h = u ∧ G.vert (G.flip h) = v)
      (G.vert a) (G.vert b) := by
  refine Equiv.Perm.SameCycle.rel_of_forall_rel_apply
    (r := fun x y => Relation.EqvGen _ (G.vert x) (G.vert y))
    ⟨fun x => Relation.EqvGen.refl _, Relation.EqvGen.symm _ _,
      Relation.EqvGen.trans _ _ _⟩ (fun x => ?_) h
  rw [Equiv.Perm.mul_apply, G.vert_next, flipOn_apply]
  by_cases hx : G.edgeOf x ∈ F
  · rw [if_pos hx]
    exact Relation.EqvGen.rel _ _ ⟨x, hx, rfl, rfl⟩
  · rw [if_neg hx]
    exact Relation.EqvGen.refl _

open Classical in
/-- A band more: its two ends are exchanged as well. -/
theorem flipOn_insert {F : Finset G.Edge} {h₀ : H} (he : G.edgeOf h₀ ∉ F) :
    G.flipOn ↑(insert (G.edgeOf h₀) F) = G.flipOn ↑F * Equiv.swap h₀ (G.flip h₀) := by
  have hmem : ∀ x, G.edgeOf x = G.edgeOf h₀ → x = h₀ ∨ x = G.flip h₀ := fun x hx => by
    rcases (Quotient.exact hx : h₀ = x ∨ h₀ = G.flip x) with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by rw [h, G.flip_flip])
  ext x
  rw [Equiv.Perm.mul_apply, flipOn_apply, flipOn_apply, Finset.mem_coe, Finset.mem_coe]
  by_cases hx : G.edgeOf x = G.edgeOf h₀
  · rcases hmem x hx with rfl | rfl
    · rw [Equiv.swap_apply_left, G.edgeOf_flip, if_pos (Finset.mem_insert_self _ _), if_neg he]
    · rw [Equiv.swap_apply_right, hx, if_pos (Finset.mem_insert_self _ _), if_neg he,
        G.flip_flip]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (by rw [h]))
      (fun h => hx (by rw [h, G.edgeOf_flip]))]
    simp [hx]

open Classical in
/-- Boundary circles, vertices and edges of a spanning subgraph are an even number together. -/
theorem even_numBoundary_add (F : Finset G.Edge) :
    Even (G.numBoundary ↑F + Nat.card V + F.card) := by
  rw [Nat.even_iff]
  induction F using Finset.induction_on with
  | empty => simp [G.numBoundary_empty, ← two_mul]
  | insert e F he ih =>
    obtain ⟨h₀, rfl⟩ : ∃ h, G.edgeOf h = e := Quotient.exists_rep e
    have hne : h₀ ≠ G.flip h₀ := fun h => G.flip_ne h₀ h.symm
    have hc := Finset.card_insert_of_notMem he
    rw [numBoundary] at ih ⊢
    rw [G.flipOn_insert he, ← mul_assoc]
    by_cases hs : (G.next * G.flipOn ↑F).SameCycle h₀ (G.flip h₀)
    · have := Equiv.Perm.card_cycles_mul_swap_of_sameCycle _ hs hne
      omega
    · have := Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle _ hs
      omega

/-- **The genus of a spanning subgraph is not negative.**  With `f` edges and `k` components it
has at most `f + 2 k - |V|` boundary circles. -/
theorem numBoundary_add_card_le (F : Finset G.Edge) :
    G.numBoundary ↑F + Nat.card V ≤ F.card + 2 * G.numComponentsOn ↑F := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hc : G.numComponentsOn ∅ = Nat.card V := by
      rw [numComponentsOn_eq_card,
        show (Relation.EqvGen.setoid fun u v : V =>
          ∃ h, G.edgeOf h ∈ (∅ : Set G.Edge) ∧ G.vert h = u ∧ G.vert (G.flip h) = v) = ⊥ from
          le_bot_iff.1 (Setoid.eqvGen_le fun u v ⟨h, hh, _⟩ => absurd hh (Set.notMem_empty _))]
      exact Nat.card_congr (Setoid.quotientBotEquiv (α := V))
    simp only [Finset.coe_empty, Finset.card_empty, G.numBoundary_empty, hc]
    omega
  | insert e F he ih =>
    obtain ⟨h₀, rfl⟩ : ∃ h, G.edgeOf h = e := Quotient.exists_rep e
    have hne : h₀ ≠ G.flip h₀ := fun h => G.flip_ne h₀ h.symm
    have hmem : ∀ x, G.edgeOf x = G.edgeOf h₀ → x = h₀ ∨ x = G.flip h₀ := fun x hx => by
      rcases (Quotient.exact hx : h₀ = x ∨ h₀ = G.flip x) with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, G.flip_flip])
    have hflip := G.flipOn_insert he
    set R : Setoid V := Relation.EqvGen.setoid fun u v : V =>
      ∃ h, G.edgeOf h ∈ (↑F : Set G.Edge) ∧ G.vert h = u ∧ G.vert (G.flip h) = v with hR
    have hsup : (Relation.EqvGen.setoid fun u v : V =>
        ∃ h, G.edgeOf h ∈ (↑(insert (G.edgeOf h₀) F) : Set G.Edge) ∧ G.vert h = u ∧
          G.vert (G.flip h) = v) = R ⊔ Setoid.ofPair (G.vert h₀) (G.vert (G.flip h₀)) := by
      refine le_antisymm (Setoid.eqvGen_le ?_) (sup_le ?_ ?_)
      · rintro u v ⟨h, hh, rfl, rfl⟩
        have hp := (le_sup_right : Setoid.ofPair (G.vert h₀) (G.vert (G.flip h₀)) ≤
          R ⊔ Setoid.ofPair (G.vert h₀) (G.vert (G.flip h₀))) (Setoid.ofPair_rel _ _)
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hh) with hh | hh
        · rcases hmem h hh with rfl | rfl
          · exact hp
          · rw [G.flip_flip]
            exact Setoid.symm' _ hp
        · exact (le_sup_left : R ≤ R ⊔ Setoid.ofPair (G.vert h₀) (G.vert (G.flip h₀)))
            (Relation.EqvGen.rel _ _ ⟨h, hh, rfl, rfl⟩)
      · exact Setoid.eqvGen_le fun u v ⟨h, hh, h1, h2⟩ => Relation.EqvGen.rel _ _
          ⟨h, Finset.mem_coe.2 (Finset.mem_insert_of_mem hh), h1, h2⟩
      · exact Setoid.eqvGen_le fun u v ⟨h1, h2⟩ => Relation.EqvGen.rel _ _
          ⟨h₀, Finset.mem_coe.2 (Finset.mem_insert_self _ _), h1.symm, h2.symm⟩
    have hk : G.numComponentsOn ↑(insert (G.edgeOf h₀) F) =
        Nat.card (Quotient (R ⊔ Setoid.ofPair (G.vert h₀) (G.vert (G.flip h₀)))) := by
      rw [numComponentsOn_eq_card, hsup]
    have hk0 : G.numComponentsOn ↑F = Nat.card (Quotient R) := numComponentsOn_eq_card G _
    have hc := Finset.card_insert_of_notMem he
    rw [numBoundary] at ih ⊢
    rw [hflip, ← mul_assoc, hk]
    set σ := G.next * G.flipOn ↑F with hσ
    by_cases hR0 : R (G.vert h₀) (G.vert (G.flip h₀))
    · have hq := Setoid.card_quotient_sup_ofPair_of_rel R hR0
      by_cases hs : σ.SameCycle h₀ (G.flip h₀)
      · have := Equiv.Perm.card_cycles_mul_swap_of_sameCycle σ hs hne
        omega
      · have := Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle σ hs
        omega
    · have hq := Setoid.card_quotient_sup_ofPair_of_not_rel R hR0
      have := Equiv.Perm.card_cycles_mul_swap_of_not_sameCycle σ
        (fun hs => hR0 (G.eqvGen_vert_of_sameCycle _ hs))
      omega

/-- The exponent of `z` in the Bollobás–Riordan polynomial is not truncated. -/
theorem numBoundary_le (F : Finset G.Edge) :
    G.numBoundary ↑F ≤ G.numComponentsOn ↑F + G.underlyingGraph.nullity ↑F := by
  have h1 := G.numBoundary_add_card_le F
  have h2 := G.nullity_add_rank ↑F
  have h3 := G.rank_add_numComponentsOn ↑F
  rw [Set.ncard_coe_finset] at h2
  omega

/-- The exponent `k + n - bc` of a spanning subgraph is even: it is twice the genus. -/
theorem even_exponent (F : Finset G.Edge) :
    Even (G.numComponentsOn ↑F + G.underlyingGraph.nullity ↑F - G.numBoundary ↑F) := by
  have h1 := G.numBoundary_le F
  have h2 := G.nullity_add_rank ↑F
  have h3 := G.rank_add_numComponentsOn ↑F
  have h4 := Nat.even_iff.1 (G.even_numBoundary_add F)
  rw [Set.ncard_coe_finset] at h2
  rw [Nat.even_iff]
  omega

end Combinatorics.RibbonGraph
