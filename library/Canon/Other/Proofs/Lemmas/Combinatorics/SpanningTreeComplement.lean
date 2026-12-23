import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The edges outside a spanning tree

In a connected finite graph, given by the ends of its edges, some of the edges form a spanning
tree; numbering the others, there are as many of these as edges minus vertices plus one.

## Main results

* `Canon.exists_spanningTree_complement`
* `Canon.not_eqvGen_of_bridges`: the tree edges, in any order, each join two classes of the earlier.
-/

namespace Canon

universe u v

/-- In a connected graph, with possible loops and multiple edges, all edges but some, numbered by
`σ`, form a spanning tree: they join any two vertices, and none of them is joined up by the rest.
There are `card E + 1 - card V` others. -/
theorem exists_spanningTree_complement {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (ends : E → V × V)
    (hc : (SimpleGraph.fromRel fun x y => ∃ e, ends e = (x, y)).Connected) :
    ∃ (g : ℕ) (σ : Fin g → E), Function.Injective σ ∧
      g + Fintype.card V = Fintype.card E + 1 ∧
      (∀ x y, Relation.ReflTransGen
        (fun a b => ∃ e, e ∉ Set.range σ ∧ s((ends e).1, (ends e).2) = s(a, b)) x y) ∧
      ∀ e, e ∉ Set.range σ → ¬Relation.ReflTransGen
        (fun a b => ∃ e', e' ∉ Set.range σ ∧ e' ≠ e ∧ s((ends e').1, (ends e').2) = s(a, b))
        (ends e).1 (ends e).2 := by
  classical
  obtain ⟨T, hT, hTree⟩ := hc.exists_isTree_le
  have hpick : ∀ p : T.edgeSet, ∃ e, s((ends e).1, (ends e).2) = p.1 := by
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with | h x y =>
    obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := hT ((T.mem_edgeSet).1 hp)
    · exact ⟨e, by rw [he]⟩
    · exact ⟨e, by rw [he, Sym2.eq_swap]⟩
  choose pick hpick using hpick
  have hinj : Function.Injective pick := fun p q h =>
    Subtype.ext ((hpick p).symm.trans (h ▸ hpick q))
  set S : Finset E := Finset.univ.image pick with hS
  have hScard : S.card + 1 = Fintype.card V := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      ← SimpleGraph.edgeFinset_card]
    exact hTree.card_edgeFinset
  refine ⟨Sᶜ.card, fun i => (Sᶜ.equivFin.symm i).1,
    Subtype.val_injective.comp Sᶜ.equivFin.symm.injective, ?_, ?_⟩
  · rw [Finset.card_compl]
    have := Finset.card_le_univ S
    omega
  have hout : ∀ e, e ∉ Set.range (fun i => (Sᶜ.equivFin.symm i).1) ↔ e ∈ S := fun e => by
    rw [show (fun i => (Sᶜ.equivFin.symm i).1) = Subtype.val ∘ Sᶜ.equivFin.symm from rfl,
      Set.range_comp, Sᶜ.equivFin.symm.range_eq_univ, Set.image_univ, Subtype.range_coe_subtype]
    simp
  have hadj : ∀ {e}, e ∈ S → s((ends e).1, (ends e).2) ∈ T.edgeSet := fun {e} he => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    exact hpick p ▸ p.2
  simp only [hout]
  refine ⟨fun x y => ?_, fun e he h => ?_⟩
  · refine Relation.ReflTransGen.mono (fun a b hab => ?_) x y
      ((T.reachable_iff_reflTransGen x y).1 (hTree.connected.preconnected x y))
    exact ⟨pick ⟨s(a, b), hab⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _), hpick _⟩
  · refine SimpleGraph.isBridge_iff.1
      (SimpleGraph.isAcyclic_iff_forall_isBridge.1 hTree.isAcyclic (hadj he)) ?_
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine Relation.ReflTransGen.mono (fun a b ⟨e', he', hne, hab⟩ => ?_) _ _ h
    refine SimpleGraph.deleteEdges_adj.2 ⟨(T.mem_edgeSet).1 (hab ▸ hadj he'), fun h' => hne ?_⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he'
    exact congrArg pick (Subtype.ext ((hpick q).symm.trans
      (hab.trans ((Set.mem_singleton_iff.1 h').trans (hpick p)))))

/-- Edges none of which is joined up by the others, listed in any order and read through an
injective numbering, each join two different classes of the edges listed before. -/
theorem not_eqvGen_of_bridges {V : Type u} {E : Type v} {ι : Type*} {ends : E → V × V}
    {P : E → Prop} (hP : ∀ e, P e → ¬Relation.ReflTransGen
      (fun a b => ∃ e', P e' ∧ e' ≠ e ∧ s((ends e').1, (ends e').2) = s(a, b))
      (ends e).1 (ends e).2)
    {num : ι → E} (hnum : Function.Injective num) (v : ι × Bool → V)
    (hv : ∀ i, s(v (i, true), v (i, false)) = s((ends (num i)).1, (ends (num i)).2))
    {L : List ι} (hnd : L.Nodup) (hL : ∀ i ∈ L, P (num i)) {l₁ : List ι} {j : ι} {l₂ : List ι}
    (h : L = l₁ ++ j :: l₂) :
    ¬Relation.EqvGen (fun a b => ∃ i ∈ l₁, v (i, true) = a ∧ v (i, false) = b)
      (v (j, true)) (v (j, false)) := by
  intro he
  subst h
  have hj : P (num j) := hL j (by simp)
  set R := fun a b => ∃ e', P e' ∧ e' ≠ num j ∧ s((ends e').1, (ends e').2) = s(a, b) with hR
  have hsymm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hab ih =>
      obtain ⟨e', h₁, h₂, h₃⟩ := hab
      exact .head ⟨e', h₁, h₂, h₃.trans Sym2.eq_swap⟩ ih
  have hgen : ∀ {a b}, Relation.EqvGen (fun a b => ∃ i ∈ l₁, v (i, true) = a ∧ v (i, false) = b)
      a b → Relation.ReflTransGen R a b := fun h => by
    induction h with
    | rel a b hab =>
      obtain ⟨i, hi, rfl, rfl⟩ := hab
      refine .single ⟨num i, hL i (by simp [hi]), fun hij => ?_, (hv i).symm⟩
      exact (List.nodup_append.1 hnd).2.2 i hi j (by simp) (hnum hij)
    | refl a => exact .refl
    | symm a b _ ih => exact hsymm ih
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rcases Sym2.eq_iff.1 (hv j) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hP _ hj (h₁ ▸ h₂ ▸ hgen he)
  · exact hP _ hj (h₁ ▸ h₂ ▸ hsymm (hgen he))

end Canon
