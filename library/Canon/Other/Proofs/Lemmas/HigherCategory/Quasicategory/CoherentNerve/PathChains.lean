import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Cube

/-!
# Chains of paths to a last vertex and their sets of vertices

A chain of paths to the last vertex of a cone gives a chain of sets of the other vertices, above
the largest vertex of its first path, and a chain of sets gives the paths through its elements to
the last vertex. Composites of paths have the chain of the part ending at the last vertex.

## Main definitions

* `Canon.coherentNerve.pathOf`
* `Canon.coherentNerve.chainOf`
-/

open CategoryTheory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_chain le_of_mem chain_mono)

universe u

namespace Canon.coherentNerve

variable {L L' : SimplexCategoryᵒᵖ}

namespace Chain

variable {n : SimplexCategory} {l l' : SimplexCategoryᵒᵖ}

/-- The chain of an increasing family of non-empty sets, above the largest element of the first. -/
def ofSets (A : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))) (hA : Monotone A)
    (hne : ∀ k, (A k).Nonempty) : Chain.{u} n l where
  set k := (A k).filter ((A 0).max' (hne 0) ≤ ·)
  monotone _ _ h := Finset.filter_subset_filter _ (hA h)
  card_zero := Finset.card_eq_one.2 ⟨(A 0).max' (hne 0), Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.max'_mem _ _, le_rfl⟩,
      fun _ h ↦ le_antisymm (Finset.le_max' _ _ (Finset.mem_filter.1 h).1)
        (Finset.mem_filter.1 h).2⟩⟩
  le_of_mem _ _ ha _ hb :=
    (Finset.le_max' _ _ (Finset.mem_filter.1 ha).1).trans (Finset.mem_filter.1 hb).2

theorem top_ofSets (A : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))) (hA : Monotone A)
    (hne : ∀ k, (A k).Nonempty) (k : Fin (l.unop.len + 1)) :
    (ofSets.{u} A hA hne).top k = (A k).max' (hne k) :=
  le_antisymm (Finset.le_max' _ _ (Finset.mem_filter.1 ((ofSets A hA hne).top_mem k)).1)
    ((ofSets A hA hne).le_top (Finset.mem_filter.2
      ⟨Finset.max'_mem _ _, Finset.max'_subset (hne 0) (hA (Fin.zero_le k))⟩))

theorem ofSets_restrict (A : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))) (hA : Monotone A)
    (hne : ∀ k, (A k).Nonempty) (g : l ⟶ l') :
    (ofSets.{u} A hA hne).restrict g = ofSets (A ∘ g.unop.toOrderHom)
      (hA.comp g.unop.toOrderHom.monotone) (fun _ ↦ hne _) := by
  refine Chain.ext (funext fun k ↦ Finset.ext fun b ↦ ?_)
  change b ∈ ((A _).filter _).filter _ ↔ b ∈ (A _).filter _
  rw [top_ofSets]
  simp only [Finset.mem_filter, Function.comp_apply]
  exact ⟨fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁,
    (Finset.max'_subset (hne 0) (hA (Fin.zero_le _))).trans h₂⟩, h₂⟩⟩

theorem ofSets_congr {A A' : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))} (e : A = A')
    {hA : Monotone A} {hne : ∀ k, (A k).Nonempty} {hA' : Monotone A'}
    {hne' : ∀ k, (A' k).Nonempty} : ofSets.{u} A hA hne = ofSets A' hA' hne' := by
  subst e
  rfl

/-- Elements below the first set do not change the chain of a family. -/
theorem ofSets_eq_of_le {A A' : Fin (l.unop.len + 1) → Finset (Fin (n.len + 1))}
    {hA : Monotone A} {hne : ∀ k, (A k).Nonempty} {hA' : Monotone A'}
    {hne' : ∀ k, (A' k).Nonempty} {b : Fin (n.len + 1)} (hb : b ∈ A' 0)
    (hsub : ∀ k, A' k ⊆ A k) (h : ∀ k, ∀ a ∈ A k, a ∈ A' k ∨ a ≤ b) :
    ofSets.{u} A hA hne = ofSets A' hA' hne' := by
  have e : (A 0).max' (hne 0) = (A' 0).max' (hne' 0) :=
    le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ (h 0 a ha).elim (Finset.le_max' _ _)
      fun hab ↦ hab.trans (Finset.le_max' _ _ hb)) (Finset.max'_subset (hne' 0) (hsub 0))
  refine Chain.ext (funext fun k ↦ Finset.ext fun a ↦ ?_)
  change a ∈ (A k).filter _ ↔ a ∈ (A' k).filter _
  simp only [Finset.mem_filter, e]
  refine ⟨fun ⟨ha, ha'⟩ ↦ ⟨(h k a ha).elim id fun hab ↦ ?_, ha'⟩,
    fun ⟨ha, ha'⟩ ↦ ⟨hsub k ha, ha'⟩⟩
  rw [le_antisymm (hab.trans (Finset.le_max' _ _ hb)) ha']
  exact hA' (Fin.zero_le k) (Finset.max'_mem _ _)

end Chain

section Paths

variable {n : SimplexCategory}

/-- The paths of a chain to the last vertex of the cone. -/
def pathOf (T : Chain.{u} n L) :
    (nerve (pt.{0} (T.top 0).castSucc ⟶ pt.{0} (Fin.last (n.len + 1)))).obj L :=
  mkChain (fun k ↦
    { I := {a | a.down = Fin.last _ ∨ ∃ b ∈ T.set k, b.castSucc = a.down}
      left := Or.inr ⟨_, T.monotone (Fin.zero_le k) (T.top_mem 0), rfl⟩
      right := Or.inl rfl
      left_le := fun a ha ↦ ULift.down_le.1 (ha.elim (fun e ↦ (Fin.le_last _).trans e.ge)
        fun ⟨b, hb, e⟩ ↦ (Fin.castSucc_le_castSucc_iff.2 (T.top_zero_le hb)).trans e.le)
      le_right := fun a _ ↦ ULift.down_le.1 (Fin.le_last _) })
    fun _ _ h _ ha ↦ ha.imp id fun ⟨b, hb, e⟩ ↦ ⟨b, T.monotone h hb, e⟩

open Classical in
/-- The vertices of the paths of a chain other than the last one, with the first vertex. -/
noncomputable def pathSets {a b : Fin (n.len + 1 + 1)} (p : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L)
    (k : Fin (L.unop.len + 1)) : Finset (Fin (n.len + 1)) :=
  insert (Fin.lastCases (Fin.last _) id a)
    (Finset.univ.filter fun c ↦ (⟨c.castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I)

theorem mem_pathSets {a b : Fin (n.len + 1 + 1)} {p : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L}
    {k : Fin (L.unop.len + 1)} {c : Fin (n.len + 1)} :
    c ∈ pathSets p k ↔
      c = Fin.lastCases (Fin.last _) id a ∨ (⟨c.castSucc⟩ : ULift.{0} _) ∈ (p.obj k).I := by
  simp [pathSets]

/-- The chain of a chain of paths. -/
noncomputable def chainOf {a b : Fin (n.len + 1 + 1)}
    (p : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L) : Chain.{u} n L :=
  Chain.ofSets (pathSets p) (fun _ _ h _ hc ↦ mem_pathSets.2
    ((mem_pathSets.1 hc).imp id fun hc ↦ chain_mono p h hc))
    fun _ ↦ ⟨_, Finset.mem_insert_self _ _⟩

theorem chainOf_map {a b : Fin (n.len + 1 + 1)} (g : L ⟶ L')
    (p : (nerve (pt.{0} a ⟶ pt.{0} b)).obj L) :
    chainOf.{u} ((nerve _).map g p) = (chainOf p).restrict g :=
  (Chain.ofSets_congr (funext fun _ ↦ Finset.ext fun _ ↦
      mem_pathSets.trans mem_pathSets.symm)).trans
    (Chain.ofSets_restrict (pathSets p) _ _ g).symm

theorem chainOf_pathOf (T : Chain.{u} n L) : chainOf.{u} (pathOf T) = T := by
  have e : pathSets (pathOf T) = T.set := funext fun k ↦ Finset.ext fun c ↦ by
    rw [mem_pathSets, Fin.lastCases_castSucc]
    refine ⟨?_, fun hc ↦ Or.inr (Or.inr ⟨c, hc, rfl⟩)⟩
    rintro (rfl | h | ⟨b, hb, e⟩)
    · exact T.monotone (Fin.zero_le k) (T.top_mem 0)
    · exact absurd h (Fin.castSucc_lt_last c).ne
    · exact Fin.castSucc_injective _ e ▸ hb
  exact (Chain.ofSets_congr e (hA' := T.monotone) (hne' := T.nonempty)).trans (Chain.ext
    (funext fun k ↦ Finset.filter_true_of_mem fun _ h ↦ T.top_zero_le h))

/-- A composite of paths through a vertex other than the last has the chain of its second part. -/
theorem chainOf_concat_castSucc {a c : Fin (n.len + 1 + 1)} {b : Fin (n.len + 1)}
    (p : (nerve (pt.{0} a ⟶ pt.{0} b.castSucc)).obj L)
    (q : (nerve (pt.{0} b.castSucc ⟶ pt.{0} c)).obj L) :
    chainOf.{u} (SimplicialNerve.HornFilling.concat p q) = chainOf q := by
  refine Chain.ofSets_eq_of_le (b := b) (mem_pathSets.2 (Or.inr (q.obj 0).left))
    (fun k d hd ↦ ?_) fun k d hd ↦ ?_
  · rcases mem_pathSets.1 hd with rfl | h
    · refine mem_pathSets.2 (Or.inr (Or.inl ?_))
      rw [Fin.lastCases_castSucc]
      exact (p.obj k).right
    · exact mem_pathSets.2 (Or.inr (Or.inr h))
  · rcases mem_pathSets.1 hd with rfl | h | h
    · refine Or.inr ?_
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        rw [Fin.lastCases_castSucc]
        exact Fin.castSucc_le_castSucc_iff.1 (le_of_chain p)
    · exact Or.inr (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p h).2)
    · exact Or.inl (mem_pathSets.2 (Or.inr h))

/-- A composite of paths through the last vertex has the chain of its first part. -/
theorem chainOf_concat_last {a c : Fin (n.len + 1 + 1)}
    (p : (nerve (pt.{0} a ⟶ pt.{0} (Fin.last _))).obj L)
    (q : (nerve (pt.{0} (Fin.last (n.len + 1)) ⟶ pt.{0} c)).obj L) :
    chainOf.{u} (SimplicialNerve.HornFilling.concat p q) = chainOf p := by
  refine Chain.ofSets_congr (funext fun k ↦ Finset.ext fun d ↦ ?_)
  rw [mem_pathSets, mem_pathSets]
  refine or_congr_right ⟨fun h ↦ h.elim id fun h ↦ ?_, Or.inl⟩
  exact absurd (le_antisymm (Fin.le_last _) (le_of_mem q h).1) (Fin.castSucc_lt_last d).ne

end Paths

end Canon.coherentNerve
