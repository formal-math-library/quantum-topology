import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.NormalForm

/-!
# Diagrams of dots and crossings

Combinations of diagrams in which no strand turns: every slice is a dot or a crossing of two
parallel strands. Between sequences of one orientation these are the diagrams of a KLR algebra.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}

namespace CategorifiedQuantumGroup

open SignedIndex Generator MonoidAlgebra
open GradedTwoQuiver hiding degree source target

variable {x y z : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- The combinations of diagrams from `x` to `y` all of whose slices keep the number of strands:
they consist of dots and of crossings of parallel strands. -/
def levelDiagrams (x y : SignedSequence I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ p : List (quiver R).Slice, IsDiagram x p y ∧
    (∀ s ∈ p, s.gen.source.length = s.gen.target.length) ∧ single (FreeMonoid.ofList p) 1 = e}

lemma levelDiagrams_le_diagrams : levelDiagrams k R x y ≤ (quiver R).diagrams k x y :=
  Submodule.span_le.2 fun _ ⟨_, hp, _, he⟩ => he ▸ single_mem_diagrams hp

lemma one_mem_levelDiagrams (x : SignedSequence I) :
    (1 : (quiver R).DiagramAlgebra k) ∈ levelDiagrams k R x x :=
  Submodule.subset_span ⟨[], rfl, by simp, by simp [MonoidAlgebra.one_def]⟩

lemma slice_mem_levelDiagrams (l : SignedSequence I) (g : Generator I) (r : SignedSequence I)
    (hg : g.source.length = g.target.length) (hx : l ++ g.source ++ r = x)
    (hy : l ++ g.target ++ r = y) : (quiver R).slice k l g r ∈ levelDiagrams k R x y :=
  Submodule.subset_span ⟨[⟨l, g, r⟩], ⟨hx.symm, hy⟩, by simpa using hg,
    by simp [GradedTwoQuiver.slice]⟩

lemma mul_mem_levelDiagrams (ha : a ∈ levelDiagrams k R x y) (hb : b ∈ levelDiagrams k R y z) :
    a * b ∈ levelDiagrams k R x z := by
  have h := Submodule.mul_mem_mul ha hb
  rw [levelDiagrams, levelDiagrams, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨p, hp, hp', rfl⟩, _, ⟨q, hq, hq', rfl⟩, rfl⟩
  exact ⟨p ++ q, hp.append hq, fun s hs => (List.mem_append.1 hs).elim (hp' s) (hq' s),
    by simp [FreeMonoid.ofList_append]⟩

lemma pow_mem_levelDiagrams (ha : a ∈ levelDiagrams k R x x) (j : ℕ) :
    a ^ j ∈ levelDiagrams k R x x := by
  induction j with
  | zero => simpa using one_mem_levelDiagrams x
  | succ j ih => rw [pow_succ]; exact mul_mem_levelDiagrams ih ha

lemma whisker_mem_levelDiagrams (u v : SignedSequence I) (ha : a ∈ levelDiagrams k R x y) :
    (quiver R).whisker k u v a ∈ levelDiagrams k R (u ++ x ++ v) (u ++ y ++ v) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, hp', rfl⟩ := he
    refine Submodule.subset_span ⟨p.map (Slice.whisker u v), hp.whisker u v, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact hp' t ht
    · simp [whisker_single, FreeMonoid.ofList_map]
  | zero => simp
  | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
  | smul c e _ he => rw [map_smul]; exact Submodule.smul_mem _ c he

lemma dotAt_mem_levelDiagrams (l : SignedSequence I) (s : SignedIndex I) (r : SignedSequence I) :
    dotAt k R l s r ∈ levelDiagrams k R (l ++ [s] ++ r) (l ++ [s] ++ r) :=
  slice_mem_levelDiagrams l (dot s) r rfl rfl rfl

lemma crossing_mem_levelDiagrams {s t : SignedIndex I} (h : s.sign = t.sign) :
    crossing k R s t ∈ levelDiagrams k R [s, t] [t, s] := by
  cases s <;> cases t <;> simp [SignedIndex.sign] at h
  · exact slice_mem_levelDiagrams [] _ [] rfl rfl rfl
  · exact slice_mem_levelDiagrams [] _ [] rfl rfl rfl

lemma chain_mem_levelDiagrams (r : SignedIndex I) :
    ∀ {c : SignedSequence I}, (∀ q ∈ c, r.sign = q.sign) →
      chain k R r c ∈ levelDiagrams k R ([r] ++ c) (c ++ [r])
  | [], _ => one_mem_levelDiagrams _
  | q :: c, h => by
    refine mul_mem_levelDiagrams (y := [q, r] ++ c) ?_ ?_
    · simpa using whisker_mem_levelDiagrams [] c
        (crossing_mem_levelDiagrams (k := k) (R := R) (h q List.mem_cons_self))
    · simpa using whisker_mem_levelDiagrams [q] []
        (chain_mem_levelDiagrams r fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

lemma chainLeft_mem_levelDiagrams (r : SignedIndex I) :
    ∀ {c : SignedSequence I}, (∀ q ∈ c, r.sign = q.sign) →
      chainLeft k R r c ∈ levelDiagrams k R (c ++ [r]) ([r] ++ c)
  | [], _ => one_mem_levelDiagrams _
  | q :: c, h => by
    refine mul_mem_levelDiagrams (y := [q, r] ++ c) ?_ ?_
    · simpa using whisker_mem_levelDiagrams [q] []
        (chainLeft_mem_levelDiagrams r fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    · simpa using whisker_mem_levelDiagrams [] c
        (crossing_mem_levelDiagrams (k := k) (R := R) (h q List.mem_cons_self).symm)

/-- To hold all these combinations a family of submodules need only hold the empty diagrams and
be closed under adding a slice at the bottom. -/
lemma levelDiagrams_le_of_slice
    {M : SignedSequence I → SignedSequence I → Submodule k ((quiver R).DiagramAlgebra k)}
    (h₁ : ∀ x, 1 ∈ M x x)
    (h₂ : ∀ l g r y a, g.source.length = g.target.length → a ∈ M (l ++ g.target ++ r) y →
      (quiver R).slice k l g r * a ∈ M (l ++ g.source ++ r) y) :
    levelDiagrams k R x y ≤ M x y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, hp, hp', rfl⟩
  induction p generalizing x with
  | nil =>
    cases hp
    simpa [MonoidAlgebra.one_def] using h₁ _
  | cons s p ih =>
    obtain ⟨rfl, hp⟩ := hp
    rw [single_cons]
    exact h₂ _ _ _ _ _ (hp' s List.mem_cons_self) (ih hp fun t ht =>
      hp' t (List.mem_cons_of_mem _ ht))

end CategorifiedQuantumGroup

end Canon
