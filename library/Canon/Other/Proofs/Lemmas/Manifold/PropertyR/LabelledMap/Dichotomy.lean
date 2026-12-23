import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Chain
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Lifting.Final
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.TypeWebs

/-!
# An unrepresented type gives a Scharlemann cycle

Two labelled graphs share their edges, the labels of the first repeating with a period. If a type
with that period is represented by no face of the first graph, then a face of the second is bounded
by a Scharlemann cycle: a failing type gives a web on whose subsets failure persists, and the
descent through such webs ends at a great web.

## Main results

* `Canon.LabelledGraph.Paired.exists_scharlemann_cycle_of_not_uniform`
-/

open Function Relation

namespace Canon

namespace LabelledGraph.Paired

variable {V W : Type*} {m n : ℕ} [NeZero m] [Fintype V] {Γ : LabelledGraph V m}
  {Γ' : LabelledGraph W n} (P : Paired Γ Γ')

omit [Fintype V] in
/-- The positions of a set of vertices are invariant under the shift. -/
theorem add_mem_positions (S : Set W) (i : ZMod m) :
    i + P.shift ∈ P.positions S ↔ i ∈ P.positions S := by
  simp [P.periodic_label i]

omit [NeZero m] [Fintype V] in
/-- The parity of the first graph is periodic. -/
theorem periodic_parity : Periodic Γ.parity P.shift := fun i => by
  rw [← P.sign_label, ← P.sign_label, P.periodic_label]

variable {G : Type*} [Fintype G]

/-- A failing periodic type on the positions of some vertices gives a web among them, on the parts
of which whose exits end in it a periodic type fails again. -/
theorem exists_web (hn : Fintype.card V ≤ n) {N : Set W} {s : Bool} {τ : ZMod m → Bool}
    (hτ : Periodic τ P.shift) (h : Γ.Fails G τ (P.positions N))
    (hs : ∀ d : GraphDart W n, d.1 ∈ N → (Γ'.edge d).1 ∉ N → Γ'.sign (Γ'.edge d).1 = s)
    (hne : ∃ v ∈ N, Γ'.sign v ≠ s) :
    ∃ L ⊆ N, Γ'.IsWeb L ∧ ∀ M ⊆ N, M.Nonempty →
      (∀ d : GraphDart W n, d.1 ∈ M → (Γ'.edge d).1 ∉ M → (Γ'.edge d).1 ∈ L) →
      ∃ ρ, Periodic ρ P.shift ∧ Γ.Fails G ρ (P.positions M) := by
  by_cases hsw : (switchSet τ).Nonempty
  swap
  · obtain ⟨L, hLN, hL, hM⟩ := P.exists_web_of_constant hn hs hne h fun i hi =>
      hsw ⟨i, mem_switchSet.2 hi⟩
    exact ⟨L, hLN, hL, fun M hMN _ _ => ⟨τ, hτ, hM M hMN⟩⟩
  obtain ⟨τ₁, p, q, hU, hUN, hp, hq, hQ, hper, hrest⟩ :=
    Fails.exists_pure (Q := fun U => (Γ.exits U).card < Fintype.card V)
      (fun σ S hσ _ => hσ.exists_exits_lt) h hsw
  have hτ₁ := hper _ P.periodic_parity hτ
  have hlabel : ∀ i ∈ upSet τ₁, P.label i ∈ N := fun i hi => P.mem_positions.1 (hUN hi)
  refine ⟨P.label '' (upSet τ₁ : Set (ZMod m)), Set.image_subset_iff.2 hlabel,
    P.isWeb_image (add_mem_upSet hτ₁) hU hp (hQ.trans_le hn), fun M hMN hM hexit => ?_⟩
  have hMpos : P.positions M ⊆ P.positions N := fun i hi =>
    P.mem_positions.2 (hMN (P.mem_positions.1 hi))
  have hexit' : ∀ d : GraphDart V m, d.2 ∈ P.positions M →
      (Γ.edge d).2 ∈ P.positions M ∨ (Γ.edge d).2 ∈ upSet τ₁ := fun d hd => by
    refine or_iff_not_imp_left.2 fun hd' => ?_
    have := hexit (P.dart d) (by rwa [P.dart_fst, ← P.mem_positions])
      (by rwa [← P.dart_edge, P.dart_fst, ← P.mem_positions])
    rwa [← P.dart_edge, P.dart_fst, ← P.mem_positions,
      P.positions_image (add_mem_upSet hτ₁)] at this
  have hMne : (P.positions M).Nonempty := by
    obtain ⟨v, hv⟩ := hM
    exact ⟨(P.dart.symm (v, 0)).2, P.mem_positions.2 (by
      rwa [← P.dart_fst, Equiv.apply_symm_apply])⟩
  obtain ⟨σ, S, hσ, hMS, hf, hσp⟩ := hrest _ hMpos hMne hexit'
  obtain ⟨ρ, hρ, hρp⟩ := hσ.exists_fails_of_follows hMS hMne hf hp hq hexit'
  have hMc := P.add_mem_positions M
  exact ⟨ρ, hρp _ P.periodic_parity hτ₁ (hσp _ P.periodic_parity hτ hMc) hMc, hρ⟩

/-- **An unrepresented type gives a Scharlemann cycle.** If a periodic type is uniform on no face
of the first graph, whose vertices are at most as many as the positions around one of the second,
then a face of the second graph is bounded by a cycle of edges that run from one label to the next
one. -/
theorem exists_scharlemann_cycle_of_not_uniform [Finite W] [NeZero n] [Nonempty W]
    (hn : Fintype.card V ≤ n) (R : Γ.Regions Finset.univ G) {τ : ZMod m → Bool}
    (hτ : Periodic τ P.shift) (hfail : ∀ x, ¬ R.Uniform τ x) {G' : Type*} [Finite G']
    {reg : GraphDart W n → G'} (hsep : Γ'.CyclesSeparate reg)
    (hreg : ∀ d, reg (Γ'.after d) = reg (Γ'.before (Γ'.edge d)))
    (hconn : ∀ c c', ReflTransGen (Γ'.Cross reg Set.univ) (reg c) (reg c')) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → W) (i : ZMod n), Injective v ∧
      (∀ k, Γ'.edge (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i) := by
  by_cases hne : ∃ v w, Γ'.sign v ≠ Γ'.sign w
  · refine exists_scharlemann_cycle_of_failing hsep hreg hconn
      (fun N => ∃ ρ, Periodic ρ P.shift ∧ Γ.Fails G ρ (P.positions N)) ⟨τ, hτ, ?_⟩
      (fun N s ⟨ρ, hρ, h⟩ hs hmix => P.exists_web hn hρ h hs hmix) hne
    refine ⟨fun i _ => P.mem_positions.2 trivial, ?_⟩
    rw [P.touching_positions_univ]
    exact ⟨R, hfail⟩
  · -- all vertices of one sign form a great web
    push Not at hne
    obtain ⟨p, hp, v, i, hv, -, h₁, h₂⟩ := exists_scharlemann_cycle (L := Set.univ) hsep hreg
      hconn Set.univ_nonempty (fun v _ w _ => hne v w)
      (by simpa using NeZero.pos n) (fun c _ hc => absurd trivial hc)
    exact ⟨p, hp, v, i, hv, h₁, h₂⟩

end LabelledGraph.Paired

end Canon
