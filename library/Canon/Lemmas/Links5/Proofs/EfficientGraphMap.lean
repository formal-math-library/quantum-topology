/-
Efficient graph maps of the classification of mapping classes.
-/
import Canon.Lemmas.Links5.Proofs.EfficientGraphMap.Homotopy
import Canon.Lemmas.Links5.Proofs.EfficientGraphMap.Loops
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Candidate

/-!
# Efficient graph maps: the two versions compared

The classification of mapping classes uses efficient fat maps, `Surface.IsEfficientAlong`.  The
notion of the source is `Published5.IsIrreducibleEfficient`.  A fat map is a graph map with more
structure: the strands that pass over an edge are ordered, and gluing data give the edges the
lengths and widths of rectangles, from which a pseudo-Anosov map is glued.  A puncture can be a
marked vertex of the graph of a fat map, where the source has a loop of edges around the puncture.

Blowing up the marked vertices to loops turns an efficient fat map into an efficient graph map in
the sense of the source, provided that no other vertex goes to a marked one and that the images of
the half-edges at the marked vertices start with different half-edges.  Both conditions are empty
when no vertex is marked.  Without them the blown up map need not permute the edges of the loops,
and its powers may turn back inside a loop.  Then it represents the same class, but it is not
efficient in the sense of the source.

## Main definitions

* `Links5.EfficientGraphMap.circles`: the half-edges that run around the blown up vertices.

## Main results

* `Links5.EfficientGraphMap.exists_isIrreducibleEfficient`: the blown up map is irreducible and
  efficient in the sense of the source.
-/

noncomputable section

open Set Surface Surface.FatGraph Surface.FatGraph.FatMap TopologicalSpace unitInterval
open scoped Manifold

namespace Links5.EfficientGraphMap

variable {G : FatGraph} {g : FatMap G G}

/-- The half-edges of the blown up graph that run around the punctures, with the puncture on the
left. -/
def circles (G : FatGraph) : Set (combinatorialMap G.blowUp).H :=
  {x | ∃ d, x = .inr (d, false)}

/-- They form disjoint loops around punctures. -/
theorem isPeripheral_circles : Published5.IsPeripheral (combinatorialMap G.blowUp) (circles G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨d, rfl⟩ ⟨d', h⟩
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj h))
  · rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩ h
    have h' : G.blowUp.SameVertex (.inr (d, false)) (.inr (d', false)) :=
      Equiv.Perm.sameCycle_inv.1 h
    have := tailDart_eq_of_mem h' ((G.σ_mem_marked _).2 d.2)
    exact congrArg (fun d => (.inr (d, false) : G.blowUp.Dart))
      (Subtype.ext (G.σ.injective this)).symm

/-- In the blown up graph every vertex has valence at least three. -/
theorem blowUp_σ_σ_ne (hG : G.IsNormal) (x : G.blowUp.Dart) : G.blowUp.σ (G.blowUp.σ x) ≠ x := by
  have hl : ∀ d ∉ G.marked, G.blowUp.σ (.inl d) = .inl (G.σ d) := fun d hd => dif_neg hd
  rcases x with d | ⟨d, _ | _⟩
  · by_cases hd : d ∈ G.marked
    · rw [G.blowUp_σ_inl hd]
      exact fun h => Sum.inr_ne_inl h
    · rw [hl d hd, hl _ fun h => hd ((G.σ_mem_marked d).1 h)]
      exact fun h => hG d hd (Sum.inl.inj h)
  · rw [show G.blowUp.σ (.inr (d, false)) = .inl (G.σ d) from rfl,
      G.blowUp_σ_inl ((G.σ_mem_marked d.1).2 d.2)]
    exact fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj h))
  · exact fun h => Sum.inl_ne_inr h

/-- The peripheral subgraph consists of the circles around the blown up vertices. -/
theorem mem_peripheralSubgraph_iff {x : G.blowUp.Dart} :
    x ∈ Published5.peripheralSubgraph (combinatorialMap G.blowUp) (circles G) ↔
      ∃ p, x = .inr p := by
  refine ⟨?_, ?_⟩
  · rcases x with d | p
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact (Sum.inl_ne_inr h).elim
    · exact fun _ => ⟨p, rfl⟩
  · rintro ⟨⟨d, _ | _⟩, rfl⟩
    exacts [Or.inl ⟨d, rfl⟩, Or.inr ⟨d, rfl⟩]

/-- The other edges are the edges of the graph. -/
theorem exists_eq_inl {x : G.blowUp.Dart}
    (hx : x ∉ Published5.peripheralSubgraph (combinatorialMap G.blowUp) (circles G)) :
    ∃ d, x = .inl d := by
  rcases x with d | p
  exacts [⟨d, rfl⟩, absurd (mem_peripheralSubgraph_iff.2 ⟨p, rfl⟩) hx]

/-- The images of an edge under the positive powers of an irreducible map cross every edge. -/
theorem exists_mem_iterate (hg : g.IsIrreducible) (d e : G.Dart) :
    ∃ k > 0, (.inl e : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k] [.inl d] ∨
      (.inl (G.τ e) : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k] [.inl d] := by
  have hmem : ∀ {a b : G.Dart}, b ∈ g.word a →
      (.inl b : G.blowUp.Dart) ∈ g.blowUpWord (.inl a) := by
    intro a b hb
    rw [← show unblow (g.blowUpWord (.inl a)) = g.word a from g.unblow_blowUpWord (.inl a)] at hb
    obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.1 hb
    rcases x with c | p
    · exact (Option.some.inj hxb) ▸ hx
    · exact absurd hxb (by simp)
  have hstep : ∀ {a b : G.Dart} {k : ℕ}, b ∈ g.word a →
      (.inl a : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k] [.inl d] →
        (.inl b : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k + 1] [.inl d] := by
    intro a b k hb ha
    rw [Function.iterate_succ_apply']
    exact List.mem_flatMap.2 ⟨_, ha, hmem hb⟩
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (g.word_ne_nil d)
  have h := hg {e | ∃ k > 0, (.inl e : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k] [.inl d] ∨
      (.inl (G.τ e) : G.blowUp.Dart) ∈ (List.flatMap g.blowUpWord)^[k] [.inl d]}
    ⟨b, 1, one_pos, .inl (hstep (k := 0) hb (List.mem_singleton.2 rfl))⟩
    (fun a ⟨k, hk, ha⟩ => ⟨k, hk, (G.τ_τ a).symm ▸ ha.symm⟩)
    (fun a ⟨k, _, ha⟩ b hb => ⟨k + 1, k.succ_pos, ha.imp (hstep hb) (hstep (by
      rw [g.word_τ]
      exact List.mem_map_of_mem (List.mem_reverse.2 hb)))⟩)
  exact h.symm.subset (mem_univ e)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}
  {U : Opens S}

/-- An efficient fat map that represents the class `f` off the finite complement of `U` gives an
irreducible and efficient graph map in the sense of the source, on the graph whose marked vertices
are blown up to loops.  It represents a homeomorphism in the class `f`. -/
theorem exists_isIrreducibleEfficient (h : Surface.IsEfficientAlong f U g)
    (hU : (U : Set S)ᶜ.Finite) (h₁ : ∀ d ∉ G.marked, g.base d ∉ G.marked)
    (h₂ : InjOn g.base G.marked) :
    ∃ (φ : homeoGroup o (∅ : Set S))
      (j : (combinatorialMap G.blowUp).surface ≃ₜ ((hU.toFinset : Set S)ᶜ : Set S)),
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧
        Published5.IsIrreducibleEfficient (combinatorialMap G.blowUp) hU.toFinset j (circles G)
          g.blowUpWord φ.1 := by
  obtain ⟨φ, φ', hφ, hφ', hG, ⟨θ, φ'', gb, F, hmk, hw, -, hF, hh⟩, hirr, ⟨D⟩⟩ := h
  obtain ⟨ψ, hψ, hhom⟩ := exists_surfaceMap θ (φ''.1 : C(U, U)) F hh
  have hiso : (φ''.1 : C(U, U)).Homotopic (φ'.1 : C(U, U)) := by
    obtain ⟨K⟩ := HomeoMod.mk_eq_mk_iff.1 hmk
    exact ⟨K.toHomotopy⟩
  let c : U ≃ₜ ((hU.toFinset : Set S)ᶜ : Set S) := Homeomorph.setCongr (by
    rw [hU.coe_toFinset, compl_compl])
  let j₀ : (combinatorialMap G.blowUp).surface ≃ₜ U := (surfaceHomeomorph G.blowUp).symm.trans θ
  have hφψ : ((φ'.1 : C(U, U)).comp (j₀ : C((combinatorialMap G.blowUp).surface, U))).Homotopic
      ((j₀ : C((combinatorialMap G.blowUp).surface, U)).comp ψ) :=
    (ContinuousMap.Homotopic.comp hiso.symm (.refl _)).trans hhom
  obtain ⟨K⟩ := hφψ
  refine ⟨φ, j₀.trans c, hφ, ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    ⟨ψ, (c : C(U, _)).comp K.toContinuousMap, ?_, fun z => ?_, fun z => ?_⟩,
    isPeripheral_circles, ?_, ?_, ?_⟩⟩
  · have hx' : x = G.blowUp.σ x := Equiv.Perm.inv_eq_iff_eq.1 hx
    exact blowUp_σ_σ_ne hG x (by rw [← hx', ← hx'])
  · exact blowUp_σ_σ_ne hG x (Equiv.Perm.inv_eq_iff_eq.1 (Equiv.Perm.inv_eq_iff_eq.1 hx)).symm
  · rw [← hw]
    refine runsAlong_of_isSpaceMap (fun x => ?_) hF hψ
    rw [hw]
    rcases x with d | ⟨d, b⟩
    · intro hd
      have := g.unblow_blowUpWord (.inl d)
      rw [hd] at this
      exact g.word_ne_nil d this.symm
    · rw [blowUpWord_inr h₂]
      exact List.cons_ne_nil _ _
  · exact (congrArg Subtype.val (K.apply_zero z)).trans (hφ' (j₀ z))
  · exact congrArg c (K.apply_one z)
  · have hm (x : Published5.peripheralSubgraph (combinatorialMap G.blowUp) (circles G)) :
        ∃ y : Published5.peripheralSubgraph (combinatorialMap G.blowUp) (circles G),
          g.blowUpWord x.1 = [y.1] := by
      obtain ⟨⟨d, b⟩, hx⟩ := mem_peripheralSubgraph_iff.1 x.2
      exact ⟨⟨_, mem_peripheralSubgraph_iff.2 ⟨_, rfl⟩⟩, hx ▸ blowUpWord_inr h₂ d b⟩
    choose e he using hm
    refine ⟨.ofBijective e (Finite.injective_iff_bijective.1 fun x y h => ?_), he⟩
    obtain ⟨⟨d, b⟩, hx⟩ := mem_peripheralSubgraph_iff.1 x.2
    obtain ⟨⟨d', b'⟩, hy⟩ := mem_peripheralSubgraph_iff.1 y.2
    have h1 := (he x).trans ((congrArg (fun z => [z.1]) h).trans (he y).symm)
    rw [hx, hy, blowUpWord_inr h₂, blowUpWord_inr h₂] at h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj (Sum.inr.inj (List.singleton_inj.1 h1))
    refine Subtype.ext (hx.trans (.trans ?_ hy.symm))
    rw [Subtype.ext (h₂ d.2 d'.2 (congrArg Subtype.val h2))]
  · intro x hx y hy
    obtain ⟨d, rfl⟩ := exists_eq_inl hx
    obtain ⟨e, rfl⟩ := exists_eq_inl hy
    exact exists_mem_iterate hirr d e
  · intro k x hx
    obtain ⟨d, rfl⟩ := exists_eq_inl hx
    exact isReduced_iterate h₁ D d k

end Links5.EfficientGraphMap
