/-
Generators that occur in no boundary on a set of generators.
-/
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows

/-!
# Generators that are alone

Let the homology of the subcomplex on a set of generators be free of rank one.  A generator of the
set that is a cycle and occurs in the boundary of no other one there spans it.  So if moves over the
integers join two families of sets, and corresponding members have such generators, then the moves
join these generators.

## Main results

* `RefinedNotions.OpenBookClass.spans_hatChain_of_alone`: the generator spans.
* `RefinedNotions.OpenBookClass.restrictsTo_of_spans`: isomorphisms between classes that span.
* `RefinedNotions.OpenBookClass.joinsWindows_singleton`: the generators are joined.
-/

open FloerAnalysis HeegaardFloer StatementNotions FurtherProofs.ContactClass
open scoped Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

section Complex

variable {G G' ι : Type*} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {T : Set G} {T' : Set G'}
  {x : G}

/-- A cycle that occurs in the boundary of no other generator occurs in no boundary. -/
theorem apply_eq_zero_of_mem_boundariesOn
    (hx : levelDifferential c Flavour.hat.levels (hatChain x) = 0)
    (h : ∀ z ∈ T, z ≠ x → c z x 0 = 0) {v : G × Flavour.hat.levels →₀ ℤ}
    (hv : v ∈ boundariesOn c T) : v (x, ⟨0, rfl⟩) = 0 := by
  suffices H : boundariesOn c T ≤ LinearMap.ker (Finsupp.lapply (x, ⟨0, rfl⟩)) from H hv
  rw [boundariesOn, chainsOn, Finsupp.supported_eq_span_single, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨⟨z, k⟩, hz, rfl⟩, rfl⟩
  obtain rfl : k = ⟨0, rfl⟩ := Subtype.ext k.2
  by_cases hzx : z = x
  · subst hzx
    exact (DFunLike.congr_fun hx _).trans rfl
  · exact levelDifferential_single_apply_eq_zero c z x _ _ 1 (h z hz hzx)

/-- **A generator that is alone** spans the homology of a subcomplex, if it is free of rank one. -/
theorem spans_hatChain_of_alone {v : G × Flavour.hat.levels →₀ ℤ} (hv : Spans c T v) (hT : x ∈ T)
    (hx : levelDifferential c Flavour.hat.levels (hatChain x) = 0)
    (h : ∀ z ∈ T, z ≠ x → c z x 0 = 0) : Spans c T (hatChain x) := by
  have hxT : hatChain x ∈ cyclesOn c T := ⟨Finsupp.single_mem_supported ℤ 1 hT, hx⟩
  have h0 : ∀ k : ℤ, k • hatChain x ∈ boundariesOn c T → k = 0 := fun k hk => by
    simpa using apply_eq_zero_of_mem_boundariesOn hx h hk
  obtain ⟨k, hk⟩ := hv.exists_smul _ hxT
  have h1 : v (x, ⟨0, rfl⟩) * k = 1 := by
    have := apply_eq_zero_of_mem_boundariesOn hx h hk
    simp at this
    linarith
  refine ⟨hxT, fun w hw => ?_, h0⟩
  obtain ⟨l, hl⟩ := hv.exists_smul w hw
  refine ⟨l * v (x, ⟨0, rfl⟩), ?_⟩
  convert sub_mem hl (Submodule.smul_mem _ (l * v (x, ⟨0, rfl⟩)) hk) using 1
  rw [smul_sub, smul_smul, mul_assoc, h1, mul_one]
  abel

theorem HasClass.zsmul {v : G × Flavour.hat.levels →₀ ℤ} {a : levelHomology c Flavour.hat.levels}
    (hv : HasClass v a) (k : ℤ) : HasClass (k • v) (k • a) := by
  obtain ⟨hv, rfl⟩ := hv
  exact ⟨map_zsmul (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)) k v ▸ zsmul_mem hv k,
    congrArg Submodule.Quotient.mk (Subtype.ext (map_zsmul _ k v))⟩

/-- An isomorphism restricts to subcomplexes if it carries a class that spans the homology of the
one to such a class for the other. -/
theorem restrictsTo_of_spans [Preorder ι] {v : G × Flavour.hat.levels →₀ ℤ}
    {w : G' × Flavour.hat.levels →₀ ℤ}
    {F : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hv : Spans c T v) (hw : Spans c' T' w) {a : levelHomology c Flavour.hat.levels}
    (ha : HasClass v a) (hF : HasClass w (F a)) :
    RestrictsTo (fun _ : ι => T) (fun _ => T') F := by
  refine ⟨fun _ =>
    { carrier := {p | p.1 ∈ cyclesOn c T ∧ p.2 ∈ cyclesOn c' T' ∧
        ∃ k : ℤ, p.1 - k • v ∈ boundariesOn c T ∧ p.2 - k • w ∈ boundariesOn c' T'}
      add_mem' := fun {p q} ⟨h1, h2, k, h3, h4⟩ ⟨h5, h6, l, h7, h8⟩ =>
        ⟨add_mem h1 h5, add_mem h2 h6, k + l, by
          have := add_mem h3 h7
          rwa [sub_add_sub_comm, ← add_smul] at this, by
          have := add_mem h4 h8
          rwa [sub_add_sub_comm, ← add_smul] at this⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, 0, by simp, by simp⟩
      smul_mem' := fun r p ⟨h1, h2, k, h3, h4⟩ =>
        ⟨Submodule.smul_mem _ r h1, Submodule.smul_mem _ r h2, r * k, by
          have := Submodule.smul_mem _ r h3
          rwa [smul_sub, smul_smul] at this, by
          have := Submodule.smul_mem _ r h4
          rwa [smul_sub, smul_smul] at this⟩ }, fun _ _ _ => le_rfl, fun _ =>
    ⟨fun u hu => ?_, fun u hu => ?_, fun u u' ⟨h1, h2, k, h3, h4⟩ => ⟨h1, h2, ⟨fun h => ?_,
      fun h => ?_⟩, fun b => ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := hv.exists_smul u hu
    exact ⟨k • w, hu, Submodule.smul_mem _ k hw.mem, k, hk, by simp⟩
  · obtain ⟨k, hk⟩ := hw.exists_smul u hu
    exact ⟨k • v, Submodule.smul_mem _ k hv.mem, hu, k, by simp, hk⟩
  · obtain rfl := hv.eq_zero k (by simpa using sub_mem h h3)
    simpa using h4
  · obtain rfl := hw.eq_zero k (by simpa using sub_mem h h4)
    simpa using h3
  · have h5 : HasClass u (k • a) := ((HasClass.zsmul ha k).iff_of_cycle h1.2).2
      (LinearMap.map_le_range h3)
    have h6 : HasClass u' (F (k • a)) := by
      rw [map_zsmul]
      exact ((HasClass.zsmul hF k).iff_of_cycle h2.2).2 (LinearMap.map_le_range h4)
    exact ⟨fun h => h5.unique h ▸ h6, fun h => F.injective (h6.unique h) ▸ h5⟩

end Complex

variable {X : BasedThreeManifold} {s : X.SpinClass} {ι κ : Type*} [Preorder ι] [Preorder κ]
  {n n' : FloerVertex X Flavour.hat s} {T : ι → Set (n.diagram.spinGenerators s)}
  {T' : ι → Set (n'.diagram.spinGenerators s)} {i : ι} {x : n.diagram.spinGenerators s}
  {x' : n'.diagram.spinGenerators s}

/-- Generators that span the homology of corresponding subcomplexes are led to each other. -/
theorem leadsWindows_singleton (h : LeadsWindows T T')
    (hx : ∀ o : n.diagram.Orientations, Spans (orientedCount o n.path) (T i) (hatChain x))
    (hx' : ∀ o : n'.diagram.Orientations, Spans (orientedCount o n'.path) (T' i) (hatChain x')) :
    LeadsWindows (fun _ : κ => {x}) fun _ : κ => {x'} := fun o => by
  obtain ⟨o', e, he, hT⟩ := h o
  refine ⟨o', e, he, ?_⟩
  obtain ⟨a, ha⟩ := exists_hasClass (hx o).mem.2
  obtain ⟨a', ha'⟩ := exists_hasClass (hx' o').mem.2
  have h1 := spans_hatChain (hx o).mem.2
  have h2 := spans_hatChain (hx' o').mem.2
  rcases hT.eq_or_eq_neg (hx o) (hx' o') ha ha' with h3 | h3
  · exact restrictsTo_of_spans h1 h2 ha (h3 ▸ ha')
  · exact restrictsTo_of_spans h1 h2.neg ha (h3 ▸ ha'.neg)

/-- **Generators that are alone are joined.**  Let moves over the integers join two families of sets
of generators.  Let a member of the second one consist of a cycle `x'`, and let `x` be a cycle in
the corresponding member of the first one that occurs in the boundary of no other generator there.
Then `x` spans the homology on that member, and the moves join `x` and `x'`. -/
theorem joinsWindows_singleton (h : JoinsWindows T T') (hx : x ∈ T i) (hx' : T' i = {x'})
    (hc : ∀ o : n.diagram.Orientations,
      levelDifferential (orientedCount o n.path) Flavour.hat.levels (hatChain x) = 0)
    (hc' : ∀ o : n'.diagram.Orientations,
      levelDifferential (orientedCount o n'.path) Flavour.hat.levels (hatChain x') = 0)
    (ha : ∀ o : n.diagram.Orientations, ∀ z ∈ T i, z ≠ x → orientedCount o n.path z x 0 = 0) :
    (∀ o : n.diagram.Orientations, Spans (orientedCount o n.path) (T i) (hatChain x)) ∧
      JoinsWindows (fun _ : κ => {x}) fun _ : κ => {x'} := by
  have h2 : ∀ o : n'.diagram.Orientations,
      Spans (orientedCount o n'.path) (T' i) (hatChain x') := fun o => hx' ▸ spans_hatChain (hc' o)
  have h1 : ∀ o : n.diagram.Orientations,
      Spans (orientedCount o n.path) (T i) (hatChain x) := fun o => by
    obtain ⟨o', e, -, hT⟩ := h.1 o
    obtain ⟨w, -, hw, -⟩ := hT.symm.exists_spans le_rfl (h2 o') (h2 o').mem
    exact spans_hatChain_of_alone hw hx (hc o) (ha o)
  exact ⟨h1, leadsWindows_singleton h.1 h1 h2, leadsWindows_singleton h.2 h2 h1⟩

end RefinedNotions.OpenBookClass

end
