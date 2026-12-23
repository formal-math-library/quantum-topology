/-
Filling systems of a surface and of its Farey set.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Exceptional
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Realise

/-!
# Filling systems of classes of arcs

The filling systems of a surface with ends, sets of classes of arcs, correspond to the filling
systems of pairs of cusps of its universal cover.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.exists_orderIso`.
* `StatementNotions.OpenModuli.IsCuspedCover.exists_strip_mk_eq`: arcs of a filling system can be
  moved off the arcs of a smaller cut system.
-/

open Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C}

omit [TopologicalSpace W] in
theorem chords_union (A B : Set (ArcClass ((𝓡∂ 2).boundary S))) :
    chords q j k (A ∪ B) = chords q j k A ∪ chords q j k B := by
  ext s
  constructor
  · rintro ⟨x, y, rfl, hxy, a, ha | ha, h⟩
    exacts [.inl ⟨x, y, rfl, hxy, a, ha, h⟩, .inr ⟨x, y, rfl, hxy, a, ha, h⟩]
  · rintro (⟨x, y, rfl, hxy, a, ha, h⟩ | ⟨x, y, rfl, hxy, a, ha, h⟩)
    exacts [⟨x, y, rfl, hxy, a, .inl ha, h⟩, ⟨x, y, rfl, hxy, a, .inr ha, h⟩]

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k) [CircularOrder C] [MulAction G C]
  [SimplyConnectedSpace E] [SimplyConnectedSpace X] {ι' : Type*}
  (T : IdealTriangulation G p cusp ι')

include h T

/-- Constant arcs have no chords. -/
theorem chords_constantArcs : chords q j k (constantArcs ((𝓡∂ 2).boundary S)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, y, rfl, hxy, a, ha, hj⟩
  obtain ⟨z, hz⟩ := (h.mem_constantArcs_iff T).1 ha
  obtain ⟨g, rfl, rfl⟩ := h.exists_smul_eq_of_joins T hz hj
  exact hxy rfl

/-- **The filling systems of a surface are those of its Farey set.** -/
theorem exists_orderIso [T2Space S] [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace X] {κ : Type*} {c : κ → Strip S}
    (hc : chords q j k (arcClasses c) = sides C)
    (hcut : ∃ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ) :
    ∃ Φ : {A // IsFillingSystem c A} ≃o {b : Set (Sym2 C) // IsFilling G b},
      ∀ A, (Φ A).1 = chords q j k A.1 := by
  have hchords : ∀ {ι : Type} {κ : ι → Strip S}, chords q j k (constantArcs ((𝓡∂ 2).boundary S) ∪
      arcClasses c ∪ arcClasses κ) = chords q j k (arcClasses κ) ∪ sides C := fun {ι κ} => by
    rw [chords_union, chords_union, h.chords_constantArcs T, hc, empty_union, union_comm]
  let Φ : {A // IsFillingSystem c A} → {b : Set (Sym2 C) // IsFilling G b} := fun A =>
    ⟨chords q j k A.1, by
      obtain ⟨_, n, κ, hκ, rfl⟩ := A
      exact hchords ▸ h.isFilling_chords T hκ⟩
  have hle : ∀ A B, Φ A ≤ Φ B ↔ A ≤ B := by
    rintro ⟨A, hA⟩ ⟨B, n, κ, hκ, rfl⟩
    refine h.chords_subset_iff T (subset_union_left.trans subset_union_left) fun a ha => ?_
    obtain (⟨b, rfl⟩ | ha) | ha := ha
    · exact .inl (.inl ⟨b, rfl⟩)
    · exact .inl (.inr (reverse_mem_arcClasses ha))
    · exact .inr (reverse_mem_arcClasses ha)
  obtain ⟨n, κ, hκ⟩ := hcut
  refine ⟨{ Equiv.ofBijective Φ ⟨fun A B hAB => ?_, fun b => ?_⟩ with map_rel_iff' := hle _ _ },
    fun A => rfl⟩
  · exact le_antisymm ((hle _ _).1 hAB.le) ((hle _ _).1 hAB.ge)
  · obtain ⟨ι', _, κ', hκ', hb⟩ := h.exists_isCutSystem T hκ b.2
    exact ⟨⟨_, hκ'.isFillingSystem c⟩, Subtype.ext (hchords.trans hb)⟩

/-- **An arc of a filling system can be moved off the arcs of a smaller cut system.** -/
theorem exists_strip_mk_eq [T2Space S] [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace X] {κ : Type*} {c : κ → Strip S}
    (hc : chords q j k (arcClasses c) = sides C) {ι : Type} [Finite ι] {l : ι → Strip S}
    (hl : IsCutSystem l) {A : Set (ArcClass ((𝓡∂ 2).boundary S))} (hA : IsFillingSystem c A)
    (hlA : arcClasses l ⊆ A) {a : ArcClass ((𝓡∂ 2).boundary S)} (ha : a ∈ A)
    (hal : a ∉ constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c ∪ arcClasses l) :
    ∃ d : Strip S, (∀ i, Disjoint (range d.arc.1) (range (l i).arc.1)) ∧ .mk d.arc = a := by
  obtain ⟨n, κ', hκ', -⟩ := id hA
  obtain ⟨Φ, hΦ⟩ := h.exists_orderIso T hc ⟨n, κ', hκ'⟩
  have hb := (Φ ⟨A, hA⟩).2
  rw [hΦ] at hb
  obtain ⟨u, v, huv⟩ := h.exists_joins a
  have hne : u ≠ v := by
    rintro rfl
    exact hal (.inl (.inl ((h.mem_constantArcs_iff T).2 ⟨u, huv⟩)))
  have hlc : chords q j k (arcClasses l) ∪ sides C =
      chords q j k (arcClasses c ∪ arcClasses l) := by
    rw [← hc, chords_union, union_comm]
  have hn : s(u, v) ∉ chords q j k (arcClasses l) ∪ sides C := by
    rw [hlc]
    rintro ⟨x, y, hxy, -, a', ha', hj⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hxy
    · obtain rfl := (h.existsUnique_joins T u v).unique huv hj
      exact hal (ha'.imp_left .inr)
    · obtain rfl := (h.existsUnique_joins T u v).unique huv (joins_reverse.2 hj)
      exact hal (ha'.imp (fun h => .inr (reverse_mem_arcClasses h)) reverse_mem_arcClasses)
  have hsub : arcClasses c ∪ arcClasses l ⊆ A := union_subset (by
    obtain ⟨m, κ, -, rfl⟩ := hA
    exact subset_union_right.trans subset_union_left) hlA
  obtain ⟨d, hd, hj⟩ := h.exists_strip_of_sees T hl hne hn fun s hs => by
    obtain ⟨x, y, hxy, hne', a', ha', hj⟩ := hlc.le hs
    exact hb.not_crosses s ⟨x, y, hxy, hne', a', hsub ha', hj⟩ _ ⟨u, v, rfl, hne, a, ha, huv⟩
  exact ⟨d, hd, (h.existsUnique_joins T u v).unique hj huv⟩

end IsCuspedCover

end StatementNotions.OpenModuli
