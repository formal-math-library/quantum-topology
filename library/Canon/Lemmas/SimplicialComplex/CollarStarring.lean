/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarCylinder
import Canon.SimplicialComplex.Stellar

/-!
# Starring the top of a cone cylinder

When an edge of the top is starred at a vertex whose carrier is the union of those of its ends,
the cone cylinder below it is starred at the same edge, and the bottom and the centres stay.  A
renaming of the top that matches the carriers over the bottom renames the collared complex.

* `PreAbstractSimplicialComplex.collared_stellarSubdivisionB`,
  `PreAbstractSimplicialComplex.coneOff_stellarSubdivisionB`: starring.
* `PreAbstractSimplicialComplex.collared_map`: renaming.
-/

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W]

section Parts

omit [DecidableEq U] [DecidableEq V] in
theorem topPart_eq_of_forall {t : Finset (CollarVertex U V)} {a : Finset V}
    (h : ∀ v, top v ∈ t ↔ v ∈ a) : topPart t = a :=
  Finset.ext fun v => mem_topPart.trans (h v)

omit [DecidableEq U] [DecidableEq V] in
theorem bottomPart_eq_of_forall {t t' : Finset (CollarVertex U V)}
    (h : ∀ u, bottom u ∈ t ↔ bottom u ∈ t') : bottomPart t = bottomPart t' :=
  Finset.ext fun u => mem_bottomPart.trans ((h u).trans mem_bottomPart.symm)

omit [DecidableEq U] [DecidableEq V] in
theorem centrePart_eq_of_forall {t t' : Finset (CollarVertex U V)}
    (h : ∀ σ, centre σ ∈ t ↔ centre σ ∈ t') : centrePart t = centrePart t' :=
  Finset.ext fun σ => mem_centrePart.trans ((h σ).trans mem_centrePart.symm)

/-- The conditions on a simplex of a collared complex apart from its top being a face of the
top: they see the top only through the union of its carriers and whether it is empty. -/
def CollarCond (L : PreAbstractSimplicialComplex U) (ι : U → W) (b : Finset U)
    (C : Finset {σ : Finset U // σ.Nonempty}) (ne : Prop) (u : Finset W) : Prop :=
  (b = ∅ ∧ C = ∅) ∨
    ((∀ σ ∈ C, σ.1 ∈ L.faces ∧ ∀ τ ∈ C, σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1) ∧
      (b = ∅ ∨ (¬ ne ∧ b ∈ L.faces)) ∧ (ne → ∃ σ ∈ L.faces, u ⊆ σ.image ι) ∧
      ∀ σ ∈ C, b ⊆ σ.1 ∧ u ⊆ σ.1.image ι)

/-- A simplex of a collared complex: its top is a face of the top and the rest satisfies the
conditions of the cylinder. -/
theorem mem_collared {L : PreAbstractSimplicialComplex U} {A : PreAbstractSimplicialComplex V}
    {car : V → Finset W} {ι : U → W} {t : Finset (CollarVertex U V)} :
    t ∈ (collared L A car ι).faces ↔ t.Nonempty ∧ (topPart t = ∅ ∨ topPart t ∈ A.faces) ∧
      CollarCond L ι (bottomPart t) (centrePart t) (topPart t).Nonempty
        ((topPart t).biUnion car) := by
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨hne, hC, hB, hT, hle, -⟩)
    · refine ⟨(A.isRelLowerSet_faces ha).1.image _, Or.inr ?_, Or.inl ⟨?_, ?_⟩⟩
      · rwa [topPart_eq_of_forall (a := a) fun v => by simp]
      · exact Finset.eq_empty_of_forall_notMem fun u => by simp
      · exact Finset.eq_empty_of_forall_notMem fun σ => by simp
    · refine ⟨hne, hT.imp id And.left, Or.inr ⟨hC, ?_, fun h => ?_, hle⟩⟩
      · exact hB.imp id fun h => ⟨by simp [h.1], h.2⟩
      · exact (hT.resolve_left h.ne_empty).2
  · rintro ⟨hne, htop, ⟨hb, hc⟩ | ⟨hC, hB, hT, hle⟩⟩
    · have ht : t = (topPart t).image top := Finset.ext fun x => by
        rcases x with v | u | σ
        · simp
        · simpa using fun h => Finset.notMem_empty u (hb ▸ mem_bottomPart.2 h)
        · simpa using fun h => Finset.notMem_empty σ (hc ▸ mem_centrePart.2 h)
      refine Or.inl ⟨_, htop.resolve_left ?_, ht.symm⟩
      exact fun h => hne.ne_empty (by rw [ht, h, Finset.image_empty])
    · refine Or.inr ⟨hne, hC,
        hB.imp id fun h => ⟨Finset.not_nonempty_iff_eq_empty.1 h.1, h.2⟩, ?_, hle,
        fun s hs hs' => mem_faces_of_subset (htop.resolve_left (hs'.mono hs).ne_empty) hs hs'⟩
      exact (topPart t).eq_empty_or_nonempty.imp id fun h =>
        ⟨htop.resolve_left h.ne_empty, hT h⟩

end Parts

section Star

variable {L : PreAbstractSimplicialComplex U} {A : PreAbstractSimplicialComplex V}
  {car : V → Finset W} {ι : U → W} {u v w : V}

/-- **Starring an edge of the top stars the collared complex at the same edge.** -/
theorem collared_stellarSubdivisionB (hcw : car w = car u ∪ car v) (hw : w ∉ A.vertices) :
    collared L (A.stellarSubdivisionB {u, v} w) car ι =
      (collared L A car ι).stellarSubdivisionB {top u, top v} (top w) := by
  refine SetLike.ext fun t => ?_
  change t ∈ (collared L _ car ι).faces ↔
    (t ∈ (collared L A car ι).faces ∧ ¬ {top u, top v} ⊆ t) ∨ (top w ∈ t ∧
      ¬ {top u, top v} ⊆ t.erase (top w) ∧
        t.erase (top w) ∪ {top u, top v} ∈ (collared L A car ι).faces)
  set t' := t.erase (top w) ∪ {top u, top v} with ht'
  have hb : bottomPart t' = bottomPart t := bottomPart_eq_of_forall fun x => by simp [ht']
  have hc : centrePart t' = centrePart t := centrePart_eq_of_forall fun x => by simp [ht']
  have htop : topPart t' = (topPart t).erase w ∪ {u, v} := topPart_eq_of_forall fun x => by
    simp [ht']
  have hsub : {top u, top v} ⊆ t ↔ {u, v} ⊆ topPart t := by simp [Finset.insert_subset_iff]
  have hsub' : {top u, top v} ⊆ t.erase (top w) ↔ {u, v} ⊆ (topPart t).erase w := by
    simp [Finset.insert_subset_iff]
  have hwA : ∀ a ∈ A.faces, w ∉ a := fun a ha hwa =>
    hw (mem_faces_of_subset ha (Finset.singleton_subset_iff.2 hwa) (Finset.singleton_nonempty w))
  simp only [mem_collared, hb, hc, htop, hsub, hsub']
  by_cases hwt : top w ∈ t
  · have hwa : w ∈ topPart t := mem_topPart.2 hwt
    have hcar : ((topPart t).erase w ∪ {u, v}).biUnion car = (topPart t).biUnion car := by
      conv_rhs => rw [← Finset.insert_erase hwa]
      rw [Finset.union_biUnion, Finset.biUnion_insert, Finset.biUnion_insert,
        Finset.singleton_biUnion, hcw, Finset.union_comm]
    have hne : ((topPart t).erase w ∪ {u, v}).Nonempty ↔ (topPart t).Nonempty :=
      iff_of_true ⟨u, by simp⟩ ⟨w, hwa⟩
    have hnot : topPart t ∉ A.faces := fun h => hwA _ h hwa
    have hnet : t'.Nonempty := ⟨top u, by simp [ht']⟩
    have hne₀ : topPart t ≠ ∅ := Finset.ne_empty_of_mem hwa
    have hne₁ : (topPart t).erase w ∪ {u, v} ≠ ∅ := (hne.2 ⟨w, hwa⟩).ne_empty
    rw [hcar, propext hne]
    constructor
    · rintro ⟨-, h | h, hcond⟩
      · exact absurd h hne₀
      · rcases h with ⟨h, -⟩ | ⟨-, h₁, h₂⟩
        · exact absurd h hnot
        · exact Or.inr ⟨hwt, h₁, hnet, Or.inr h₂, hcond⟩
    · rintro (⟨⟨-, h | h, -⟩, -⟩ | ⟨-, h₁, -, h | h, hcond⟩)
      · exact absurd h hne₀
      · exact absurd h hnot
      · exact absurd h hne₁
      · exact ⟨⟨top w, hwt⟩, Or.inr (Or.inr ⟨hwa, h₁, h⟩), hcond⟩
  · have hwa : w ∉ topPart t := fun h => hwt (mem_topPart.1 h)
    constructor
    · rintro ⟨hne, h | h, hcond⟩
      · exact Or.inl ⟨⟨hne, Or.inl h, hcond⟩, by simp [h]⟩
      · rcases h with ⟨h₁, h₂⟩ | ⟨h, -⟩
        · exact Or.inl ⟨⟨hne, Or.inr h₁, hcond⟩, h₂⟩
        · exact absurd h hwa
    · rintro (⟨⟨hne, h | h, hcond⟩, h₁⟩ | ⟨h, -⟩)
      · exact ⟨hne, Or.inl h, hcond⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨h, h₁⟩), hcond⟩
      · exact absurd h hwt

omit [DecidableEq U] in
/-- A cone at a new vertex over a part is starred with the complex, as long as no simplex of the
part contains the starred face or the new vertex. -/
theorem coneOff_stellarSubdivisionB {K : PreAbstractSimplicialComplex V} {s : Finset V} {a : V}
    {j : U → V} (hs : s.Nonempty) (hsj : ∀ x ∈ s, ∀ y, j y ≠ x) (haj : ∀ y, j y ≠ a) :
    coneOff (K.stellarSubdivisionB s a) L j =
      (coneOff K L j).stellarSubdivisionB (s.image (↑)) (a : WithTop V) := by
  refine SetLike.ext fun t => ?_
  change (t.Nonempty ∧ _) ↔ _ ∨ _
  have hcone : ∀ {r : Finset (WithTop V)} (q : Finset U),
      r ⊆ insert ⊤ (q.image fun y => (j y : WithTop V)) →
        ¬ s.image ((↑) : V → WithTop V) ⊆ r ∧ (a : WithTop V) ∉ r := fun {r} q hr => by
    obtain ⟨x, hx⟩ := hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hr (h (Finset.mem_image_of_mem _ hx))
      simp only [Finset.mem_insert, WithTop.coe_ne_top, Finset.mem_image, WithTop.coe_inj,
        false_or] at this
      obtain ⟨y, -, hy⟩ := this
      exact hsj x hx y hy
    · have := hr h
      simp only [Finset.mem_insert, WithTop.coe_ne_top, Finset.mem_image, WithTop.coe_inj,
        false_or] at this
      obtain ⟨y, -, hy⟩ := this
      exact haj y hy
  have hinj : Function.Injective (fun r : Finset V => r.image ((↑) : V → WithTop V)) :=
    Finset.image_injective WithTop.coe_injective
  constructor
  · rintro ⟨hne, ⟨r, hr, rfl⟩ | ⟨q, hq, hts⟩⟩
    · rcases hr with ⟨hr, hsr⟩ | ⟨har, hsr, hr⟩
      · exact Or.inl ⟨⟨hne, Or.inl ⟨r, hr, rfl⟩⟩,
          fun h => hsr ((Finset.image_subset_image_iff WithTop.coe_injective).1 h)⟩
      · refine Or.inr ⟨Finset.mem_image_of_mem _ har, ?_, ?_⟩
        · rw [← Finset.image_erase WithTop.coe_injective,
            Finset.image_subset_image_iff WithTop.coe_injective]
          exact hsr
        · rw [← Finset.image_erase WithTop.coe_injective, ← Finset.image_union]
          exact ⟨(K.isRelLowerSet_faces hr).1.image _, Or.inl ⟨_, hr, rfl⟩⟩
    · exact Or.inl ⟨⟨hne, Or.inr ⟨q, hq, hts⟩⟩, (hcone q hts).1⟩
  · rintro (⟨⟨hne, ⟨r, hr, rfl⟩ | ⟨q, hq, hts⟩⟩, hst⟩ | ⟨hat, hst, -, ⟨r, hr, he⟩ | ⟨q, -, hts⟩⟩)
    · exact ⟨hne, Or.inl ⟨r, Or.inl ⟨hr, fun h => hst (Finset.image_subset_image h)⟩, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨q, hq, hts⟩⟩
    · obtain ⟨r', -, hr'⟩ := Finset.subset_image_iff.1 (he ▸ Finset.subset_union_left :
        t.erase (a : WithTop V) ⊆ r.image _)
      have ht : (insert a r').image ((↑) : V → WithTop V) = t := by
        rw [Finset.image_insert, hr', Finset.insert_erase hat]
      have her : (insert a r').erase a = r' := Finset.erase_insert fun h => by
        have := Finset.mem_image_of_mem ((↑) : V → WithTop V) h
        rw [hr'] at this
        exact Finset.notMem_erase _ _ this
      refine ⟨⟨_, hat⟩, Or.inl ⟨insert a r', Or.inr ⟨Finset.mem_insert_self a r', ?_, ?_⟩, ht⟩⟩
      · rw [her]
        exact fun h => hst (hr' ▸ Finset.image_subset_image h)
      · rw [her, show r' ∪ s = r from hinj (by simpa [Finset.image_union, hr'] using he.symm)]
        exact hr
    · exact absurd (Finset.subset_union_right.trans Finset.Subset.rfl) (hcone q hts).1

end Star

section Map

variable {V' W' : Type*} [DecidableEq V'] [DecidableEq W']

/-- The map of the vertices of a cone cylinder given by a map of the top. -/
def CollarVertex.mapTop (e : V → V') : CollarVertex U V → CollarVertex U V'
  | top v => top (e v)
  | bottom u => bottom u
  | centre σ => centre σ

variable {L : PreAbstractSimplicialComplex U} {A : PreAbstractSimplicialComplex V}
  {car : V → Finset W} {ι : U → W} {car' : V' → Finset W'} {ι' : U → W'} {e : V → V'}

/-- A renaming of the top that matches the carriers over the bottom renames the collared
complex. -/
theorem collared_map
    (h : ∀ a ∈ A.faces, ∀ σ ∈ L.faces,
      (a.image e).biUnion car' ⊆ σ.image ι' ↔ a.biUnion car ⊆ σ.image ι) :
    collared L (A.map e) car' ι' = (collared L A car ι).map (CollarVertex.mapTop e) := by
  refine SetLike.ext fun t => ?_
  change t ∈ (collared L _ car' ι').faces ↔
    t ∈ (Finset.image (CollarVertex.mapTop e)) '' (collared L A car ι).faces
  have parts : ∀ s : Finset (CollarVertex U V),
      bottomPart (s.image (CollarVertex.mapTop e)) = bottomPart s ∧
      centrePart (s.image (CollarVertex.mapTop e)) = centrePart s ∧
      topPart (s.image (CollarVertex.mapTop e)) = (topPart s).image e := fun s => by
    refine ⟨Finset.ext fun x => ?_, Finset.ext fun x => ?_, Finset.ext fun x => ?_⟩ <;>
      simp only [mem_bottomPart, mem_centrePart, mem_topPart, Finset.mem_image]
    · exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.mapTop],
        fun hx => ⟨_, hx, rfl⟩⟩
    · exact ⟨fun ⟨y, hy, he⟩ => by cases y <;> simp_all [CollarVertex.mapTop],
        fun hx => ⟨_, hx, rfl⟩⟩
    · constructor
      · rintro ⟨y, hy, he⟩
        cases y <;> simp_all [CollarVertex.mapTop]
        exact ⟨_, hy, he⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, rfl⟩
  have hcond : ∀ a : Finset V, (a = ∅ ∨ a ∈ A.faces) → ∀ b C,
      (CollarCond L ι' b C (a.image e).Nonempty ((a.image e).biUnion car') ↔
        CollarCond L ι b C a.Nonempty (a.biUnion car)) := by
    intro a ha b C
    rcases ha with rfl | ha
    · simp [CollarCond]
    · simp only [CollarCond, Finset.image_nonempty]
      constructor <;> rintro (h' | ⟨h₁, h₂, h₃, h₄⟩)
      · exact Or.inl h'
      · exact Or.inr ⟨h₁, h₂, fun hne => (h₃ hne).imp fun σ hσ => ⟨hσ.1, (h a ha σ hσ.1).1 hσ.2⟩,
          fun σ hσ => ⟨(h₄ σ hσ).1, (h a ha σ.1 (h₁ σ hσ).1).1 (h₄ σ hσ).2⟩⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h₁, h₂, fun hne => (h₃ hne).imp fun σ hσ => ⟨hσ.1, (h a ha σ hσ.1).2 hσ.2⟩,
          fun σ hσ => ⟨(h₄ σ hσ).1, (h a ha σ.1 (h₁ σ hσ).1).2 (h₄ σ hσ).2⟩⟩
  constructor
  · intro ht
    obtain ⟨hne, htop, hc⟩ := mem_collared.1 ht
    obtain ⟨a, ha, hat⟩ : ∃ a, (a = ∅ ∨ a ∈ A.faces) ∧ a.image e = topPart t := by
      rcases htop with h0 | ⟨a, ha, hae⟩
      · exact ⟨∅, Or.inl rfl, by rw [h0, Finset.image_empty]⟩
      · exact ⟨a, Or.inr ha, hae⟩
    let s : Finset (CollarVertex U V) :=
      a.image top ∪ (bottomPart t).image bottom ∪ (centrePart t).image centre
    have hs : s.image (CollarVertex.mapTop e) = t := Finset.ext fun x => by
      have hx : ∀ z, top z ∈ t ↔ ∃ y ∈ a, e y = z := fun z => by
        rw [← mem_topPart, ← hat, Finset.mem_image]
      rcases x with z | z | z <;>
        simp [s, Finset.image_union, Finset.image_image, Function.comp_def,
          CollarVertex.mapTop, hx]
    have htops : topPart s = a := topPart_eq_of_forall fun x => by simp [s]
    refine ⟨s, mem_collared.2 ⟨?_, ?_, ?_⟩, hs⟩
    · rw [← Finset.image_nonempty (f := CollarVertex.mapTop e), hs]
      exact hne
    · rwa [htops]
    · rw [htops, ← hcond a ha]
      obtain ⟨p₁, p₂, -⟩ := parts s
      rw [hs] at p₁ p₂
      rwa [hat, ← p₁, ← p₂]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hne, htop, hc⟩ := mem_collared.1 hs
    obtain ⟨p₁, p₂, p₃⟩ := parts s
    refine mem_collared.2 ⟨hne.image _, ?_, ?_⟩
    · rw [p₃]
      exact htop.imp (fun h => by rw [h, Finset.image_empty]) fun h => ⟨_, h, rfl⟩
    · rwa [p₁, p₂, p₃, hcond _ htop]

end Map

end PreAbstractSimplicialComplex
