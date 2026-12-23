/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollarStarring
import Canon.Lemmas.SimplicialComplex.Deletion
import Canon.Lemmas.SimplicialComplex.SingularManifold

/-!
# The completion of a cone cylinder

A complex with the cone cylinder below it is completed by the cone at a new vertex over the
bottom.  Starring and renaming the top act on the completion in the same way, the carriers of a
simplex lie in one simplex of the base, and away from the new vertex the
completion is the cylinder.

* `PreAbstractSimplicialComplex.collaredCompletion`: the completion.
* `PreAbstractSimplicialComplex.collaredCompletion_stellarSubdivisionB`,
  `PreAbstractSimplicialComplex.collaredCompletion_map`: starring and renaming.
* `PreAbstractSimplicialComplex.exists_face_carriers`: the carriers of a simplex.
-/

open Function

noncomputable section

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V V' W W' : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq V'] [DecidableEq W]
  [DecidableEq W']

/-- A complex with the cone cylinder below it, completed by the cone at `⊤` over the bottom. -/
def collaredCompletion (L : PreAbstractSimplicialComplex U) (A : PreAbstractSimplicialComplex V)
    (car : V → Finset W) (ι : U → W) :
    PreAbstractSimplicialComplex (WithTop (CollarVertex U V)) :=
  coneOff (collared L A car ι) L CollarVertex.bottom

/-- The map of the vertices of a completed cone cylinder given by a map of the top. -/
def CollarVertex.mapTopTop (e : V → V') :
    WithTop (CollarVertex U V) → WithTop (CollarVertex U V') :=
  WithTop.map (CollarVertex.mapTop e)

variable {L : PreAbstractSimplicialComplex U} {A : PreAbstractSimplicialComplex V}
  {car : V → Finset W} {ι : U → W} {car' : V' → Finset W'} {ι' : U → W'}

omit [DecidableEq U] [DecidableEq V] [DecidableEq V'] in
/-- A map of the top keeps the kind of a vertex and the vertices of the bottom. -/
theorem CollarVertex.mapTop_eq_bottom {e : V → V'} {a : CollarVertex U V} {u : U} :
    mapTop e a = bottom u ↔ a = bottom u := by
  cases a <;> simp [mapTop]

/-- The faces of a completed cone cylinder at the new vertex lie over the bottom. -/
theorem exists_of_top_mem {t : Finset (WithTop (CollarVertex U V))}
    (ht : t ∈ (collaredCompletion L A car ι).faces) (h : ⊤ ∈ t) :
    ∃ s, (s = ∅ ∨ s ∈ L.faces) ∧
      t ⊆ insert ⊤
        (s.image fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) := by
  obtain ⟨-, ⟨r, -, rfl⟩ | h'⟩ := ht
  · simp at h
  · exact h'

/-- A simplex of the bottom spans a simplex with the new vertex. -/
theorem insert_top_mem {s : Finset U} (hs : s ∈ L.faces) :
    insert ⊤ (s.image fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) ∈
      (collaredCompletion L A car ι).faces :=
  ⟨Finset.insert_nonempty _ _, Or.inr ⟨s, Or.inr hs, subset_rfl⟩⟩

/-- The bottom of a simplex of a cone cylinder is a simplex. -/
theorem bottomPart_mem {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L A car ι).faces) {u : U} (hu : bottom u ∈ t) :
    bottomPart t ∈ L.faces := by
  have hne : bottomPart t ≠ ∅ := Finset.ne_empty_of_mem (mem_bottomPart.2 hu)
  obtain ⟨-, -, ⟨h, -⟩ | ⟨-, h, -⟩⟩ := mem_collared.1 ht
  · exact absurd h hne
  · exact (h.resolve_left hne).2

/-- Away from the new vertex the completion is the cone cylinder. -/
theorem mem_collaredCompletion_image {r : Finset (CollarVertex U V)} :
    r.image ((↑) : CollarVertex U V → WithTop (CollarVertex U V)) ∈
        (collaredCompletion L A car ι).faces ↔ r ∈ (collared L A car ι).faces := by
  constructor
  · rintro ⟨hne, ⟨r', hr', he⟩ | ⟨s, hs, hsub⟩⟩
    · exact Finset.image_injective WithTop.coe_injective he ▸ hr'
    · have hrs : ∀ x ∈ r, ∃ u ∈ s, bottom u = x := fun x hx => by
        simpa using hsub (Finset.mem_image_of_mem _ hx)
      have hne' : r.Nonempty := Finset.image_nonempty.1 hne
      have htp : topPart r = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
        obtain ⟨u, -, h⟩ := hrs _ (mem_topPart.1 hv)
        cases h
      have hcp : centrePart r = ∅ := Finset.eq_empty_of_forall_notMem fun σ hσ => by
        obtain ⟨u, -, h⟩ := hrs _ (mem_centrePart.1 hσ)
        cases h
      have hbs : bottomPart r ⊆ s := fun u hu => by
        obtain ⟨u', hu', h⟩ := hrs _ (mem_bottomPart.1 hu)
        exact bottom.inj h ▸ hu'
      have hb : (bottomPart r).Nonempty := by
        obtain ⟨x, hx⟩ := hne'
        obtain ⟨u, -, rfl⟩ := hrs x hx
        exact ⟨u, mem_bottomPart.2 hx⟩
      have hsL : s ∈ L.faces := hs.resolve_left (hb.mono hbs).ne_empty
      refine mem_collared.2 ⟨hne', Or.inl htp, Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · simp [hcp]
      · simp [htp]
      · exact mem_faces_of_subset hsL hbs hb
      · simp [htp]
      · simp [hcp]
  · exact fun hr => ⟨((collared L A car ι).isRelLowerSet_faces hr).1.image _, Or.inl ⟨r, hr, rfl⟩⟩

/-- Deleting the new vertex gives the cone cylinder. -/
theorem deletion_collaredCompletion :
    (collaredCompletion L A car ι).deletion ⊤ = (collared L A car ι).map (↑) := by
  refine SetLike.ext fun t => ?_
  change t ∈ ((collaredCompletion L A car ι).deletion ⊤).faces ↔
    t ∈ ((collared L A car ι).map (↑)).faces
  rw [mem_deletion, mem_faces_map]
  constructor
  · rintro ⟨ht, htop⟩
    have hmem : ∀ a ∈ t, ∃ x : CollarVertex U V, (x : WithTop (CollarVertex U V)) = a :=
      fun a ha => ⟨_, WithTop.coe_untop a fun h => htop (h ▸ ha)⟩
    obtain ⟨r, -, hr⟩ := Finset.subset_image_iff.1
      (show t ⊆ (t.preimage _ WithTop.coe_injective.injOn).image (↑) from fun a ha => by
        obtain ⟨x, rfl⟩ := hmem a ha
        exact Finset.mem_image_of_mem _ (Finset.mem_preimage.2 ha))
    subst hr
    exact ⟨r, mem_collaredCompletion_image.1 ht, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mem_collaredCompletion_image.2 hr, by simp⟩

/-- A vertex of a completed cone cylinder at the top is a vertex of the top. -/
theorem mem_vertices_of_top_mem {v : V}
    (h : ((top v : CollarVertex U V) : WithTop (CollarVertex U V)) ∈
      (collaredCompletion L A car ι).vertices) :
    v ∈ A.vertices := by
  obtain ⟨-, ⟨r, hr, he⟩ | ⟨s, -, hsub⟩⟩ := h
  · have hv : top v ∈ r := by
      have : ((top v : CollarVertex U V) : WithTop (CollarVertex U V)) ∈ r.image (↑) :=
        he ▸ Finset.mem_singleton_self _
      simpa using this
    rcases (mem_collared.1 hr).2.1 with h | h
    · exact absurd h (Finset.ne_empty_of_mem (mem_topPart.2 hv))
    · exact subset_vertices_of_mem h (mem_topPart.2 hv)
  · simp at hsub

omit [DecidableEq V'] in
/-- A map of the top that is injective on its vertices is injective on those of the
completion. -/
theorem injOn_mapTopTop {e : V → V'} (he : Set.InjOn e A.vertices) :
    Set.InjOn (mapTopTop e) (collaredCompletion L A car ι).vertices := by
  intro a ha b hb hab
  induction a with
  | top => induction b with
    | top => rfl
    | coe b => simp [mapTopTop] at hab
  | coe a => induction b with
    | top => simp [mapTopTop] at hab
    | coe b =>
      simp only [mapTopTop, WithTop.map_coe, WithTop.coe_inj] at hab
      cases a <;> cases b <;> simp_all [mapTop]
      exact he (mem_vertices_of_top_mem ha) (mem_vertices_of_top_mem hb) hab

/-- **Starring an edge of the top stars the completion at the same edge.** -/
theorem collaredCompletion_stellarSubdivisionB {u v w : V} (hcw : car w = car u ∪ car v)
    (hw : w ∉ A.vertices) :
    collaredCompletion L (A.stellarSubdivisionB {u, v} w) car ι =
      (collaredCompletion L A car ι).stellarSubdivisionB
        {((top u : CollarVertex U V) : WithTop (CollarVertex U V)),
          ((top v : CollarVertex U V) : WithTop (CollarVertex U V))}
        (top w : CollarVertex U V) := by
  rw [collaredCompletion, collared_stellarSubdivisionB hcw hw,
    coneOff_stellarSubdivisionB (Finset.insert_nonempty _ _) (by simp) (by simp)]
  simp [collaredCompletion]

omit [DecidableEq U] in
/-- Completions commute with maps that fix the bottom. -/
theorem coneOff_map {K : PreAbstractSimplicialComplex V} {g : V → V'} {j : U → V} {j' : U → V'}
    (hj : ∀ u, g (j u) = j' u) :
    coneOff (K.map g) L j' = (coneOff K L j).map (WithTop.map g) := by
  refine SetLike.ext fun t => ?_
  change t ∈ (coneOff (K.map g) L j').faces ↔
    t ∈ ((coneOff K L j).map (WithTop.map g)).faces
  rw [mem_faces_map]
  have hcoe : ∀ r : Finset V, (r.image ((↑) : V → WithTop V)).image (WithTop.map g) =
      (r.image g).image ((↑) : V' → WithTop V') := fun r => by
    simp only [Finset.image_image]
    rfl
  have hcone : ∀ s : Finset U, (insert ⊤ (s.image fun u => (j u : WithTop V))).image
      (WithTop.map g) = insert ⊤ (s.image fun u => (j' u : WithTop V')) := fun s => by
    rw [Finset.image_insert, WithTop.map_top, Finset.image_image]
    exact congrArg _ (Finset.image_congr fun u _ => by simp [hj])
  constructor
  · rintro ⟨hne, ⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨s, hs, hsub⟩⟩
    · exact ⟨r.image (↑), ⟨(K.isRelLowerSet_faces hr).1.image _, Or.inl ⟨r, hr, rfl⟩⟩, hcoe r⟩
    · rw [← hcone] at hsub
      obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 hsub
      exact ⟨r, ⟨Finset.image_nonempty.1 hne, Or.inr ⟨s, hs, hr⟩⟩, rfl⟩
  · rintro ⟨_, ⟨hne, ⟨r, hr, rfl⟩ | ⟨s, hs, hsub⟩⟩, rfl⟩
    · exact ⟨hne.image _, Or.inl ⟨r.image g, ⟨r, hr, rfl⟩, (hcoe r).symm⟩⟩
    · exact ⟨hne.image _, Or.inr ⟨s, hs, hcone s ▸ Finset.image_subset_image hsub⟩⟩

/-- **A renaming of the top that matches the carriers over the bottom renames the completion.** -/
theorem collaredCompletion_map {e : V → V'}
    (h : ∀ a ∈ A.faces, ∀ σ ∈ L.faces,
      (a.image e).biUnion car' ⊆ σ.image ι' ↔ a.biUnion car ⊆ σ.image ι) :
    collaredCompletion L (A.map e) car' ι' =
      (collaredCompletion L A car ι).map (mapTopTop e) := by
  rw [collaredCompletion, collared_map h]
  exact coneOff_map fun _ => rfl

/-- The carriers of a simplex of a cone cylinder lie in one simplex of the base. -/
theorem exists_face_carriers {K : Set (Finset W)}
    (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M)
    (hL : ∀ σ ∈ L.faces, σ.image ι ∈ K) {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L A car ι).faces) :
    ∃ M ∈ K, (∀ v, top v ∈ t → car v ⊆ M) ∧ (∀ u, bottom u ∈ t → ι u ∈ M) ∧
      ∀ σ, centre σ ∈ t → σ.1.image ι ⊆ M := by
  obtain ⟨-, htop, hc⟩ := mem_collared.1 ht
  have hcarMem : ∀ v, top v ∈ t → car v ⊆ (topPart t).biUnion car := fun v hv =>
    Finset.subset_biUnion_of_mem car (mem_topPart.2 hv)
  have honly : centrePart t = ∅ → bottomPart t = ∅ →
      ∃ M ∈ K, (∀ v, top v ∈ t → car v ⊆ M) ∧ (∀ u, bottom u ∈ t → ι u ∈ M) ∧
        ∀ σ, centre σ ∈ t → σ.1.image ι ⊆ M := by
    intro hC hb
    have hne : (topPart t).Nonempty := by
      obtain ⟨x, hx⟩ := ((collared L A car ι).isRelLowerSet_faces ht).1
      rcases x with v | u | σ
      · exact ⟨v, mem_topPart.2 hx⟩
      · exact absurd hb (Finset.ne_empty_of_mem (mem_bottomPart.2 hx))
      · exact absurd hC (Finset.ne_empty_of_mem (mem_centrePart.2 hx))
    obtain ⟨M, hM, hsub⟩ := hcar _ (htop.resolve_left hne.ne_empty)
    exact ⟨M, hM, fun v hv => (hcarMem v hv).trans hsub,
      fun u hu => absurd hb (Finset.ne_empty_of_mem (mem_bottomPart.2 hu)),
      fun σ hσ => absurd hC (Finset.ne_empty_of_mem (mem_centrePart.2 hσ))⟩
  rcases hc with ⟨hb, hC⟩ | ⟨hC, hB, -, hle⟩
  · exact honly hC hb
  · rcases (centrePart t).eq_empty_or_nonempty with h0 | hne
    · rcases (bottomPart t).eq_empty_or_nonempty with hb | hb
      · exact honly h0 hb
      · obtain ⟨hnt, hbL⟩ := hB.resolve_left hb.ne_empty
        exact ⟨_, hL _ hbL, fun v hv => absurd ⟨v, mem_topPart.2 hv⟩ hnt,
          fun u hu => Finset.mem_image_of_mem ι (mem_bottomPart.2 hu),
          fun σ hσ => absurd h0 (Finset.ne_empty_of_mem (mem_centrePart.2 hσ))⟩
    · obtain ⟨σ, hσ, hmax⟩ :=
        Finset.exists_max_image (centrePart t) (fun σ => σ.1.card) hne
      refine ⟨_, hL _ (hC σ hσ).1, fun v hv => (hcarMem v hv).trans (hle σ hσ).2,
        fun u hu => Finset.mem_image_of_mem ι ((hle σ hσ).1 (mem_bottomPart.2 hu)),
        fun τ hτ => Finset.image_subset_image ?_⟩
      rcases (hC σ hσ).2 τ (mem_centrePart.2 hτ) with h | h
      · exact (Finset.eq_of_subset_of_card_le h (hmax τ (mem_centrePart.2 hτ))).ge
      · exact h

end PreAbstractSimplicialComplex

end
