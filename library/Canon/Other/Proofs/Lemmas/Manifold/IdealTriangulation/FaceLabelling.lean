import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Components
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.OfLabels
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ChordUnique
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.DevelopedPairs

/-!
# The labelling of the Farey model by the lifted faces of a triangulation

Seen from a base triangulation, a face of any triangulation lifts in one component of the Farey
model, up to deck transformations, to a triangle of cusps. These triangles realise the gluing, and
the chord of an edge is the chord of its developed lifts.

## Main definitions

* `Canon.IdealTriangulation.faceLabelling`

## Main results

* `Canon.IdealTriangulation.labels_faceLabelling_iff`
-/

noncomputable section

open scoped Manifold Topology
open Set Filter

namespace Canon.IdealTriangulation

open ModularWord FareyCusp TriangleGluing

variable {S : MarkedSurface} {T T' : IdealTriangulation S} [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord] {d : Fin T.numFaces × Fin 3}

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord] in
/-- The open triangle has a point. -/
private lemma exists_mem_stdTriangleInterior : stdTriangleInterior.Nonempty :=
  ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
    norm_num [stdTriangleInterior]⟩

/-- A chord of a lift of a boundary edge on developed sheets is a Farey edge. -/
lemma isEdge_of_isBoundary {j : Fin T'.numEdges} (hj : (T'.edge j).IsBoundary)
    {L : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}
    (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) :
    IsEdge (T.cuspFarey c) (T.cuspFarey c') := by
  obtain ⟨w, -, -, hc⟩ := exists_word_of_isBoundary hj h hN
  have he : IsEdge (w • FareyCusp.infty) ((w * flipGen) • FareyCusp.infty) := by
    rw [mul_smul, flipGen_smul_infty, ModularWord.isEdge_smul]
    simp [IsEdge, FareyCusp.det, FareyCusp.infty, FareyCusp.ofInt]
  rcases Sym2.eq_iff.1 hc with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ <;> rw [r₁, r₂]
  exacts [he, he.symm]

/-- Along each side of a lifted face on developed sheets runs a developed lift of the edge there. -/
lemma IsFaceLift.exists_side_lift {f : Fin T'.numFaces}
    {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {cs : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f G cs)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) (n : Fin 3) :
    ∃ L e e', T.LiftJoins T.fareyCocycle (T'.edge (T'.side f n)) L e e' ∧
      (∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) ∧
      (T'.sideEnd f n n = 0 ∧ e = cs n ∧ e' = cs (n + 1) ∨
        T'.sideEnd f n n = 1 ∧ e = cs (n + 1) ∧ e' = cs n) := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨L, e, e', hL, ht, hLs, hc⟩ := h.exists_liftJoins n hm
  exact ⟨L, e, e', hL, ⟨_, ht, hLs ▸ h.forall_mem_devDomain hN _
    (stdTriangleSide_subset_truncatedTriangle n (sidePath_image n ▸ mem_image_of_mem _ hm))⟩, hc⟩

/-- Sides of lifted faces on developed sheets do not cross. -/
lemma IsFaceLift.not_crosses {f f₂ : Fin T'.numFaces}
    {G G₂ : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {cs cs₂ : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f G cs)
    (h₂ : T.IsFaceLift T' T.fareyCocycle f₂ G₂ cs₂)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d))
    (hN₂ : ∃ z ∈ truncatedTriangle, G₂ z ∈ devDomain (T.IsNode d)) (n m : Fin 3) :
    ¬Crosses (T.cuspFarey (cs n)) (T.cuspFarey (cs (n + 1))) (T.cuspFarey (cs₂ m))
      (T.cuspFarey (cs₂ (m + 1))) := by
  obtain ⟨L, e, e', hL, hLN, hc⟩ := h.exists_side_lift hN n
  obtain ⟨L₂, e₂, e₂', hL₂, hL₂N, hc₂⟩ := h₂.exists_side_lift hN₂ m
  suffices key : ¬Crosses (T.cuspFarey e) (T.cuspFarey e') (T.cuspFarey e₂) (T.cuspFarey e₂') by
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rcases hc₂ with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact key
    · rwa [crosses_swap_right]
    · rwa [crosses_swap_left]
    · rwa [crosses_swap_left, crosses_swap_right]
  set j := T'.side f n
  set j' := T'.side f₂ m
  have hdisj : Disjoint (T'.edge j).inner (T'.edge j').inner ∨ T'.edge j' = T'.edge j := by
    rcases eq_or_ne j j' with e | e
    exacts [.inr (by rw [e]), .inl (T'.edge_disjoint e)]
  rcases (T'.edge j).isInterior_or_isBoundary with hj | hj
  · exact T.not_crosses_of_liftJoins d hj hdisj hL hL₂ hLN hL₂N
  rcases (T'.edge j').isInterior_or_isBoundary with hj' | hj'
  · rw [crosses_comm]
    exact T.not_crosses_of_liftJoins d hj'
      (hdisj.imp (fun h => h.symm) Eq.symm) hL₂ hL hL₂N hLN
  · exact (isEdge_of_isBoundary hj hL hLN).not_crosses (isEdge_of_isBoundary hj' hL₂ hL₂N)

variable (T) (T')

/-- The triangles of cusps of the developed lifts of a face. -/
def IsLiftedTriangle (d : Fin T.numFaces × Fin 3) (f : Fin T'.numFaces)
    (c : Fin 3 → FareyCusp) : Prop :=
  ∃ G cs, T.IsFaceLift T' T.fareyCocycle f G cs ∧
    (∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) ∧ c = T.cuspFarey ∘ cs

/-- Every face has a lift developed from the base dart of a component. -/
lemma exists_isLiftedTriangle (f : Fin T'.numFaces) :
    ∃ i c, T.IsLiftedTriangle T' (T.gluing.componentDart i) f c := by
  obtain ⟨g, y, hy, z, hz, hyz⟩ := exists_mem_openFace T T' f
  obtain ⟨i, w, hw⟩ := T.gluing.exists_develop_componentDart g
  obtain ⟨e, he⟩ := T.exists_inPiece_sheet g (stdTriangleInterior_subset_truncatedTriangle hy) w
  obtain ⟨G, cs, hG, hGz⟩ := T.exists_face_lift T' T.fareyCocycle f
    (stdTriangleInterior_subset_truncatedTriangle hz) (e := e) (he.2.1.symm.trans hyz)
  exact ⟨i, _, G, cs, hG, ⟨z, stdTriangleInterior_subset_truncatedTriangle hz,
    hGz ▸ ⟨g, y, w, he, hw⟩⟩, rfl⟩

/-- Every component has a developed lift of some face. -/
lemma exists_isLiftedTriangle_of_component (d : Fin T.numFaces × Fin 3) :
    ∃ f c, T.IsLiftedTriangle T' d f c := by
  obtain ⟨g, k⟩ := d
  obtain ⟨f, z, hz, y, hy, hzy⟩ := exists_mem_openFace T' T g
  have hw : T.gluing.develop (g, k) (rotGen ^ ((-k : Fin 3) : ℕ)) = (g, 0) := by
    rw [TriangleGluing.develop_rotGen_pow, Fin.cast_val_eq_self, add_neg_cancel]
  obtain ⟨e, he⟩ := T.exists_inPiece_sheet g (stdTriangleInterior_subset_truncatedTriangle hy) _
  obtain ⟨G, cs, hG, hGz⟩ := T.exists_face_lift T' T.fareyCocycle f
    (stdTriangleInterior_subset_truncatedTriangle hz) (e := e) (he.2.1.symm.trans hzy.symm)
  exact ⟨f, _, G, cs, hG, ⟨z, stdTriangleInterior_subset_truncatedTriangle hz,
    hGz ▸ ⟨g, y, _, he, hw⟩⟩, rfl⟩

variable {T T'}

/-- A deck transformation moves a lifted triangle to a lifted triangle. -/
lemma IsLiftedTriangle.smul {f : Fin T'.numFaces} {c : Fin 3 → FareyCusp} {γ : ModularWord}
    (hγ : γ ∈ T.gluing.deck d) (h : T.IsLiftedTriangle T' d f c) :
    T.IsLiftedTriangle T' d f (γ • c) := by
  obtain ⟨G, cs, hG, ⟨z, hz, hzN⟩, rfl⟩ := h
  exact ⟨_, _, hG.deck (T.commute_mulLeft γ), ⟨z, hz, T.deckMap_mem_devDomain d hγ hzN⟩,
    funext fun n => by simp [cuspFarey_cuspMap]⟩

/-- The developed lifts of a face lie in one component and form one orbit. -/
lemma IsLiftedTriangle.orbit {i i' : T.gluing.Component} {f : Fin T'.numFaces}
    {c c' : Fin 3 → FareyCusp} (h : T.IsLiftedTriangle T' (T.gluing.componentDart i) f c)
    (h' : T.IsLiftedTriangle T' (T.gluing.componentDart i') f c') :
    i = i' ∧ ∃ γ ∈ T.gluing.deck (T.gluing.componentDart i), γ • c = c' := by
  obtain ⟨G, cs, hG, hGN, rfl⟩ := h
  obtain ⟨G', cs', hG', hG'N, rfl⟩ := h'
  obtain ⟨z, hz⟩ := exists_mem_stdTriangleInterior
  have hzX := stdTriangleInterior_subset_truncatedTriangle hz
  obtain ⟨g, y, a, hp, hNa⟩ := hG.forall_mem_devDomain hGN z hzX
  have hN' := hG'.forall_mem_devDomain hG'N z hzX
  obtain ⟨b, hp'⟩ := exists_inPiece_of_face_eq (e := G' z) hp.1
    (hp.2.1.trans ((hG.proj_eq z hzX).trans (hG'.proj_eq z hzX).symm))
  have hNb := T.isNode_of_inPiece _ hN' hp'
  obtain rfl := T.gluing.eq_of_develop_componentDart hNa hNb
  have hγ : b * a⁻¹ ∈ T.gluing.deck (T.gluing.componentDart i) :=
    T.gluing.develop_eq_iff.1 (hNb.trans hNa.symm)
  have hp'' := T.inPiece_deckMap hp (b * a⁻¹)
  rw [inv_mul_cancel_right] at hp''
  have he : G' z = (deckMap T.fareyCocycle (Equiv.mulLeft (b * a⁻¹)) ∘ G) z :=
    T.eq_of_devMap_eq (e₀ := 0) _ hN' ⟨g, y, b, hp'', hNb⟩
      ((hG'.proj_eq z hzX).symm ▸ isInteriorPoint_of_mem_openFace T' ⟨z, hz, rfl⟩)
      ((devMap_eq hp').trans (devMap_eq hp'').symm)
  obtain ⟨-, rfl⟩ := hG'.eq_of_apply_eq (hG.deck (T.commute_mulLeft _)) hzX he
  exact ⟨rfl, _, hγ, funext fun n => (T.cuspFarey_cuspMap _ _).symm⟩

/-- Across each side of a lifted triangle lies one at the other dart. -/
lemma IsLiftedTriangle.opp {f : Fin T'.numFaces} {c : Fin 3 → FareyCusp} (n : Fin 3)
    (h : T.IsLiftedTriangle T' d f c) :
    ∃ c', T.IsLiftedTriangle T' d (T'.gluing.oppDart (f, n)).1 c' ∧
      c' (T'.gluing.oppDart (f, n)).2 = c (n + 1) ∧
      c' ((T'.gluing.oppDart (f, n)).2 + 1) = c n := by
  obtain ⟨G, cs, hG, hGN, rfl⟩ := h
  obtain ⟨L, e, e', hL, hLN, hc⟩ := hG.exists_side_lift hGN n
  by_cases hself : T'.gluing.oppDart (f, n) = (f, n)
  · have hb : (T'.edge (T'.side f n)).IsBoundary :=
      (T'.gluing_isBoundaryEdge_iff _).1 ((T'.gluing.oppDart_eq_self_iff (f, n)).1 hself)
    obtain ⟨γ, hγ, r₁, r₂⟩ := exists_deck_swap hb hL hLN
    refine ⟨γ • (T.cuspFarey ∘ cs), ?_, ?_⟩
    · rw [hself]
      exact IsLiftedTriangle.smul hγ ⟨G, cs, hG, hGN, rfl⟩
    · rw [hself]
      rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      exacts [⟨r₁, r₂⟩, ⟨r₂, r₁⟩]
  set q := T'.gluing.oppDart (f, n)
  have hq : T'.side q.1 q.2 = T'.side f n := T'.gluing.side_oppDart (f, n)
  have hd : T'.sideEnd f n n = 1 - T'.sideEnd q.1 q.2 q.2 :=
    (T'.sideEnd_eq_of_side_eq (p := (f, n)) (q := q) (Ne.symm hself) hq.symm).trans
      (T'.sideEnd_succ q.1 q.2)
  rw [← hq] at hL
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨G₂, cs₂, hG₂, hG₂s, hc₂⟩ := exists_faceLift_along hL hm
  have hG₂N : ∃ z ∈ truncatedTriangle, G₂ z ∈ devDomain (T.IsNode d) :=
    ⟨_, stdTriangleSide_subset_truncatedTriangle _ (sidePath_image q.2 ▸ mem_image_of_mem _ hm),
      hG₂s ▸ T.forall_mem_devDomain_of_liftJoins d hL hLN _
        ((T'.sideParam_bijOn_and_ends q.1 q.2).1.mapsTo hm)⟩
  refine ⟨_, ⟨G₂, cs₂, hG₂, hG₂N, rfl⟩, ?_⟩
  rcases hc with ⟨s₁, rfl, rfl⟩ | ⟨s₁, rfl, rfl⟩ <;>
    rcases hc₂ with ⟨s₂, t₁, t₂⟩ | ⟨s₂, t₁, t₂⟩
  · rw [s₁, s₂] at hd; norm_num at hd
  · exact ⟨congrArg T.cuspFarey t₂.symm, congrArg T.cuspFarey t₁.symm⟩
  · exact ⟨congrArg T.cuspFarey t₁.symm, congrArg T.cuspFarey t₂.symm⟩
  · rw [s₁, s₂] at hd; norm_num at hd

variable (T) (T')

/-- **The labelling**: the lifted triangles realise the gluing of any triangulation in the Farey
model of a base triangulation. -/
def faceLabelling :
    T'.gluing.FareyLabelling fun i => T.gluing.deck (T.gluing.componentDart i) where
  tri i := T.IsLiftedTriangle T' (T.gluing.componentDart i)
  positive := by
    rintro i f _ ⟨G, cs, hG, hN, rfl⟩
    exact hG.sbtw_corners hN
  smul _ hg h := h.smul hg
  orbit h h' := h.orbit h'
  exists_tri := T.exists_isLiftedTriangle T'
  nonempty _ := T.exists_isLiftedTriangle_of_component T' _
  rot_unique := by
    rintro i f f' _ _ k ⟨G, cs, hG, hN, rfl⟩ ⟨G', cs', hG', hN', rfl⟩ hr
    have h₀ := hr 0
    have h₁ := hr 1
    rw [zero_add] at h₀
    rw [add_comm 1 k] at h₁
    obtain ⟨hf, hk⟩ := Prod.ext_iff.1 (hG.dart_eq_of_chord_eq hG' hN hN' (k := k) (k₂ := 0)
      h₀.symm h₁.symm)
    exact ⟨hf.symm, hk⟩
  opp n h := h.opp n
  noncrossing := by
    rintro i f f' _ _ n m ⟨G, cs, hG, hN, rfl⟩ ⟨G', cs', hG', hN', rfl⟩
    exact hG.not_crosses hG' hN hN' n m
  boundary := by
    rintro i f _ n ⟨G, cs, hG, hN, rfl⟩ hself
    obtain ⟨L, e, e', hL, hLN, hc⟩ := hG.exists_side_lift hN n
    have := isEdge_of_isBoundary ((T'.gluing_isBoundaryEdge_iff _).1
      ((T'.gluing.oppDart_eq_self_iff (f, n)).1 hself)) hL hLN
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [this, this.symm]

/-- The labelled chords of an edge are its developed chords. -/
theorem labels_faceLabelling_iff (i : T.gluing.Component) (j : Fin T'.numEdges) (p q : FareyCusp) :
    (T.faceLabelling T').Labels i j p q ↔
      s(p, q) ∈ T.devPairs (T.gluing.componentDart i) (T'.edge j) := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨f, _, n, ⟨G, cs, hG, hN, rfl⟩, rfl, rfl, rfl⟩
    obtain ⟨L, e, e', hL, ⟨s, hs, hLs⟩, hc⟩ := hG.exists_side_lift hN n
    refine (T.mem_devPairs_iff _ hs).2 ⟨L, e, e', hL, hLs, ?_⟩
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [rfl, Sym2.eq_swap]
  · intro hpq
    obtain ⟨L, c, c', hL, hLm, he⟩ := (T.mem_devPairs_iff _ hm).1 hpq
    obtain ⟨⟨f, n⟩, rfl⟩ := T'.exists_side_eq j
    obtain ⟨G, cs, hG, hGs, hc⟩ := exists_faceLift_along hL hm
    have hl : (T.faceLabelling T').Labels i (T'.side f n) (T.cuspFarey (cs n))
        (T.cuspFarey (cs (n + 1))) :=
      ⟨f, _, n, ⟨G, cs, hG, ⟨_, stdTriangleSide_subset_truncatedTriangle n
        (sidePath_image n ▸ mem_image_of_mem _ hm), hGs ▸ T.forall_mem_devDomain_of_liftJoins _ hL
          ⟨_, hm, hLm⟩ _ ((T'.sideParam_bijOn_and_ends f n).1.mapsTo hm)⟩, rfl⟩, rfl, rfl, rfl⟩
    rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hl, hl.symm, hl.symm, hl]

end Canon.IdealTriangulation

end
