import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyCocycle

/-!
# The crossed diagonal of two adjacent faces

An arc running through two adjacent faces, from the corner opposite their common edge in one of
them to that in the other, lifts to an arc between these corners on two adjacent sheets. In the
Farey covering these cusps are separated by a Farey edge, so they span no Farey edge and the arc
is isotopic to no edge of the triangulation.

## Main results

* `Canon.IdealTriangulation.exists_liftJoins_across`
* `Canon.IdealTriangulation.not_isIsotopic_edge_of_across`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Of two darts on one edge in different faces, the first is the only one in its face. -/
lemma eq_side_of_two_faces {f g : Fin T.numFaces} {k l k' : Fin 3} (hne : f ≠ g)
    (h : T.side f k = T.side g l) (h' : T.side f k' = T.side f k) : k' = k := by
  by_contra hk
  exact hne (congrArg Prod.fst (T.gluing.eq_of_third_dart (p := (f, k)) (q := (f, k'))
    (r := (g, l)) h' h.symm (fun e => hk (congrArg Prod.snd e))
    fun e => hne (congrArg Prod.fst e).symm))

section Lift

variable {A : Type*} (w : Fin T.numFaces → Fin 3 → Equiv.Perm A) [TopologicalSpace A]
  [DiscreteTopology A]

/-- A lift of a path through two adjacent faces, from the corner of the first opposite their
common edge to that of the second, joins these corners on sheets joined across the edge. -/
theorem liftJoins_across {f g : Fin T.numFaces} {k l : Fin 3} (hne : f ≠ g)
    (h : T.side f k = T.side g l) {γ : ℝ → S.carrier}
    (hγ : γ '' Ioo 0 1 ⊆ T.openFace f ∪ T.openFace g ∪ (T.edge (T.side f k)).inner)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ᶠ s in 𝓝[>] 0, u s ∈ stdTriangleInterior ∧ T.face f (u s) = γ s)
    (hu' : Tendsto u (𝓝[>] 0) (𝓝 (stdTriangleVertex (k + 2))))
    (hv : ∀ᶠ s in 𝓝[<] 1, v s ∈ stdTriangleInterior ∧ T.face g (v s) = γ s)
    (hv' : Tendsto v (𝓝[<] 1) (𝓝 (stdTriangleVertex (l + 2))))
    {G : ℝ → T.CrossingSpace w} (hG : ContinuousOn G (Ioo 0 1))
    (hp : ∀ s ∈ Ioo (0 : ℝ) 1, (T.crossingProj w (G s)).1 = γ s) :
    ∃ a₀ b₀, w f k a₀ = w g l b₀ ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ T.openFace f → T.sheet w (.inl f) (G s) = a₀) ∧
      T.LiftJoins w γ G (T.cuspMk w f (k + 2) a₀) (T.cuspMk w g (l + 2) b₀) := by
  classical
  obtain ⟨hδ₀, hδ₁, -⟩ := T.isSmallDepth_depth
  set i := T.side f k
  have hfg : Disjoint (T.openFace f) (T.openFace g) := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, e⟩
    exact hne (T.eq_of_face_eq_interior (stdTriangleInterior_subset hy) hz e).1.symm
  let τ : T.CrossingSpace w → A := fun e =>
    if (T.crossingProj w e).1 ∈ T.openFace f then w f k (T.sheet w (.inl f) e)
    else if (T.crossingProj w e).1 ∈ T.openFace g then w g l (T.sheet w (.inl g) e)
    else T.sheet w (.inr i) e
  have hproj : ∀ {U : Set S.carrier} {e}, IsOpen U → (T.crossingProj w e).1 ∈ U →
      ∀ᶠ e' in 𝓝 e, (T.crossingProj w e').1 ∈ U := fun hU hx =>
    ((continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).continuousAt
      ).preimage_mem_nhds (hU.mem_nhds hx)
  have hloc : ∀ e, (T.crossingProj w e).1 ∈ T.openFace f ∪ T.openFace g ∪ (T.edge i).inner →
      ∀ᶠ e' in 𝓝 e, τ e' = τ e := by
    rintro e ((he | he) | he)
    · filter_upwards [hproj (T.isOpen_openFace f) he,
        T.eventually_sheet_eq w (c := .inl f) (e := e) he] with e' he' hs
      simp only [τ, if_pos he, if_pos he', hs]
    · filter_upwards [hproj (T.isOpen_openFace g) he,
        T.eventually_sheet_eq w (c := .inl g) (e := e) he] with e' he' hs
      simp only [τ, if_pos he, if_pos he', if_neg (disjoint_right.1 hfg he),
        if_neg (disjoint_right.1 hfg he'), hs]
    · have hstar : (T.crossingProj w e).1 ∈ T.edgeStar i := .inl he
      filter_upwards [hproj (T.isOpen_edgeStar i) hstar,
        T.eventually_sheet_eq w (c := .inr i) (e := e) hstar] with e' he' hs
      have hτe : τ e = T.sheet w (.inr i) e :=
        (if_neg (disjoint_left.1 (T.edge_face_disjoint i f) he)).trans
          (if_neg (disjoint_left.1 (T.edge_face_disjoint i g) he))
      rw [hτe]
      simp only [τ]
      split_ifs with h₁ h₂
      · obtain ⟨j, hj, hx⟩ := T.exists_sector_of_mem_edgeStar he' h₁
        rw [T.eq_side_of_two_faces hne h hj] at hx
        rw [← T.sheet_edgeStar w hx]
        exact hs
      · obtain ⟨j, hj, hx⟩ := T.exists_sector_of_mem_edgeStar he' h₂
        rw [T.eq_side_of_two_faces (Ne.symm hne) h.symm (hj.trans h)] at hx
        rw [← T.sheet_edgeStar w hx, ← h]
        exact hs
      · exact hs
  have hcu : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 - T.depth < stdTriangleCoord (k + 2) (u s) := by
    refine ((continuous_stdTriangleCoord (k + 2)).continuousAt.tendsto.comp hu').eventually
      (eventually_gt_nhds ?_)
    rw [stdTriangleCoord_vertex, if_pos rfl]
    linarith
  have hcv : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 - T.depth < stdTriangleCoord (l + 2) (v s) := by
    refine ((continuous_stdTriangleCoord (l + 2)).continuousAt.tendsto.comp hv').eventually
      (eventually_gt_nhds ?_)
    rw [stdTriangleCoord_vertex, if_pos rfl]
    linarith
  have hI₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hreg : ∀ s ∈ Ioo (0 : ℝ) 1,
      (T.crossingProj w (G s)).1 ∈ T.openFace f ∪ T.openFace g ∪ (T.edge i).inner :=
    fun s hs => hp s hs ▸ hγ (mem_image_of_mem _ hs)
  have hτ : ∀ s ∈ Ioo (0 : ℝ) 1, τ (G s) = τ (G (1 / 2)) := fun s hs =>
    isPreconnected_Ioo.constant (f := fun s => τ (G s))
      (fun r hr => (tendsto_congr' (f₂ := fun _ => τ (G r))
        ((hG r hr).eventually (hloc _ (hreg r hr)))).2 tendsto_const_nhds)
      hs hI₀
  refine ⟨(w f k)⁻¹ (τ (G (1 / 2))), (w g l)⁻¹ (τ (G (1 / 2))), by simp, fun s hs hf => ?_,
    hG, hp, ?_, ?_⟩
  · have hmem : (T.crossingProj w (G s)).1 ∈ T.openFace f := (hp s hs).symm ▸ hf
    rw [← hτ s hs]
    simp [τ, hmem]
  · filter_upwards [hu, hcu, Ioo_mem_nhdsGT zero_lt_one] with s hus hn hs
    obtain ⟨hi, he⟩ := hus
    have hmem : (T.crossingProj w (G s)).1 ∈ T.openFace f := hp s hs ▸ ⟨_, hi, he⟩
    refine ⟨_, ⟨u s, he.trans (hp s hs).symm, hn, .inl ⟨hi, ?_⟩⟩, rfl⟩
    rw [← hτ s hs]
    simp [τ, hmem]
  · filter_upwards [hv, hcv, Ioo_mem_nhdsLT zero_lt_one] with s hvs hn hs
    obtain ⟨hi, he⟩ := hvs
    have hmem : (T.crossingProj w (G s)).1 ∈ T.openFace g := hp s hs ▸ ⟨_, hi, he⟩
    refine ⟨_, ⟨v s, he.trans (hp s hs).symm, hn, .inl ⟨hi, ?_⟩⟩, rfl⟩
    rw [← hτ s hs]
    simp [τ, hmem, disjoint_right.1 hfg hmem]

/-- An arc through two adjacent faces from the corner of the first opposite their common edge to
that of the second lifts to an arc between these corners on sheets joined across the edge. -/
theorem exists_liftJoins_across {f g : Fin T.numFaces} {k l : Fin 3} (hne : f ≠ g)
    (h : T.side f k = T.side g l) (a : IdealArc S)
    (ha : a.inner ⊆ T.openFace f ∪ T.openFace g ∪ (T.edge (T.side f k)).inner)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ᶠ s in 𝓝[>] 0, u s ∈ stdTriangleInterior ∧ T.face f (u s) = a s)
    (hu' : Tendsto u (𝓝[>] 0) (𝓝 (stdTriangleVertex (k + 2))))
    (hv : ∀ᶠ s in 𝓝[<] 1, v s ∈ stdTriangleInterior ∧ T.face g (v s) = a s)
    (hv' : Tendsto v (𝓝[<] 1) (𝓝 (stdTriangleVertex (l + 2)))) (a₀ : A) :
    ∃ G b₀, w f k a₀ = w g l b₀ ∧
      T.LiftJoins w a G (T.cuspMk w f (k + 2) a₀) (T.cuspMk w g (l + 2) b₀) := by
  obtain ⟨s₀, hs₀, hui, hue⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and hu).exists
  set x : S.punctured := ⟨a s₀, a.notMem_marked _ hs₀⟩
  have hx : x ∈ T.chartSet (.inl f) := show a s₀ ∈ T.openFace f from ⟨_, hui, hue⟩
  obtain ⟨G, c, c', hj, hGs⟩ := exists_liftJoins (T := T) (w := w) a hs₀
    (congrArg Subtype.val (T.crossingProj_sheetPoint w hx a₀))
  obtain ⟨a₁, b₁, hab, hsheet, hj'⟩ :=
    T.liftJoins_across w hne h ha hu hu' hv hv' hj.1 hj.2.1
  obtain rfl : a₁ = a₀ := by rw [← hsheet s₀ hs₀ hx, hGs, T.sheet_sheetPoint w hx]
  exact ⟨G, b₁, hab, hj'⟩

end Lift

open FareyCusp ModularWord in
/-- The corners opposite a common side of two adjacent Farey triangles span no Farey edge. -/
lemma not_isEdge_corner_of_turn {a b : ModularWord} {k l : Fin 3}
    (h : b * rotGen ^ (l : ℕ) = a * rotGen ^ (k : ℕ) * flipGen) :
    ¬IsEdge (corner a (k + 2)) (corner b (l + 2)) := by
  intro hedge
  obtain ⟨c₁, c₂⟩ := corner_of_turn h
  have pos : ∀ (c : ModularWord) (j : Fin 3),
      0 < turn (corner c j) (corner c (j + 1)) (corner c (j + 2)) := fun c j => by
    have h₀ := sbtw_iff.1 (sbtw_corner c)
    have h₁ := (turn_cyclic (corner c 0) (corner c 1) (corner c 2)).symm ▸ h₀
    have h₂ := (turn_cyclic (corner c 1) (corner c 2) (corner c 0)).symm ▸ h₁
    fin_cases j <;> assumption
  refine (isEdge_corner a ((show ∀ j : Fin 3, j ≠ j + 1 by decide) k)).not_crosses hedge ?_
  rw [crosses_iff_turn]
  refine mul_neg_of_neg_of_pos ?_ ?_
  · rw [turn_reverse, turn_cyclic]
    linarith [pos a k, turn_cyclic (corner a k) (corner a (k + 1)) (corner a (k + 2))]
  · have := pos b l
    rw [c₁, c₂] at this
    linarith [turn_cyclic (corner a (k + 1)) (corner a k) (corner b (l + 2))]

open FareyCusp ModularWord in
/-- **The crossed diagonal is isotopic to no edge**: an arc through two adjacent faces between the
corners opposite their common edge. -/
theorem not_isIsotopic_edge_of_across {f g : Fin T.numFaces} {k l : Fin 3} (hne : f ≠ g)
    (h : T.side f k = T.side g l) (a : IdealArc S)
    (ha : a.inner ⊆ T.openFace f ∪ T.openFace g ∪ (T.edge (T.side f k)).inner)
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ᶠ s in 𝓝[>] 0, u s ∈ stdTriangleInterior ∧ T.face f (u s) = a s)
    (hu' : Tendsto u (𝓝[>] 0) (𝓝 (stdTriangleVertex (k + 2))))
    (hv : ∀ᶠ s in 𝓝[<] 1, v s ∈ stdTriangleInterior ∧ T.face g (v s) = a s)
    (hv' : Tendsto v (𝓝[<] 1) (𝓝 (stdTriangleVertex (l + 2)))) (j : Fin T.numEdges) :
    ¬a.IsIsotopic (T.edge j) := by
  intro hiso
  let : TopologicalSpace ModularWord := ⊥
  have : DiscreteTopology ModularWord := ⟨rfl⟩
  obtain ⟨G, b₀, hb, hj⟩ := T.exists_liftJoins_across T.fareyCocycle hne h a ha hu hu' hv hv' 1
  have hmem : s(T.cuspMk T.fareyCocycle f (k + 2) 1, T.cuspMk T.fareyCocycle g (l + 2) b₀) ∈
      T.cuspPairs T.fareyCocycle (T.edge j) :=
    (cuspPairs_eq_of_isIsotopic (T := T) (w := T.fareyCocycle) hiso).subset ⟨G, _, _, hj, rfl⟩
  rw [← T.side_primaryDart j, T.cuspPairs_edge] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hedge : ∀ i : Fin 3,
      IsEdge (T.cuspFarey (T.cuspMk T.fareyCocycle (T.primaryDart j).1 i c))
        (T.cuspFarey (T.cuspMk T.fareyCocycle (T.primaryDart j).1 (i + 1) c)) :=
    fun i => isEdge_corner c ((show ∀ j : Fin 3, j ≠ j + 1 by decide) i)
  refine not_isEdge_corner_of_turn
    (T.crossingWord_eq (p := (f, k)) (q := (g, l)) (fun e => hne (congrArg Prod.fst e)) h
      (by simpa using hb) : b₀ * rotGen ^ (l : ℕ) = 1 * rotGen ^ (k : ℕ) * flipGen) ?_
  rcases Sym2.eq_iff.1 hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · simpa [e₁, e₂] using hedge (T.primaryDart j).2
  · simpa [e₁, e₂] using (hedge (T.primaryDart j).2).symm

end Canon.IdealTriangulation

end
