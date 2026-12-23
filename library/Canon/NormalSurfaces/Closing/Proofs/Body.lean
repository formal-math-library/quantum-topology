/-
A grown body is a union of balls.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Bodies
import Canon.NormalSurfaces.BallJoins.Proofs.BallUnion
import Canon.NormalSurfaces.Closing.Proofs.Plates

/-!
# The body of a growth

In a glued closed 3-manifold the vertex balls are disjoint balls.  An edge between two classes
puts a column between two of them, and the third edge of a triangle puts the plate of the face
and the column, each along a disc of its sphere.  So the body stays a union of disjoint balls,
and the count of the growth holds with the classes of vertices for merges.

## Main results

* `NormalSurfaces.exists_isBallUnion_grownBody`: the body and its count.
-/

open Set TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- The vertex balls are a union of balls. -/
theorem isBallUnion_grownBody_empty (hM : TopManifold.IsClosedManifold 3 g.space) :
    IsBallUnion (grownBody g (∅ : Set g.EndPair) ∅) := by
  refine ⟨g.Vertices, inferInstance, fun v => cornerCap g v.1,
    fun v w hvw => disjoint_cornerCap fun e => hvw (Subtype.ext e), fun v => ?_, ?_⟩
  · obtain ⟨⟨t, a⟩, hc⟩ := exists_cornerClass v.2
    dsimp only
    rw [← hc, cornerClass, cornerCap_eq_vertexBall]
    exact exists_isBallPair_vertexBall hM t a
  · ext z
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
    rw [mem_iUnion, grownBody, mk_mem_glueImage_iff g (glued_mem_grownPart g (by simp))]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨a, ha, -⟩ := mk_mem_cornerCap_iff.1 hv
      exact .inl ⟨a, ha⟩
    · rintro (⟨a, ha⟩ | ⟨i, j, -, hK, -⟩ | ⟨a, ha, -⟩)
      · exact ⟨⟨g.endPair (t, a, a), rfl⟩, mk_mem_cornerCap_iff.2 ⟨a, ha, rfl⟩⟩
      · exact hK.elim
      · simp at ha

/-- A column between two classes keeps a union of balls. -/
theorem isBallUnion_grownBody_tree (hM : TopManifold.IsClosedManifold 3 g.space)
    (hrev : g.HasNoReversedEdge) {K : Set g.EndPair} (hK : GrownEdges g K)
    {F : Finset (Fin n × Fin 4)} (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    (hS : IsBallUnion (grownBody g K F)) (t : Fin n) {i j : Fin 4} (hij : i ≠ j)
    (hcon : ¬EdgesConnect g K (g.endPair (t, i, i)) (g.endPair (t, j, j))) :
    IsBallUnion (grownBody g (addEdge g K (g.endPair (t, i, j))) F) := by
  rw [grownBody_addEdge]
  have hCK : g.endPair (t, i, j) ∉ K := fun hm => hcon (.rel _ _ ⟨_, hm, rfl, rfl⟩)
  refine hS.union_two_discs hM (isBallPair_edgeColumn hrev t hij)
    (isBallPair_columnEnd hrev t hij) (isBallPair_columnEnd hrev t hij.symm)
    (grownBody_inter_edgeColumn (fun D => hK.reverse_mem) hF hFK hCK)
    (disjoint_columnEnd_reverse hrev t hij) (fun z hz => .inr (.inl hz))
    (fun z hz => .inr (.inr hz)) ?_
  rintro S hS hsub ⟨x, hxS, hx⟩ ⟨x', hxS', hx'⟩
  obtain ⟨q, ⟨u, v, -, hC, hu, -⟩, rfl⟩ := hx
  obtain ⟨q', ⟨u', v', -, hC', hu', -⟩, rfl⟩ := hx'
  have h := edgesConnect_of_isConnected hF hFK hS hsub hxS hxS' (a := u) (a' := u')
    (by linarith) (by linarith)
  have e : g.endPair (q.1, u, u) = g.endPair (t, i, i) := congrArg g.tail hC
  have e' : g.endPair (q'.1, u', u') = g.endPair (t, j, j) := congrArg g.tail hC'
  rw [e, e'] at h
  exact hcon h

/-- A plate and then a column keep a union of balls. -/
theorem isBallUnion_grownBody_face (hM : TopManifold.IsClosedManifold 3 g.space)
    (hrev : g.HasNoReversedEdge) {K : Set g.EndPair} (hK : GrownEdges g K)
    {F : Finset (Fin n × Fin 4)} (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    (hS : IsBallUnion (grownBody g K F)) (f : Fin n × Fin 4) {i j k : Fin 4} (hi : i ≠ f.2)
    (hj : j ≠ f.2) (hk : k ≠ f.2) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : g.endPair (f.1, i, j) ∈ K) (h2 : g.endPair (f.1, j, k) ∈ K)
    (h3 : g.endPair (f.1, i, k) ∉ K) :
    IsBallUnion (grownBody g (addEdge g K (g.endPair (f.1, i, k))) (F ∪ {f, g.partner f})) := by
  classical
  set C := g.endPair (f.1, i, k) with hCdef
  have hf : f ∉ F := fun hm => h3 (hFK f hm i k hi hk hik)
  have h1' : g.endPair (f.1, j, i) ∈ K := hK.reverse_mem h1
  have h2' : g.endPair (f.1, k, j) ∈ K := hK.reverse_mem h2
  have h3' : g.endPair (f.1, k, i) ∉ K := fun hm => h3 (hK.reverse_mem hm)
  have hne : ∀ {D}, D ∈ K → D ≠ C := fun hD e => h3 (e ▸ hD)
  rw [grownBody_addEdge, grownBody_insert_faces]
  obtain ⟨T, hP, hT⟩ := exists_isBallPair_facePlate (g := g) f
  -- the plate
  have hplate : IsBallUnion (grownBody g K F ∪ facePlate g f) := by
    refine hS.union_disc hM hP (isBallPair_plateChain f hi hj hk hij hjk hik) ?_ ?_
    · ext z
      rw [facePlate_eq, mem_inter_iff, mem_plateImage_iff, mem_plateImage_iff]
      constructor
      · rintro ⟨hz, b, y, hy, rfl⟩
        refine ⟨b, y, ⟨hy, ?_⟩, rfl⟩
        rcases (plateSide_mem_grownBody_iff hy hF hf).1 hz with ⟨c, hc, hc'⟩ |
          ⟨u, v, hu, hv, huv, hm, hs⟩
        · have hcases : ∀ a i j k c : Fin 4, i ≠ a → j ≠ a → k ≠ a → i ≠ j → j ≠ k → i ≠ k →
              c ≠ a → c = i ∨ c = j ∨ c = k := by decide
          rcases hcases _ i j k c hi hj hk hij hjk hik hc with rfl | rfl | rfl
          exacts [.inl hc', .inr (.inl hc'), .inr (.inr (.inl hc'))]
        · rcases triangle_side_cases _ i j k u v hij hjk hik hi.symm hj.symm hk.symm hu hv huv
            with ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr (.inr (.inr (.inl hs)))
          · exact .inr (.inr (.inr (.inl (by linarith))))
          · exact .inr (.inr (.inr (.inr hs)))
          · exact .inr (.inr (.inr (.inr (by linarith))))
          · exact absurd hm h3
          · exact absurd hm h3'
      · rintro ⟨b, y, ⟨hy, h⟩, rfl⟩
        refine ⟨(plateSide_mem_grownBody_iff hy hF hf).2 ?_, b, y, hy, rfl⟩
        rcases h with h | h | h | h | h
        exacts [.inl ⟨i, hi, h⟩, .inl ⟨j, hj, h⟩, .inl ⟨k, hk, h⟩,
          .inr ⟨i, j, hi, hj, hij, h1, h⟩, .inr ⟨j, k, hj, hk, hjk, h2, h⟩]
    · intro z hz
      obtain ⟨b, y, ⟨hy, h⟩, rfl⟩ := mem_plateImage_iff.1 hz
      refine hT (mem_plateImage_iff.2 ⟨b, y, ⟨hy, ?_⟩, rfl⟩)
      have htot := add_four_eq_one y hi.symm hj.symm hk.symm hij hik hjk
      rcases h with h | h | h | h | h
      exacts [.inl ⟨i, h⟩, .inl ⟨j, h⟩, .inl ⟨k, h⟩, .inr ⟨k, f.2, hk, by linarith⟩,
        .inr ⟨i, f.2, hi, by linarith⟩]
  -- the column
  obtain ⟨R, hR⟩ := exists_isBallPair_endsUnion hrev f hi hj hk hij hjk hik
    ⟨hne h1, hne h1'⟩ ⟨hne h2, hne h2'⟩
  refine hplate.union_disc hM (isBallPair_edgeColumn hrev f.1 hik) hR ?_ ?_
  · rw [union_inter_distrib_right,
      grownBody_inter_edgeColumn (fun D => hK.reverse_mem) hF hFK h3,
      show facePlate g f ∩ edgeColumn g C = plateImage g f
        {y ∈ plateHalf f.2 | (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) k = 15 / 16} from ?_]
    · ext z
      simp only [mem_union, ← hCdef]
      tauto
    ext z
    rw [facePlate_eq, mem_inter_iff, mem_plateImage_iff, mem_plateImage_iff]
    constructor
    · rintro ⟨⟨b, y, hy, rfl⟩, hz⟩
      obtain ⟨u, v, hu, hv, huv, hm, hs⟩ := (plateSide_mem_edgeColumn_iff hy).1 hz
      refine ⟨b, y, ⟨hy, ?_⟩, rfl⟩
      rcases triangle_side_cases _ i j k u v hij hjk hik hi.symm hj.symm hk.symm hu hv huv
          with ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [absurd hm (hne h1), absurd hm (hne h1'), absurd hm (hne h2), absurd hm (hne h2'),
        hs, by linarith]
    · rintro ⟨b, y, ⟨hy, hs⟩, rfl⟩
      exact ⟨⟨b, y, hy, rfl⟩,
        (plateSide_mem_edgeColumn_iff hy).2 ⟨i, k, hi, hk, hik, rfl, hs⟩⟩
  · rintro z (hz | hz | hz)
    · exact .inr (.inl hz)
    · obtain ⟨b, y, ⟨hy, hs⟩, rfl⟩ := mem_plateImage_iff.1 hz
      refine .inl ?_
      cases b
      · exact ⟨_, ⟨i, k, hik, hs⟩, rfl⟩
      · refine ⟨_, ⟨g.vertexMap f i, g.vertexMap f k, (g.vertexMap f).injective.ne hik, ?_⟩, rfl⟩
        rw [relabelPoint_vertexMap_apply, relabelPoint_vertexMap_apply]
        exact hs
    · exact .inr (.inr hz)

/-- **The body of a growth is a union of balls, and the growth keeps count.** -/
theorem exists_isBallUnion_grownBody (hM : TopManifold.IsClosedManifold 3 g.space)
    {K : Set g.EndPair} (h : GrownEdges g K) :
    ∃ F : Finset (Fin n × Fin 4), (∀ f ∈ F, g.partner f ∈ F) ∧
      (∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K) ∧
      IsBallUnion (grownBody g K F) ∧
      K.ncard + 2 * vertexClassCount g K = F.card + 2 * Nat.card g.Vertices := by
  classical
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  induction h with
  | empty => exact ⟨∅, by simp, by simp, isBallUnion_grownBody_empty hM,
      by simp [vertexClassCount_empty]⟩
  | @tree K t i j hK hij hcon ih =>
    obtain ⟨F, hF, hFK, hS, hcount⟩ := ih
    refine ⟨F, hF, fun f hf a b ha hb hab => mem_addEdge.2 (.inr (.inr (hFK f hf a b ha hb hab))),
      isBallUnion_grownBody_tree hM hrev hK hF hFK hS t hij hcon, ?_⟩
    have hCK : g.endPair (t, i, j) ∉ K := fun hm => hcon (.rel _ _ ⟨_, hm, rfl, rfl⟩)
    have hclass := vertexClassCount_addEdge (C := g.endPair (t, i, j)) (K := K) hcon
    rw [addEdge, Set.ncard_insert_of_notMem (by
        rintro (e | hm)
        · exact hrev t i j hij e
        · exact hCK hm) (Set.toFinite _),
      Set.ncard_insert_of_notMem (fun hm => hCK (by
        simpa [reverse_reverse] using hK.reverse_mem hm)) (Set.toFinite _)]
    rw [addEdge] at hclass
    omega
  | @face K t i j k hK hij hjk hik h1 h2 h3 ih =>
    obtain ⟨F, hF, hFK, hS, hcount⟩ := ih
    obtain ⟨a, hai, haj, hak⟩ := exists_opposite_corner i j k
    have hf : (t, a) ∉ F := fun hm => h3 (hFK _ hm i k hai.symm hak.symm hik)
    have hf' : g.partner (t, a) ∉ F := fun hm => hf (g.partner_partner (t, a) ▸ hF _ hm)
    refine ⟨F ∪ {(t, a), g.partner (t, a)}, fun f hm => ?_, fun f hm b c hb hc hbc => ?_,
      isBallUnion_grownBody_face hM hrev hK hF hFK hS (t, a) hai.symm
        haj.symm hak.symm hij hjk hik h1 h2 h3, ?_⟩
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with hm | rfl | rfl
      · exact .inl (hF f hm)
      · exact .inr (.inr rfl)
      · exact .inr (.inl (g.partner_partner _))
    · have key : ∀ b c, b ≠ a → c ≠ a → b ≠ c →
          g.endPair (t, b, c) ∈ addEdge g K (g.endPair (t, i, k)) := fun b c hb hc hbc => by
        refine mem_addEdge.2 ?_
        rcases triangle_side_cases a i j k b c hij hjk hik hai haj hak hb hc hbc with ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inr (.inr h1), .inr (.inr (hK.reverse_mem h1)), .inr (.inr h2),
          .inr (.inr (hK.reverse_mem h2)), .inl rfl, .inr (.inl rfl)]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | rfl | rfl
      · exact mem_addEdge.2 (.inr (.inr (hFK f hm b c hb hc hbc)))
      · exact key b c hb hc hbc
      · obtain ⟨b, rfl⟩ := (g.vertexMap (t, a)).surjective b
        obtain ⟨c, rfl⟩ := (g.vertexMap (t, a)).surjective c
        rw [← g.vertexMap_self (t, a), (g.vertexMap (t, a)).injective.ne_iff] at hb hc
        rw [g.endPair_map hb.symm hc.symm]
        exact key b c hb hc fun e => hbc (congrArg _ e)
    · have hclass := vertexClassCount_addEdge_of_connect (C := g.endPair (t, i, k)) (K := K)
        (.trans _ (g.endPair (t, j, j)) _ (.rel _ _ ⟨_, h1, rfl, rfl⟩) (.rel _ _ ⟨_, h2, rfl, rfl⟩))
      rw [addEdge, Set.ncard_insert_of_notMem (by
          rintro (e | hm)
          · exact hrev t i k hik e
          · exact h3 hm) (Set.toFinite _),
        Set.ncard_insert_of_notMem (fun hm => h3 (by
          simpa [reverse_reverse] using hK.reverse_mem hm)) (Set.toFinite _),
        Finset.card_union_of_disjoint (by simp [hf, hf']),
        Finset.card_pair (g.partner_ne (t, a)).symm]
      rw [addEdge] at hclass
      omega

end NormalSurfaces
