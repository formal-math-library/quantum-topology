/-
The cells about a kept face are connected.
-/
import Canon.Lemmas.Manifold3.Pattern.KeptCells

/-!
# The link of a kept face

The neighbours of a parent face that miss a vertex of it lie behind one edge there each, where the
new faces that touch the face form an arc.  A parent corner between two neighbours at the vertex is
one of the child or is cut once between two opposite faces of a square; one that leaves the vertex
gives a corner from the neighbour left to a new face on the edge, or between the new faces of two
edges.  So the cells about a kept face are connected as those about its parent are.

## Main results

* `Manifold3.Pattern.Skeleton.exists_first_edge`: the edge towards a vertex.
* `Manifold3.Pattern.CutRegion.kept_link_of_parent`: the cells about a kept face are connected.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]

namespace Skeleton

variable (σ : Skeleton G D V)

/-- Two vertices are joined off a third. -/
def JoinedOff (x y z : V) : Prop :=
  ∃ P : σ.T.Walk y z, x ∉ P.support

variable {σ}

theorem JoinedOff.symm {x y z : V} (h : σ.JoinedOff x y z) : σ.JoinedOff x z y := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.reverse, by simpa using hP⟩

theorem JoinedOff.trans {x y z w : V} (h : σ.JoinedOff x y z) (h' : σ.JoinedOff x z w) :
    σ.JoinedOff x y w := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P.append Q, fun hx => ((SimpleGraph.Walk.mem_support_append_iff _ _).1 hx).elim hP hQ⟩

/-- Two neighbours joined off their common neighbour are equal. -/
theorem JoinedOff.eq_of_adj {x y y' : V} (h : σ.JoinedOff x y y') (hy : σ.T.Adj x y)
    (hy' : σ.T.Adj x y') : y = y' := by
  classical
  obtain ⟨P, hP⟩ := h
  have hx : x ∉ P.toPath.1.support := fun hx => hP (P.support_toPath_subset_support hx)
  have h₂ : (SimpleGraph.Walk.cons hy' .nil).IsPath := by simp [hy'.ne]
  have e := (σ.isTree.existsUnique_path x y').unique
    (show (SimpleGraph.Walk.cons hy P.toPath.1).IsPath from P.toPath.2.cons hx) h₂
  have hl := congrArg SimpleGraph.Walk.length e
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  exact SimpleGraph.Walk.eq_of_length_eq_zero (Nat.add_right_cancel hl)

variable (σ)

/-- The vertices of a face are joined off a vertex that it misses. -/
theorem joinedOff_of_notMem {u : F} {x z z' : V} (hx : u ∉ σ.S x) (hz : u ∈ σ.S z)
    (hz' : u ∈ σ.S z') : σ.JoinedOff x z z' := by
  obtain ⟨P, -, hP⟩ := σ.exists_path_mem hz hz'
  exact ⟨P, fun h => hx (hP x h)⟩

/-- The first edge towards another vertex, through all faces at both. -/
theorem exists_first_edge {x z : V} (hne : x ≠ z) :
    ∃ y, σ.T.Adj x y ∧ σ.JoinedOff x y z ∧ ∀ w, w ∈ σ.S x → w ∈ σ.S z → w ∈ σ.S y := by
  obtain ⟨P, hP, huniq⟩ := σ.isTree.existsUnique_path x z
  cases P with
  | nil => exact absurd rfl hne
  | cons h Q =>
    refine ⟨_, h, ⟨Q, (SimpleGraph.Walk.cons_isPath_iff h Q).1 hP |>.2⟩, fun w hw hw' => ?_⟩
    obtain ⟨R, hR, hRw⟩ := σ.exists_path_mem hw hw'
    obtain rfl := huniq R hR
    exact hRw _ (by simp)

end Skeleton

namespace CutRegion

variable [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- Where the label changes between two faces there is a new face on each side touching both. -/
theorem exists_new_of_change {k k' : σ.Kept} {i : S.region.Pos} {y : V} (hv : k.1.1 = k'.1.1)
    (hi : S.IsChange k.1.2 k'.1.2 i)
    (hP : S.plane (S.region.bd i) = (k.1.1, y) ∨ S.plane (S.region.bd i) = (y, k.1.1)) :
    ∃ n : S.New, S.newEdge n = (k.1.1, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inr n) := by
  obtain ⟨s, hs⟩ : ∃ s, sideEdge (S.plane (S.region.bd i)) s = (k.1.1, y) := by
    rcases hP with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, by rw [sideEdge_true, e]; rfl⟩
  have hn : S.newEdge ((.inr (S.changeFace i), s) : S.New) = (k.1.1, y) := by
    show sideEdge (S.region.faceLevel S.plane (S.changeFace i)) s = _
    rwa [S.faceLevel_changeFace]
  have hkx : k.1.1 = (S.newEdge ((.inr (S.changeFace i), s) : S.New)).1 := by rw [hn]
  obtain ⟨h₁, h₂⟩ := S.touchAt_changeFace i
  refine ⟨_, hn, ?_⟩
  rcases hi with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at h₁ <;> rw [e₂] at h₂
  · exact ⟨S.newFaces.childAdj_inl_inr.2 ⟨hkx, _, rfl, h₁⟩,
      S.newFaces.childAdj_inl_inr.2 ⟨hv.symm.trans hkx, _, rfl, h₂⟩⟩
  · exact ⟨S.newFaces.childAdj_inl_inr.2 ⟨hkx, _, rfl, h₂⟩,
      S.newFaces.childAdj_inl_inr.2 ⟨hv.symm.trans hkx, _, rfl, h₁⟩⟩

/-- Adjacent faces along an edge of the tree follow each other on its surface. -/
theorem exists_change_of_adj {u v : F} {x y : V} (h : D.Adj u v) (hxy : σ.T.Adj x y)
    (hux : u ∈ σ.S x) (huy : u ∈ σ.S y) (hvx : v ∈ σ.S x) (hvy : v ∈ σ.S y) :
    ∃ i, S.IsChange u v i ∧
      (S.plane (S.region.bd i) = (x, y) ∨ S.plane (S.region.bd i) = (y, x)) := by
  obtain ⟨a, ha, hPa⟩ := S.exists_label hxy hux huy
  obtain ⟨b, hb, hPb⟩ := S.exists_label hxy hvx hvy
  have e : S.plane (S.region.bd a) = S.plane (S.region.bd b) := by
    rcases hPa with h₁ | h₁ <;> rcases hPb with h₂ | h₂
    · exact h₁.trans h₂.symm
    · exact absurd (by rw [h₁, h₂]; rfl) (S.plane_ne_swap (S.region.bd a) (S.region.bd b))
    · exact absurd (by rw [h₁, h₂]; rfl) (S.plane_ne_swap (S.region.bd a) (S.region.bd b))
    · exact h₁.trans h₂.symm
  obtain ⟨i, hi, hi'⟩ := S.exists_change a b u v ha hb h e
  exact ⟨i, hi', hi.symm ▸ hPa⟩

/-- The new faces of one edge that touch a kept face follow each other. -/
theorem reflTransGen_corner_touch {k : σ.Kept} {y : V} {n n' : S.New}
    (hn : S.newEdge n = (k.1.1, y)) (hkn : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hn' : S.newEdge n' = (k.1.1, y)) (hkn' : S.newFaces.childAdj.Adj (.inl k) (.inr n')) :
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) (.inr n) (.inr n') := by
  let s := {a : σ.Kept ⊕ S.New | ∃ m, a = Sum.inr m ∧ S.newFaces.edge m = (k.1.1, y) ∧
    S.newFaces.childAdj.Adj (.inl k) (.inr m)}
  refine Relation.ReflTransGen.lift (fun a : s => a.1) ?_ ⟨.inr n, n, rfl, hn, hkn⟩
    ⟨.inr n', n', rfl, hn', hkn'⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).1
      (S.connected_touch k k.1.1 y _ _))
  intro a c hac
  obtain ⟨m, hma, -, hm⟩ := a.2
  obtain ⟨m', hmc, -, hm'⟩ := c.2
  exact ⟨show S.newFaces.childAdj.Adj (.inl k) a.1 from hma ▸ hm,
    show S.newFaces.childAdj.Adj (.inl k) c.1 from hmc ▸ hm', .inl hac⟩

/-- A child neighbour of a kept face that stands for a neighbour of its parent: the neighbour
where it is at the vertex, else a new face on the edge towards it. -/
def StandsFor (k : σ.Kept) (v : F) (a : σ.Kept ⊕ S.New) : Prop :=
  S.newFaces.childAdj.Adj (.inl k) a ∧
    ((∃ j : σ.Kept, a = .inl j ∧ j.1.2 = v) ∨
      v ∉ σ.S k.1.1 ∧ ∃ (n : S.New) (y : V), a = .inr n ∧ S.newEdge n = (k.1.1, y) ∧
        ∀ z, v ∈ σ.S z → σ.JoinedOff k.1.1 y z)

variable {S}

/-- All that stands for one neighbour is connected about the face. -/
theorem StandsFor.reflTransGen {k : σ.Kept} {v : F} {a a' : σ.Kept ⊕ S.New}
    (h : S.StandsFor k v a) (h' : S.StandsFor k v a') :
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a a' := by
  obtain ⟨ha, ⟨j, rfl, rfl⟩ | ⟨hv, n, y, rfl, hn, hy⟩⟩ := h <;>
    obtain ⟨ha', ⟨j', rfl, hj'⟩ | ⟨hv', n', y', rfl, hn', hy'⟩⟩ := h'
  · have e₁ := (S.newFaces.childAdj_inl_inl.1 ha).1
    have e₂ := (S.newFaces.childAdj_inl_inl.1 ha').1
    rw [show j' = j from Subtype.ext (Prod.ext (e₂.symm.trans e₁) hj')]
  · exact absurd ((S.newFaces.childAdj_inl_inl.1 ha).1 ▸ j.2) hv'
  · exact absurd (hj' ▸ (S.newFaces.childAdj_inl_inl.1 ha').1 ▸ j'.2) hv
  · obtain ⟨z, hz⟩ := σ.exists_mem v
    obtain rfl : y = y' := ((hy z hz).trans (hy' z hz).symm).eq_of_adj
      (by have := S.adj_newEdge n; rwa [hn] at this)
      (by have := S.adj_newEdge n'; rwa [hn'] at this)
    exact S.reflTransGen_corner_touch hn ha hn' ha'

variable
  (hcases : ∀ {a b c d}, IsSquare D a b c d →
    (∀ z, (a ∈ σ.S z ↔ b ∈ σ.S z) ∧ (a ∈ σ.S z → c ∈ σ.S z ∧ d ∈ σ.S z)) ∨
    (∀ {z z'}, b ∈ σ.S z → b ∈ σ.S z' → z = z') ∧ (∀ {z z'}, d ∈ σ.S z → d ∈ σ.S z' → z = z') ∧
        (∀ {x y}, σ.T.Adj x y → a ∈ σ.S x → c ∈ σ.S x → a ∈ σ.S y → c ∈ σ.S y → ∃ i,
          S.IsChange a c i ∧
            (S.plane (S.region.bd i) = (x, y) ∨ S.plane (S.region.bd i) = (y, x))) ∨
    (∀ {z z'}, a ∈ σ.S z → a ∈ σ.S z' → z = z') ∧ (∀ {z z'}, c ∈ σ.S z → c ∈ σ.S z' → z = z') ∧
        ∀ {x y}, σ.T.Adj x y → b ∈ σ.S x → d ∈ σ.S x → b ∈ σ.S y → d ∈ σ.S y → ∃ i,
          S.IsChange b d i ∧
            (S.plane (S.region.bd i) = (x, y) ∨ S.plane (S.region.bd i) = (y, x)))
  (hlink : ∀ u a b, D.Adj u a → D.Adj u b → Relation.ReflTransGen (IsCorner D u) a b)
  (hnbr : ∀ {u x y}, σ.T.Adj x y → u ∈ σ.S x → u ∈ σ.S y → ∃ v, D.Adj u v ∧ v ∈ σ.S x ∧ v ∈ σ.S y)

/-- Every parent neighbour is stood for. -/
theorem exists_standsFor {k : σ.Kept} {v : F} (h : D.Adj k.1.2 v) :
    ∃ a, S.StandsFor k v a := by
  by_cases hv : v ∈ σ.S k.1.1
  · exact ⟨.inl ⟨(k.1.1, v), hv⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, h⟩, .inl ⟨_, rfl, rfl⟩⟩
  obtain ⟨z, huz, hvz⟩ := σ.exists_mem_of_adj h
  obtain ⟨y, hxy, hyz, hy⟩ := σ.exists_first_edge fun e : k.1.1 = z => hv (e ▸ hvz)
  obtain ⟨n, hn, ht⟩ := S.newFaces.exists_touch hxy k.2 (hy _ k.2 huz)
  exact ⟨.inr n, S.newFaces.childAdj_inl_inr.2 ⟨by rw [hn], ht⟩,
    .inr ⟨hv, n, y, rfl, hn, fun z' hz' => hyz.trans (σ.joinedOff_of_notMem hv hvz hz')⟩⟩

include hcases in
/-- **A corner of the parent joins what stands for its two ends.** -/
theorem StandsFor.reflTransGen_of_corner {k : σ.Kept} {v w : F} {a b : σ.Kept ⊕ S.New}
    (hc : IsCorner D k.1.2 v w) (ha : S.StandsFor k v a) (hb : S.StandsFor k w b) :
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a b := by
  classical
  have : Std.Symm (IsCorner S.newFaces.childAdj (.inl k)) := ⟨fun _ _ h => h.symm⟩
  obtain ⟨⟨x, u⟩, hux⟩ := k
  simp only at hc ha hb ⊢
  set k : σ.Kept := ⟨(x, u), hux⟩
  -- it is enough to join some faces that stand for them
  suffices key : ∀ {v w}, IsCorner D u v w → (v ∈ σ.S x ∨ w ∉ σ.S x) →
      ∃ a b, S.StandsFor k v a ∧ S.StandsFor k w b ∧
        Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a b by
    by_cases hv : v ∈ σ.S x ∨ w ∉ σ.S x
    · obtain ⟨a', b', ha', hb', h⟩ := key hc hv
      exact ((ha.reflTransGen ha').trans h).trans (hb'.reflTransGen hb)
    · obtain ⟨b', a', hb', ha', h⟩ := key hc.symm (.inl (not_not.1 (not_or.1 hv).2))
      exact ((ha.reflTransGen ha').trans (Relation.ReflTransGen.stdSymm.symm _ _ h)).trans
        (hb'.reflTransGen hb)
  clear hc ha hb a b v w
  intro v w hc hvw
  have hkept : ∀ {v}, D.Adj u v → ∀ h : v ∈ σ.S x, S.StandsFor k v (.inl ⟨(x, v), h⟩) :=
    fun h hv => ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, h⟩, .inl ⟨_, rfl, rfl⟩⟩
  -- a neighbour out of the vertex and the edge towards it
  have branch : ∀ {v z}, D.Adj u v → v ∉ σ.S x → v ∈ σ.S z → ∃ y, σ.T.Adj x y ∧ u ∈ σ.S y ∧
      (∀ j, j ∈ σ.S x → j ∈ σ.S z → j ∈ σ.S y) ∧ ∀ z', v ∈ σ.S z' → σ.JoinedOff x y z' := by
    intro v z huv hv hvz
    obtain ⟨z₀, huz, hvz₀⟩ := σ.exists_mem_of_adj huv
    obtain ⟨y, hxy, hyz, hy⟩ := σ.exists_first_edge fun e : x = z₀ => hv (e ▸ hvz₀)
    obtain ⟨y', hxy', hyz', hy'⟩ := σ.exists_first_edge fun e : x = z => hv (e ▸ hvz)
    obtain rfl : y' = y :=
      ((hyz'.trans (σ.joinedOff_of_notMem hv hvz hvz₀)).trans hyz.symm).eq_of_adj hxy' hxy
    exact ⟨y', hxy, hy _ hux huz, hy', fun z' hz' =>
      hyz.trans (σ.joinedOff_of_notMem hv hvz₀ hz')⟩
  obtain ⟨huv, huw, htri | ⟨c, hsq⟩⟩ := hc
  · by_cases hv : v ∈ σ.S x <;> by_cases hw : w ∈ σ.S x
    · exact ⟨_, _, hkept huv hv, hkept huw hw, .single ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨rfl, huw⟩,
        .inl (S.newFaces.childAdj_inl_inl.2 ⟨rfl, htri⟩)⟩⟩
    · obtain ⟨z, hvz, hwz⟩ := σ.exists_mem_of_adj htri
      obtain ⟨y, hxy, huy, hy, hbr⟩ := branch huw hw hwz
      obtain ⟨i, hi, hP⟩ := S.exists_change_of_adj huv hxy hux huy hv (hy v hv hvz)
      obtain ⟨n, hn, hkn, hvn⟩ :=
        S.exists_new_of_change (k := k) (k' := ⟨(x, v), hv⟩) rfl hi hP
      exact ⟨_, .inr n, hkept huv hv, ⟨hkn, .inr ⟨hw, n, y, rfl, hn, hbr⟩⟩,
        .single ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩, hkn, .inl hvn⟩⟩
    · exact absurd hw (hvw.resolve_left hv)
    · obtain ⟨z, hvz, hwz⟩ := σ.exists_mem_of_adj htri
      obtain ⟨b, hb⟩ := exists_standsFor (S := S) (k := k) huw
      obtain ⟨hkb, ⟨j, rfl, hj⟩ | ⟨-, n, y, rfl, hn, hbr⟩⟩ := hb
      · have hjx : j.1.1 = x := (S.newFaces.childAdj_inl_inl.1 hkb).1.symm
        exact absurd (hjx ▸ hj ▸ j.2) hw
      refine ⟨.inr n, .inr n, ⟨hkb, .inr ⟨hv, n, y, rfl, hn, fun z' hz' => ?_⟩⟩,
        ⟨hkb, .inr ⟨hw, n, y, rfl, hn, hbr⟩⟩, .refl⟩
      exact (hbr z hwz).trans (σ.joinedOff_of_notMem hv hvz hz')
  · obtain ⟨s₁, s₂, s₃, s₄, hvwne, huc, hnvw, hnuc⟩ := id hsq
    rcases hcases hsq with hall | ⟨hu₁, hc₁, hch⟩ | ⟨hv₁, hw₁, hch⟩
    · obtain ⟨hwx, hcx⟩ := (hall x).2 ((hall x).1.2 hux)
      have hv := (hall x).1.2 hux
      refine ⟨_, _, hkept huv hv, hkept huw hwx, .single ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨rfl, huw⟩, .inr ⟨.inl ⟨(x, c), hcx⟩, ?_⟩⟩⟩
      exact ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₁⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₂⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₃⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₄⟩,
        fun e => hvwne (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
        fun e => huc (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
        fun e => hnvw (S.newFaces.childAdj_inl_inl.1 e).2,
        fun e => hnuc (S.newFaces.childAdj_inl_inl.1 e).2⟩
    · -- the face and the one opposite it cross nothing
      have hat : ∀ {j}, D.Adj u j → j ∈ σ.S x := fun h => by
        obtain ⟨z, huz, hz⟩ := σ.exists_mem_of_adj h
        obtain rfl : x = z := hu₁ hux huz
        exact hz
      have hv := hat huv
      have hw := hat huw
      refine ⟨_, _, hkept huv hv, hkept huw hw, ?_⟩
      by_cases hcx : c ∈ σ.S x
      · refine .single ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩,
          S.newFaces.childAdj_inl_inl.2 ⟨rfl, huw⟩, .inr ⟨.inl ⟨(x, c), hcx⟩, ?_⟩⟩
        exact ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₁⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₂⟩,
          S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₃⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₄⟩,
          fun e => hvwne (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
          fun e => huc (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
          fun e => hnvw (S.newFaces.childAdj_inl_inl.1 e).2,
          fun e => hnuc (S.newFaces.childAdj_inl_inl.1 e).2⟩
      · obtain ⟨z, hcz, hwz⟩ := σ.exists_mem_of_adj s₃.symm
        obtain ⟨z', hcz', hvz⟩ := σ.exists_mem_of_adj s₄
        obtain rfl := hc₁ hcz hcz'
        obtain ⟨y, hxy, -, hy⟩ := σ.exists_first_edge fun e : x = z => hcx (e ▸ hcz)
        obtain ⟨i, hi, hP⟩ := hch hxy hv hw (hy v hv hvz) (hy w hw hwz)
        obtain ⟨n, hn, hvn, hwn⟩ :=
          S.exists_new_of_change (k := ⟨(x, v), hv⟩) (k' := ⟨(x, w), hw⟩) rfl hi hP
        refine .single ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩,
          S.newFaces.childAdj_inl_inl.2 ⟨rfl, huw⟩, .inr ⟨.inr n, ?_⟩⟩
        refine ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₁⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₂⟩,
          hwn, hvn.symm, fun e => hvwne (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
          Sum.inl_ne_inr, fun e => hnvw (S.newFaces.childAdj_inl_inl.1 e).2, fun e => ?_⟩
        have hkn := (S.mem_of_touch (S.newFaces.childAdj_inl_inr.1 e).2).2
        rw [show S.newEdge n = (x, y) from hn] at hkn
        exact hxy.ne (hu₁ hux hkn)
    · -- the two neighbours cross nothing
      by_cases hv : v ∈ σ.S x
      · obtain ⟨z, hcz, hvz⟩ := σ.exists_mem_of_adj s₄
        have hcx : c ∈ σ.S x := hv₁ hvz hv ▸ hcz
        by_cases hw : w ∈ σ.S x
        · refine ⟨_, _, hkept huv hv, hkept huw hw, .single
            ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩,
              S.newFaces.childAdj_inl_inl.2 ⟨rfl, huw⟩, .inr ⟨.inl ⟨(x, c), hcx⟩, ?_⟩⟩⟩
          exact ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₁⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₂⟩,
            S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₃⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₄⟩,
            fun e => hvwne (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
            fun e => huc (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)),
            fun e => hnvw (S.newFaces.childAdj_inl_inl.1 e).2,
            fun e => hnuc (S.newFaces.childAdj_inl_inl.1 e).2⟩
        obtain ⟨z', hwz, hcz'⟩ := σ.exists_mem_of_adj s₃
        obtain ⟨y, hxy, huy, hy, hbr⟩ := branch huw hw hwz
        obtain ⟨i, hi, hP⟩ := hch hxy hux hcx huy (hy c hcx hcz')
        obtain ⟨n, hn, hkn, hcn⟩ :=
          S.exists_new_of_change (k := k) (k' := ⟨(x, c), hcx⟩) rfl hi hP
        refine ⟨_, .inr n, hkept huv hv, ⟨hkn, .inr ⟨hw, n, y, rfl, hn, hbr⟩⟩, .single
          ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, huv⟩, hkn, .inr ⟨.inl ⟨(x, c), hcx⟩, ?_⟩⟩⟩
        refine ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₁⟩, hkn, hcn.symm,
          S.newFaces.childAdj_inl_inl.2 ⟨rfl, s₄⟩, Sum.inl_ne_inr,
          fun e => huc (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)), fun e => ?_,
          fun e => hnuc (S.newFaces.childAdj_inl_inl.1 e).2⟩
        have hvn := (S.mem_of_touch (S.newFaces.childAdj_inl_inr.1 e).2).2
        rw [show S.newEdge n = (x, y) from hn] at hvn
        exact hxy.ne (hv₁ hv hvn)
      · have hw : w ∉ σ.S x := hvw.resolve_left hv
        obtain ⟨z, hcz, hvz⟩ := σ.exists_mem_of_adj s₄
        obtain ⟨z', hwz, hcz'⟩ := σ.exists_mem_of_adj s₃
        obtain ⟨y, hxy, huy, hy, hbr⟩ := branch huv hv hvz
        obtain ⟨y', hxy', huy', hy', hbr'⟩ := branch huw hw hwz
        by_cases hyy : y = y'
        · obtain ⟨n, hn, ht⟩ := S.newFaces.exists_touch hxy hux huy
          have hkn := S.newFaces.childAdj_inl_inr.2 ⟨(by rw [hn] : k.1.1 = _), ht⟩
          exact ⟨.inr n, .inr n, ⟨hkn, .inr ⟨hv, n, y, rfl, hn, hbr⟩⟩,
            ⟨hkn, .inr ⟨hw, n, y, rfl, hn, hyy ▸ hbr'⟩⟩, .refl⟩
        have hcx : c ∈ σ.S x := by_contra fun hc => hyy
          (((hbr z hvz).trans (σ.joinedOff_of_notMem hc hcz hcz')).trans
            (hbr' z' hwz).symm |>.eq_of_adj hxy hxy')
        obtain ⟨i, hi, hP⟩ := hch hxy hux hcx huy (hy c hcx hcz)
        obtain ⟨j, hj, hQ⟩ := hch hxy' hux hcx huy' (hy' c hcx hcz')
        obtain ⟨n, hn, hkn, hcn⟩ :=
          S.exists_new_of_change (k := k) (k' := ⟨(x, c), hcx⟩) rfl hi hP
        obtain ⟨n', hn', hkn', hcn'⟩ :=
          S.exists_new_of_change (k := k) (k' := ⟨(x, c), hcx⟩) rfl hj hQ
        refine ⟨.inr n, .inr n', ⟨hkn, .inr ⟨hv, n, y, rfl, hn, hbr⟩⟩,
          ⟨hkn', .inr ⟨hw, n', y', rfl, hn', hbr'⟩⟩, .single ⟨hkn, hkn', .inr
            ⟨.inl ⟨(x, c), hcx⟩, hkn.symm, hkn', hcn'.symm, hcn, fun e => ?_,
              fun e => huc (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e)), fun e => ?_,
              fun e => hnuc (S.newFaces.childAdj_inl_inl.1 e).2⟩⟩⟩
        · rw [Sum.inr_injective e, hn'] at hn
          exact hyy (congrArg Prod.snd hn).symm
        · have e' := S.newFaces.edge_eq_of_adj (S.newFaces.childAdj_inr_inr.1 e)
          rw [show S.newFaces.edge n = (x, y) from hn, show S.newFaces.edge n' = (x, y') from hn']
            at e'
          exact hyy (congrArg Prod.snd e')

include hcases hlink hnbr in
/-- **The cells about a kept face are connected**, as those about its parent are, when an edge of
the tree between two opposite faces of a parent square is a change of label there and a face
crossing a surface has a neighbour crossing it. -/
theorem kept_link_of_parent (k : σ.Kept) (a b : σ.Kept ⊕ S.New)
    (ha : S.newFaces.childAdj.Adj (.inl k) a) (hb : S.newFaces.childAdj.Adj (.inl k) b) :
    Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a b := by
  have : Std.Symm (IsCorner S.newFaces.childAdj (.inl k)) := ⟨fun _ _ h => h.symm⟩
  -- a child neighbour is joined to what stands for a parent neighbour
  have down : ∀ {a}, S.newFaces.childAdj.Adj (.inl k) a → ∃ v a', D.Adj k.1.2 v ∧
      S.StandsFor k v a' ∧ Relation.ReflTransGen (IsCorner S.newFaces.childAdj (.inl k)) a a' := by
    intro a ha
    rcases a with j | n
    · exact ⟨j.1.2, _, (S.newFaces.childAdj_inl_inl.1 ha).2, ⟨ha, .inl ⟨j, rfl, rfl⟩⟩, .refl⟩
    obtain ⟨hx, ht⟩ := S.newFaces.childAdj_inl_inr.1 ha
    have hn : S.newEdge n = (k.1.1, (S.newEdge n).2) := Prod.ext hx.symm rfl
    have hxy := S.adj_newEdge n
    rw [hn] at hxy
    obtain ⟨v, hv, hvx, hvy⟩ := hnbr hxy k.2 (S.mem_of_touch ht).2
    obtain ⟨i, hi, hP⟩ := S.exists_change_of_adj hv hxy k.2 (S.mem_of_touch ht).2 hvx hvy
    obtain ⟨n', hn', hkn', hvn⟩ :=
      S.exists_new_of_change (k := k) (k' := ⟨(k.1.1, v), hvx⟩) rfl hi hP
    have hkv : S.newFaces.childAdj.Adj (.inl k) (.inl ⟨(k.1.1, v), hvx⟩) :=
      S.newFaces.childAdj_inl_inl.2 ⟨rfl, hv⟩
    exact ⟨v, _, hv, ⟨hkv, .inl ⟨_, rfl, rfl⟩⟩,
      (S.reflTransGen_corner_touch hn ha hn' hkn').tail ⟨hkn', hkv, .inl hvn.symm⟩⟩
  obtain ⟨v, a', hv, ha', haa⟩ := down ha
  obtain ⟨w, b', hw, hb', hbb⟩ := down hb
  refine haa.trans (Relation.ReflTransGen.trans ?_ (Relation.ReflTransGen.stdSymm.symm _ _ hbb))
  clear haa hbb
  induction hlink _ v w hv hw generalizing b' with
  | refl => exact ha'.reflTransGen hb'
  | @tail c d _ hcd ih =>
    obtain ⟨e, he⟩ := exists_standsFor (S := S) (k := k) hcd.1
    exact (ih e hcd.1 he).trans (he.reflTransGen_of_corner hcases hcd hb')

end CutRegion

end Manifold3.Pattern

end
