/-
The tree of pieces of a skeleton with a cut region.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionFaces

/-!
# The tree of pieces of a cut region

The fine pattern of a cut region makes a skeleton a tree of pieces.  The parent faces along one
surface cut it in arcs, the two sides of an edge are mirror images, and the orientation of the
region orients the new triangles, on the second side the other way.  The one thing left to supply
is a second common neighbour for two touched faces that are not adjacent, where the rim crosses a
cusp.

## Main definitions and results

* `Manifold3.Pattern.NewFaces.IsCrossed`, `Manifold3.Pattern.NewFaces.square_mate_of_isCrossed`.
* `Manifold3.Pattern.CutRegion.childSign`.
* `Manifold3.Pattern.CutRegion.treeOfPieces`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {G F V L N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] [MulAction G N] {σ : Skeleton G D V}

namespace NewFaces

variable (𝒩 : NewFaces σ N)

/-- Two kept faces that touch one new face and are not adjacent have another common neighbour:
the rim crosses a cusp between them, and beside it they are joined once more. -/
def IsCrossed : Prop :=
  ∀ (n : N) (k k' : σ.Kept), k ≠ k' → k.1.1 = (𝒩.edge n).1 → k'.1.1 = (𝒩.edge n).1 →
    𝒩.Touch k.1.2 n → 𝒩.Touch k'.1.2 n → ¬ D.Adj k.1.2 k'.1.2 →
    ∃ c, c ≠ .inr n ∧ 𝒩.childAdj.Adj (.inl k) c ∧ 𝒩.childAdj.Adj (.inl k') c

/-- Squares at a new face have squares opposite them. -/
theorem square_mate_of_isCrossed (hcross : 𝒩.IsCrossed) {n : N} {a b a' b' c : σ.Kept ⊕ N}
    (hna : 𝒩.childAdj.Adj (.inr n) a) (hnb : 𝒩.childAdj.Adj (.inr n) b) (hab : a ≠ b)
    (nab : ¬ 𝒩.childAdj.Adj a b) (hac : 𝒩.childAdj.Adj a c) (hbc : 𝒩.childAdj.Adj b c)
    (hc : c ≠ .inr n)
    (ha : Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) a a')
    (hb : Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) b b') :
    ∃ c', c' ≠ .inr (𝒩.mate n) ∧ 𝒩.childAdj.Adj a' c' ∧ 𝒩.childAdj.Adj b' c' := by
  have hmate : ∀ {r}, r ≠ n → (Sum.inr (𝒩.mate r) : σ.Kept ⊕ N) ≠ .inr (𝒩.mate n) :=
    fun hr e => hr (by simpa [𝒩.mate_mate] using congrArg 𝒩.mate (Sum.inr_injective e))
  have mixed : ∀ {k k' : σ.Kept} {r : N}, 𝒩.childAdj.Adj (.inl k) (.inr r) →
      𝒩.edge r = 𝒩.edge n → k'.1.1 = (𝒩.edge n).2 → k'.1.2 = k.1.2 →
      𝒩.childAdj.Adj (.inl k') (.inr (𝒩.mate r)) := by
    intro k k' r h hr h₁ h₂
    refine 𝒩.childAdj_inl_inr.2 ⟨by rw [h₁, 𝒩.edge_mate, hr]; rfl, ?_⟩
    rw [h₂]
    exact 𝒩.touch_mate (𝒩.childAdj_inl_inr.1 h).2
  have sym : ∀ {m r : N}, 𝒩.edge m = 𝒩.edge n → 𝒩.childAdj.Adj (.inr m) (.inr r) →
      𝒩.edge r = 𝒩.edge n ∧ 𝒩.childAdj.Adj (.inr (𝒩.mate m)) (.inr (𝒩.mate r)) := fun hm h =>
    ⟨(𝒩.edge_eq_of_adj (𝒩.childAdj_inr_inr.1 h)).symm.trans hm,
      𝒩.childAdj_inr_inr.2 (𝒩.adj_mate (𝒩.childAdj_inr_inr.1 h))⟩
  rcases a with k | m <;> rcases a' with k₁ | m₁ <;> simp only [Opposite] at ha <;>
    rcases b with l | r <;> rcases b' with l₁ | r₁ <;> simp only [Opposite] at hb
  · -- two kept faces
    obtain ⟨hk, hk₁, ho⟩ := ha
    obtain ⟨hl, hl₁, ho'⟩ := hb
    have hkl : k.1.2 ≠ l.1.2 := fun e =>
      hab (congrArg Sum.inl (Subtype.ext (Prod.ext (hk.trans hl.symm) e)))
    have nD : ¬ D.Adj k.1.2 l.1.2 := fun h =>
      nab (𝒩.childAdj_inl_inl.2 ⟨hk.trans hl.symm, h⟩)
    refine hcross (𝒩.mate n) k₁ l₁ (fun e => hkl ?_) (by rw [hk₁, 𝒩.edge_mate]; rfl)
      (by rw [hl₁, 𝒩.edge_mate]; rfl) ?_ ?_ (by rwa [ho, ho'])
    · rw [← ho, ← ho', e]
    · exact ho ▸ 𝒩.touch_mate (𝒩.childAdj_inl_inr.1 hna.symm).2
    · exact ho' ▸ 𝒩.touch_mate (𝒩.childAdj_inl_inr.1 hnb.symm).2
  · -- a kept face and a new one
    obtain ⟨hk, hk₁, ho⟩ := ha
    obtain ⟨hr, rfl⟩ := hb
    rcases c with l | q
    · obtain ⟨hkl, hD⟩ := 𝒩.childAdj_inl_inl.1 hac
      have hl := (𝒩.mem_of_touch (𝒩.childAdj_inl_inr.1 hbc.symm).2).2
      rw [hr] at hl
      refine ⟨.inl ⟨((𝒩.edge n).2, l.1.2), hl⟩, Sum.inl_ne_inr, ?_, ?_⟩
      · exact 𝒩.childAdj_inl_inl.2 ⟨hk₁, ho.symm ▸ hD⟩
      · exact (mixed (k' := ⟨((𝒩.edge n).2, l.1.2), hl⟩) hbc.symm hr rfl rfl).symm
    · obtain ⟨hq, hrq⟩ := sym hr hbc
      exact ⟨.inr (𝒩.mate q), hmate (fun e => hc (congrArg Sum.inr e)), mixed hac hq hk₁ ho, hrq⟩
  · -- a new face and a kept one
    obtain ⟨hm, rfl⟩ := ha
    obtain ⟨hl, hl₁, ho⟩ := hb
    rcases c with k | q
    · obtain ⟨hlk, hD⟩ := 𝒩.childAdj_inl_inl.1 hbc
      have hk := (𝒩.mem_of_touch (𝒩.childAdj_inl_inr.1 hac.symm).2).2
      rw [hm] at hk
      refine ⟨.inl ⟨((𝒩.edge n).2, k.1.2), hk⟩, Sum.inl_ne_inr, ?_, ?_⟩
      · exact (mixed (k' := ⟨((𝒩.edge n).2, k.1.2), hk⟩) hac.symm hm rfl rfl).symm
      · exact 𝒩.childAdj_inl_inl.2 ⟨hl₁, ho.symm ▸ hD⟩
    · obtain ⟨hq, hmq⟩ := sym hm hac
      exact ⟨.inr (𝒩.mate q), hmate (fun e => hc (congrArg Sum.inr e)), hmq, mixed hbc hq hl₁ ho⟩
  · -- two new faces
    obtain ⟨hm, rfl⟩ := ha
    obtain ⟨hr, rfl⟩ := hb
    rcases c with k | q
    · have hk := (𝒩.mem_of_touch (𝒩.childAdj_inl_inr.1 hac.symm).2).2
      rw [hm] at hk
      exact ⟨.inl ⟨((𝒩.edge n).2, k.1.2), hk⟩, Sum.inl_ne_inr,
        (mixed (k' := ⟨((𝒩.edge n).2, k.1.2), hk⟩) hac.symm hm rfl rfl).symm,
        (mixed (k' := ⟨((𝒩.edge n).2, k.1.2), hk⟩) hbc.symm hr rfl rfl).symm⟩
    · exact ⟨.inr (𝒩.mate q), hmate (fun e => hc (congrArg Sum.inr e)), (sym hm hac).2,
        (sym hr hbc).2⟩

end NewFaces

namespace CutRegion

variable (S : CutRegion σ L)

/-- The orientation of the triangles of new faces. -/
def facePositive : S.region.Face → S.region.Face → S.region.Face → Prop :=
  finePositive (finePositive (finePositive S.positive))

/-- The positive triangles with a face of the region first, from the side of the piece where the
surface is positive: small triangles, two consecutive faces with the label between them, and a
face with the two labels at a change. -/
def PositiveAt :
    (F ⊕ L) ⊕ S.region.Face → (F ⊕ L) ⊕ S.region.Face → (F ⊕ L) ⊕ S.region.Face → Prop
  | .inr p, .inr q, .inr r => S.facePositive p q r
  | .inr p, .inr q, .inl t => ∃ x,
      S.region.faceBoundary (doublePerm S.region.fineRegion.next x) = p ∧
        S.region.faceBoundary x = q ∧ S.region.faceLabel S.label x = t
  | .inr p, .inl t, .inl t' => ∃ x,
      S.region.faceBoundary (doublePerm S.region.fineRegion.next x) = p ∧
        S.region.faceLabel S.label x = t ∧
        S.region.faceLabel S.label (doublePerm S.region.fineRegion.next x) = t'
  | _, _, _ => False

open scoped Classical in
/-- The sign of a triangle with a new face, from the side where the surface is positive. -/
def surfaceSign (a b c : (F ⊕ L) ⊕ S.region.Face) : SignType :=
  if S.PositiveAt a b c ∨ S.PositiveAt b c a ∨ S.PositiveAt c a b then 1 else -1

/-- The sign of a side. -/
def sideSign (n : S.New) : SignType := if n.2 then -1 else 1

/-- A face of a child as it is seen on the surface: a label or a face of the region. -/
def base : σ.Kept ⊕ S.New → (F ⊕ L) ⊕ S.region.Face :=
  Sum.elim (fun k => .inl (.inl k.1.2)) fun n => Sum.map Sum.inr id n.1

/-- The sign of the triangles of the children: that of the parent on kept faces, that of the
surface with a new face, reversed on the second side. -/
def childSign (s : F → F → F → SignType) :
    σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → SignType
  | .inl k, .inl k', .inl k'' => s k.1.2 k'.1.2 k''.1.2
  | .inr n, b, c => S.sideSign n * S.surfaceSign (S.base (.inr n)) (S.base b) (S.base c)
  | .inl k, .inr n, c => S.sideSign n * S.surfaceSign (S.base (.inl k)) (S.base (.inr n)) (S.base c)
  | .inl k, .inl k', .inr n =>
    S.sideSign n * S.surfaceSign (S.base (.inl k)) (S.base (.inl k')) (S.base (.inr n))

/-- The other side has the opposite sign. -/
theorem childSign_mate (s : F → F → F → SignType) {n : S.New} {a b a' b' : σ.Kept ⊕ S.New}
    (ha : Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) S.newEdge S.mate (S.newEdge n) a a')
    (hb : Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) S.newEdge S.mate (S.newEdge n) b b') :
    S.childSign s (.inr (S.mate n)) a' b' = - S.childSign s (.inr n) a b := by
  have hbase : ∀ {c c' : σ.Kept ⊕ S.New}, Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2)
      S.newEdge S.mate (S.newEdge n) c c' → S.base c' = S.base c := by
    rintro (k | m) (k' | m') h <;> simp only [Opposite] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) h.2.2
    · obtain ⟨-, rfl⟩ := h
      rfl
  simp only [childSign, hbase ha, hbase hb]
  rw [show S.base (.inr (S.mate n)) = S.base (.inr n) from rfl]
  obtain ⟨p, s'⟩ := n
  cases s' <;> simp [sideSign, mate]

/-- The new faces of an edge that touch one kept face form one arc. -/
theorem connected_touch (k : σ.Kept) (x y : V) : (S.newFaces.childAdj.induce
    {a | ∃ n, a = .inr n ∧ S.newFaces.edge n = (x, y) ∧
      S.newFaces.childAdj.Adj (.inl k) (.inr n)}).Preconnected := by
  rintro ⟨_, ⟨a, s⟩, rfl, hn, hkn⟩ ⟨_, ⟨c, t⟩, rfl, hm, hkm⟩
  obtain ⟨hst, hlev⟩ := S.eq_of_newEdge_eq
    (show S.newEdge (a, s) = S.newEdge (c, t) from hn.trans hm.symm)
  simp only at hst hlev
  subst hst
  obtain ⟨hkx, p, ha, hp⟩ := S.newFaces.childAdj_inl_inr.1 hkn
  obtain ⟨-, q, hc, hq⟩ := S.newFaces.childAdj_inl_inr.1 hkm
  simp only at ha hc
  subst ha hc
  have main : ∀ {r}, Relation.ReflTransGen (S.TouchStep (.inl k.1.2)) p r →
      ∃ hr : (∃ n, (Sum.inr (.inr r, s) : σ.Kept ⊕ S.New) = .inr n ∧
        S.newFaces.edge n = (x, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n)),
        (S.newFaces.childAdj.induce {a : σ.Kept ⊕ S.New | ∃ n, a = Sum.inr n ∧
          S.newFaces.edge n = (x, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n)}).Reachable
          ⟨(.inr (.inr p, s) : σ.Kept ⊕ S.New), _, rfl, hn, hkn⟩
          ⟨(.inr (.inr r, s) : σ.Kept ⊕ S.New), hr⟩ := by
    intro r h
    induction h with
    | refl => exact ⟨⟨_, rfl, hn, hkn⟩, .refl _⟩
    | @tail a c _ h' ih =>
      obtain ⟨⟨n, e, he, hkn'⟩, hr⟩ := ih
      obtain rfl := Sum.inr_injective e
      have hadj : S.newGraph.Adj ((.inr a, s) : S.New) ((.inr c, s) : S.New) := ⟨rfl, h'.1⟩
      have he' : S.newFaces.edge ((.inr c, s) : S.New) = (x, y) :=
        (S.newEdge_eq_of_adj hadj).symm.trans he
      refine ⟨⟨_, rfl, he', S.newFaces.childAdj_inl_inr.2 ⟨?_, c, rfl, h'.2.2⟩⟩,
        SimpleGraph.Reachable.trans hr (SimpleGraph.Adj.reachable ?_)⟩
      · exact hkx.trans (congrArg Prod.fst (hn.trans he'.symm))
      · exact S.newFaces.childAdj_inr_inr.2 hadj
  exact (main (S.reflTransGen_touch hp hq hlev)).2

/-- Adjacent kept faces along one edge touch one new face of it. -/
theorem exists_common_touch {k k' : σ.Kept} {n m : S.New}
    (hkk : S.newFaces.childAdj.Adj (.inl k) (.inl k'))
    (hkn : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hkm : S.newFaces.childAdj.Adj (.inl k') (.inr m))
    (he : S.newFaces.edge n = S.newFaces.edge m) :
    ∃ r, S.newFaces.edge r = S.newFaces.edge n ∧ S.newFaces.childAdj.Adj (.inl k) (.inr r) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inr r) := by
  obtain ⟨hk, p, hn, htn⟩ := S.newFaces.childAdj_inl_inr.1 hkn
  obtain ⟨-, q, hm, htm⟩ := S.newFaces.childAdj_inl_inr.1 hkm
  obtain ⟨hk12, hD⟩ := S.newFaces.childAdj_inl_inl.1 hkk
  obtain ⟨-, hlev⟩ := S.eq_of_newEdge_eq (show S.newEdge n = S.newEdge m from he)
  rw [hn, hm] at hlev
  obtain ⟨y, hy, hly⟩ := S.exists_position_of_touch htn
  obtain ⟨z, hz, hlz⟩ := S.exists_position_of_touch htm
  obtain ⟨w, hw, hlab⟩ := S.exists_change y z _ _ hy hz hD
    (hly.symm.trans (Eq.trans hlev hlz))
  let x₀ : S.region.fineRegion.Pos × Bool := (((w, false), true), true)
  let r : S.New :=
    (.inr (S.region.faceBoundary (doublePerm S.region.fineRegion.next x₀)), n.2)
  have hr : S.newFaces.edge r = S.newFaces.edge n := by
    show sideEdge (S.surfaceLevel r.1) n.2 = sideEdge (S.surfaceLevel n.1) n.2
    rw [hn]
    simp only [r, surfaceLevel, Sum.elim_inr]
    rw [S.region.faceLevel_faceBoundary S.isLevel, hly, ← hw]
    rfl
  refine ⟨r, hr, S.newFaces.childAdj_inl_inr.2 ⟨hr ▸ hk, _, rfl, x₀, rfl, ?_⟩,
    S.newFaces.childAdj_inl_inr.2 ⟨by rw [hr, ← hk12]; exact hk, _, rfl, x₀, rfl, ?_⟩⟩
  · exact hlab.imp (fun h => h.1.symm) fun h => h.2.symm
  · exact (hlab.symm.imp (fun h => h.1.symm) fun h => h.2.symm)

/-- Every edge has a triangle of new faces. -/
theorem exists_triangle (x y : V) (h : σ.T.Adj x y) : ∃ (n : S.New) (a b : σ.Kept ⊕ S.New),
    S.newFaces.edge n = (x, y) ∧ S.newFaces.childAdj.Adj (.inr n) a ∧ S.newFaces.childAdj.Adj a b ∧
      S.newFaces.childAdj.Adj b (.inr n) := by
  obtain ⟨t, ht, ht3, a, ha, hpl⟩ := S.exists_simplex x y h
  obtain ⟨e₁, he₁, -, -, h₁⟩ := exists_corner_triangle S.closed ⟨ht, ht3⟩ ha
  have c₁ : ({oldVertex a, ⟨.mid e₁, he₁⟩, innerVertex t ⟨ht, ht3⟩ a ha} :
      Finset (FineVertex S.region.faces)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, fun h => by simpa [oldVertex] using congrArg Subtype.val h,
      fun h => by simpa [oldVertex, innerVertex] using congrArg Subtype.val h,
      fun h => by simpa [innerVertex] using congrArg Subtype.val h, rfl⟩
  obtain ⟨e₂, he₂, -, -, h₂⟩ := exists_corner_triangle (isClosedComplex_cliques _) ⟨h₁, c₁⟩
    (a := oldVertex a) (Finset.mem_insert_self _ _)
  have c₂ : ({oldVertex (oldVertex a), ⟨.mid e₂, he₂⟩,
      innerVertex _ ⟨h₁, c₁⟩ (oldVertex a) (Finset.mem_insert_self _ _)} : Finset (FineVertex _)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, fun h => by simpa [oldVertex] using congrArg Subtype.val h,
      fun h => by simpa [oldVertex, innerVertex] using congrArg Subtype.val h,
      fun h => by simpa [innerVertex] using congrArg Subtype.val h, rfl⟩
  obtain ⟨e₃, he₃, ha₃, he₃t, -⟩ := exists_corner_triangle (isClosedComplex_cliques _) ⟨h₂, c₂⟩
    (a := oldVertex (oldVertex a)) (Finset.mem_insert_self _ _)
  set p : S.region.Face := oldVertex (oldVertex (oldVertex a)) with hp
  set q : S.region.Face := ⟨.mid e₃, he₃⟩ with hq
  set r : S.region.Face := innerVertex _ ⟨h₂, c₂⟩ (oldVertex (oldVertex a))
    (Finset.mem_insert_self _ _) with hr
  have good : ∀ {u v : S.region.Face}, S.region.fineRegion.graph.Adj u v →
      ((∀ t' a', u.1 ≠ .inner t' a') ∨ ∀ t' a', v.1 ≠ .inner t' a') →
      (S.region.fineRegion.graph.deleteEdges S.ideal).Adj u v := by
    intro u v huv hne
    refine SimpleGraph.deleteEdges_adj.2 ⟨huv, fun h => ?_⟩
    obtain ⟨u', v', t', a', c', e, hu, hv, -⟩ := S.sparse.1 _ h
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hne with hne | hne
    exacts [hne _ _ hu, hne _ _ hv, hne _ _ hv, hne _ _ hu]
  have hpq := good (u := p) (v := q) (by exact ha₃) (.inl fun _ _ => by simp [hp, oldVertex])
  have hqr := good (u := q) (v := r) (by exact ⟨he₃t, ha₃⟩)
    (.inl fun _ _ => by simp [hq])
  have hrp := good (u := r) (v := p) (by exact rfl)
    (.inr fun _ _ => by simp [hp, oldVertex])
  obtain ⟨s, hs⟩ : ∃ s, sideEdge (S.plane a) s = (x, y) := by
    rcases hpl with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, by rw [e]; rfl⟩
  exact ⟨(.inr p, s), .inr (.inr q, s), .inr (.inr r, s), hs, S.newFaces.childAdj_inr_inr.2 ⟨rfl, hpq⟩,
    S.newFaces.childAdj_inr_inr.2 ⟨rfl, hqr⟩, S.newFaces.childAdj_inr_inr.2 ⟨rfl, hrp⟩⟩

/-- Nothing but `1` fixes a face of the fine pattern. -/
theorem eq_one_of_faceHom_eq {g : G} {p : S.region.Face} (h : S.region.faceHom g p = p) :
    g = 1 :=
  fineHom_free S.region.fineRegion.act S.region.fineRegion.act_mem S.region.eq_one_of_sq
    S.region.fineRegion.free g p h

/-- Nothing but `1` fixes a new face and a neighbour: only a line can be fixed, and lines meet
faces of the fine pattern alone. -/
theorem eq_one_of_childAdj (n : S.New) (a : σ.Kept ⊕ S.New) (g : G)
    (h : S.newFaces.childAdj.Adj (.inr n) a) (hn : g • n = n)
    (ha : Sum.map (g • ·) (g • ·) a = a) : g = 1 := by
  obtain ⟨l | p, s⟩ := n
  · rcases a with k | ⟨l' | q, t⟩
    · obtain ⟨-, p, hp, -⟩ := S.newFaces.childAdj_inl_inr.1 h.symm
      exact absurd hp Sum.inl_ne_inr
    · exact absurd (S.newFaces.childAdj_inr_inr.1 h).2 S.surfaceGraph_inl_inl
    · exact S.eq_one_of_faceHom_eq
        (Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective ha)))
  · exact S.eq_one_of_faceHom_eq (Sum.inr_injective (congrArg Prod.fst hn))

/-- **The tree of pieces of a cut region.** -/
def treeOfPieces (s : F → F → F → SignType)
    (hstab : ∀ n : S.New, ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)
    (hlink : ∀ (n : S.New) a b, S.newFaces.childAdj.Adj (.inr n) a → S.newFaces.childAdj.Adj (.inr n) b → Relation.ReflTransGen
      (fun c d => S.newFaces.childAdj.Adj (.inr n) c ∧ S.newFaces.childAdj.Adj (.inr n) d ∧
        (S.newFaces.childAdj.Adj c d ∨ ∃ e, e ≠ .inr n ∧ S.newFaces.childAdj.Adj c e ∧ S.newFaces.childAdj.Adj d e)) a b)
    (hfree : ∀ (n : S.New) a (g : G), S.newFaces.childAdj.Adj (.inr n) a → g • n = n →
      Sum.map (g • ·) (g • ·) a = a → g = 1)
    (hpair : ∀ (n m : S.New) (g : G), S.newFaces.edge n = S.newFaces.edge m → n ≠ m → g • n = n →
      g • m = m → g = 1)
    (hsmul : ∀ (g : G) {a b c}, S.newFaces.childAdj.Adj a b → S.newFaces.childAdj.Adj b c →
      S.newFaces.childAdj.Adj c a →
      S.childSign s (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b)
        (Sum.map (g • ·) (g • ·) c) = S.childSign s a b c)
    (hcross : S.newFaces.IsCrossed) :
    TreeOfPieces G D s V σ.Kept S.New :=
  S.newFaces.treeOfPieces (S.childSign s) hstab hlink hfree hpair S.connected_touch S.exists_common_touch
    (S.newFaces.square_mate_of_isCrossed hcross) (fun _ _ _ => rfl) hsmul
    (fun _ _ _ ha hb => S.childSign_mate s ha hb) S.exists_triangle

end CutRegion

end Manifold3.Pattern

end
