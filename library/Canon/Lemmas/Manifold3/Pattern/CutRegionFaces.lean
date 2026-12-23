/-
The new faces of a cut region.
-/
import Canon.Lemmas.Manifold3.Pattern.FineTree

/-!
# New faces of a cut region

The new faces on each side of the lifted surface are the faces of the fine pattern and one special
face for each line of the rim inside the cusps, adjacent to the faces along it.  They are a pattern
of new faces on the edges of the skeleton.

## Main definitions

* `Manifold3.Pattern.CutRegion.New`, `Manifold3.Pattern.CutRegion.newFaces`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The new faces: on both sides, the lines and the faces of the fine pattern. -/
def New : Type := (L ⊕ S.region.Face) × Bool

instance : MulAction G S.New where
  smul g n := (Sum.map (g • ·) (S.region.faceHom g) n.1, n.2)
  one_smul n := by
    show (Sum.map ((1 : G) • ·) (S.region.faceHom 1) n.1, n.2) = n
    obtain ⟨l | p, s⟩ := n <;> simp [map_one]
  mul_smul g h n := by
    show (Sum.map ((g * h) • ·) (S.region.faceHom (g * h)) n.1, n.2) =
      (Sum.map (g • ·) (S.region.faceHom g) (Sum.map (h • ·) (S.region.faceHom h) n.1), n.2)
    obtain ⟨l | p, s⟩ := n <;> simp [map_mul, mul_smul]

/-- One side: the fine pattern without the chosen ideal edges, and each line joined to the faces
that touch it. -/
def surfaceGraph : SimpleGraph (L ⊕ S.region.Face) :=
  (attach (⊥ : SimpleGraph (F ⊕ L)) S.faceGraph S.region.faceBoundary
    (doublePerm S.region.fineRegion.next) (S.region.faceLabel S.label)).comap (Sum.map Sum.inr id)

@[simp] theorem surfaceGraph_inr_inr {p q : S.region.Face} :
    S.surfaceGraph.Adj (.inr p) (.inr q) ↔ S.faceGraph.Adj p q := Iff.rfl

@[simp] theorem surfaceGraph_inl_inr {l : L} {p : S.region.Face} :
    S.surfaceGraph.Adj (.inl l) (.inr p) ↔ S.TouchAt (.inr l) p := Iff.rfl

@[simp] theorem surfaceGraph_inr_inl {l : L} {p : S.region.Face} :
    S.surfaceGraph.Adj (.inr p) (.inl l) ↔ S.TouchAt (.inr l) p := Iff.rfl

@[simp] theorem surfaceGraph_inl_inl {l l' : L} :
    ¬ S.surfaceGraph.Adj (.inl l) (.inl l') := fun h => h

/-- The pattern on the two sides. -/
def newGraph : SimpleGraph S.New := bothSides S.surfaceGraph

/-- A parent face touches a new face, as it does on the boundary of the region. -/
def Touch (u : F) (n : S.New) : Prop := ∃ p, n.1 = .inr p ∧ S.TouchAt (.inl u) p

/-- The edge of a line, from its first side. -/
def linePlane (l : L) : V × V := S.plane (S.region.bd (S.exists_line l).choose)

/-- The positions on a line are on its edge. -/
theorem plane_eq_linePlane {y : S.region.Pos} {l : L} (h : S.label y = .inr l) :
    S.plane (S.region.bd y) = S.linePlane l :=
  S.plane_eq_of_line h (S.exists_line l).choose_spec

/-- The edge of a face of one side, from the first side. -/
def surfaceLevel : L ⊕ S.region.Face → V × V :=
  Sum.elim S.linePlane (S.region.faceLevel S.plane)

/-- The edge of a new face, leaving its vertex. -/
def newEdge (n : S.New) : V × V := sideEdge (S.surfaceLevel n.1) n.2

/-- The same face on the other side. -/
def mate (n : S.New) : S.New := (n.1, !n.2)

/-- A face of one side is on the surface of some vertex. -/
theorem exists_surfaceLevel_eq (a : L ⊕ S.region.Face) :
    ∃ v, S.surfaceLevel a = S.plane v := by
  rcases a with l | p
  · exact ⟨_, rfl⟩
  · exact S.exists_plane_eq p

/-- A new face lies on an edge. -/
theorem adj_newEdge (n : S.New) : σ.T.Adj (S.newEdge n).1 (S.newEdge n).2 := by
  obtain ⟨v, hv⟩ := S.exists_surfaceLevel_eq n.1
  obtain ⟨a, _ | _⟩ := n <;> simp only [newEdge, sideEdge_false, sideEdge_true] <;> rw [hv]
  · exact S.adj_plane v
  · exact (S.adj_plane v).symm

/-- The edge moves with the face. -/
theorem newEdge_smul (g : G) (n : S.New) : S.newEdge (g • n) = g • S.newEdge n := by
  obtain ⟨a, s⟩ := n
  have h : S.surfaceLevel (Sum.map (g • ·) (S.region.faceHom g) a) = g • S.surfaceLevel a := by
    rcases a with l | p
    · have hy := (S.exists_line l).choose_spec
      show S.linePlane (g • l) = g • S.linePlane l
      rw [linePlane.eq_def S l, ← S.plane_act, ← S.region.bd_actPos]
      exact (S.plane_eq_linePlane (by rw [S.label_act, hy]; rfl)).symm
    · exact S.region.faceLevel_map S.isLevel S.plane_act g p
  show sideEdge (S.surfaceLevel (Sum.map (g • ·) (S.region.faceHom g) a)) s =
    g • sideEdge (S.surfaceLevel a) s
  rw [h]
  cases s <;> rfl

/-- Two new faces on one oriented edge are on one side and one surface. -/
theorem eq_of_newEdge_eq {n m : S.New} (h : S.newEdge n = S.newEdge m) :
    n.2 = m.2 ∧ S.surfaceLevel n.1 = S.surfaceLevel m.1 := by
  obtain ⟨v, hv⟩ := S.exists_surfaceLevel_eq n.1
  obtain ⟨w, hw⟩ := S.exists_surfaceLevel_eq m.1
  obtain ⟨p, s⟩ := n
  obtain ⟨q, t⟩ := m
  cases s <;> cases t <;> simp only [newEdge, sideEdge_false, sideEdge_true] at h hv hw
  · exact ⟨rfl, h⟩
  · exact absurd (hv ▸ hw ▸ h) (S.plane_ne_swap v w)
  · exact absurd (hv ▸ hw ▸ h).symm (S.plane_ne_swap w v)
  · exact ⟨rfl, Prod.swap_injective h⟩

/-- Adjacent faces of one side are on one surface. -/
theorem surfaceLevel_eq_of_adj {a c : L ⊕ S.region.Face} (h : S.surfaceGraph.Adj a c) :
    S.surfaceLevel a = S.surfaceLevel c := by
  have mixed : ∀ {l p}, S.TouchAt (.inr l) p →
      S.linePlane l = S.region.faceLevel S.plane p := fun h => by
    obtain ⟨y, hy, hl⟩ := S.exists_position_of_touch h
    rw [hl, S.plane_eq_linePlane hy]
  rcases a with l | p <;> rcases c with l' | q
  · exact absurd h S.surfaceGraph_inl_inl
  · exact mixed h
  · exact (mixed h).symm
  · exact S.region.faceLevel_eq_of_adj S.isLevel (SimpleGraph.deleteEdges_le _ h)

/-- Adjacent new faces lie on one oriented edge. -/
theorem newEdge_eq_of_adj {n m : S.New} (h : S.newGraph.Adj n m) :
    S.newEdge n = S.newEdge m := by
  rw [newEdge, newEdge, h.1, S.surfaceLevel_eq_of_adj h.2]

/-- A parent face that touches a new face is at both ends of its edge. -/
theorem mem_of_touch {u : F} {n : S.New} (h : S.Touch u n) :
    u ∈ σ.S (S.newEdge n).1 ∧ u ∈ σ.S (S.newEdge n).2 := by
  obtain ⟨p, hn, h⟩ := h
  obtain ⟨y, hy, hl⟩ := S.exists_position_of_touch h
  obtain ⟨a, s⟩ := n
  simp only at hn
  subst hn
  cases s <;> simp only [newEdge, surfaceLevel, Sum.elim_inr, sideEdge_false, sideEdge_true, hl]
  · exact S.mem_label y u hy
  · exact (S.mem_label y u hy).symm

/-- Touching is invariant. -/
theorem touch_smul (g : G) {u : F} {n : S.New} (h : S.Touch u n) : S.Touch (g • u) (g • n) := by
  obtain ⟨p, hn, h⟩ := h
  refine ⟨S.region.faceHom g p, ?_, S.touchAt_smul g h⟩
  show Sum.map _ _ n.1 = _
  rw [hn]
  rfl

/-- The pattern is invariant. -/
theorem newGraph_smul (g : G) {n m : S.New} (h : S.newGraph.Adj n m) :
    S.newGraph.Adj (g • n) (g • m) := by
  refine ⟨h.1, ?_⟩
  show S.surfaceGraph.Adj (Sum.map _ _ n.1) (Sum.map _ _ m.1)
  obtain ⟨⟨l | p, s⟩, ⟨l' | q, t⟩⟩ := n, m
  · exact absurd h.2 S.surfaceGraph_inl_inl
  · exact S.touchAt_smul g h.2
  · exact S.touchAt_smul g h.2
  · obtain ⟨h₁, h₂⟩ := SimpleGraph.deleteEdges_adj.1 h.2
    refine SimpleGraph.deleteEdges_adj.2 ⟨(S.region.faceHom g).map_rel_iff.2 h₁, fun hE => h₂ ?_⟩
    have h' := S.ideal_act g⁻¹ _ hE
    simpa [map_inv, RelIso.inv_apply_self] using h'

/-- Every oriented edge has a new face. -/
theorem exists_newEdge {x y : V} (h : σ.T.Adj x y) : ∃ n : S.New, S.newEdge n = (x, y) := by
  obtain ⟨-, -, -, a, -, ha | ha⟩ := S.exists_simplex x y h
  · exact ⟨(.inr (oldVertex (oldVertex (oldVertex a))), false), ha⟩
  · exact ⟨(.inr (oldVertex (oldVertex (oldVertex a))), true), by
      show (S.plane a).swap = (x, y)
      rw [ha]; rfl⟩

/-- A parent face at both ends of an edge touches a new face on it. -/
theorem exists_touch {u : F} {x y : V} (hT : σ.T.Adj x y) (hx : u ∈ σ.S x) (hy : u ∈ σ.S y) :
    ∃ n, S.newEdge n = (x, y) ∧ S.Touch u n := by
  obtain ⟨z, hz, he⟩ := S.exists_label hT hx hy
  obtain ⟨s, hs⟩ : ∃ s, sideEdge (S.plane (S.region.bd z)) s = (x, y) := by
    rcases he with he | he
    · exact ⟨false, he⟩
    · exact ⟨true, by rw [he]; rfl⟩
  exact ⟨(.inr (S.positionFace z), s),
    (congrArg (sideEdge · s) (S.faceLevel_positionFace z)).trans hs, _, rfl,
    hz ▸ S.touchAt_positionFace z⟩

/-- The new faces of an edge form a connected pattern. -/
theorem connected_edge (x y : V) :
    (S.newGraph.induce {n | S.newEdge n = (x, y)}).Preconnected := by
  have toFace : ∀ (n : S.New) (hn : S.newEdge n = (x, y)), ∃ (p : S.region.Face)
      (hp : S.newEdge (.inr p, n.2) = (x, y)),
      (S.newGraph.induce {n | S.newEdge n = (x, y)}).Reachable ⟨n, hn⟩ ⟨(.inr p, n.2), hp⟩ := by
    rintro ⟨l | p, s⟩ hn
    · obtain ⟨z, hz⟩ := S.exists_line l
      have ht := S.touchAt_positionFace z
      rw [hz] at ht
      have hadj : S.newGraph.Adj ((.inl l, s) : S.New)
          ((.inr (S.positionFace z), s) : S.New) := ⟨rfl, ht⟩
      have hp := (S.newEdge_eq_of_adj hadj).symm.trans hn
      exact ⟨_, hp, SimpleGraph.Adj.reachable (show (S.newGraph.induce _).Adj
        ⟨_, hn⟩ ⟨_, hp⟩ from hadj)⟩
    · exact ⟨p, hn, .refl _⟩
  rintro ⟨⟨a, s⟩, hn⟩ ⟨⟨c, t⟩, hm⟩
  obtain ⟨p, hp, hr⟩ := toFace (a, s) hn
  obtain ⟨q, hq, hr'⟩ := toFace (c, t) hm
  refine hr.trans (SimpleGraph.Reachable.trans ?_ hr'.symm)
  obtain ⟨hs, hlev⟩ := S.eq_of_newEdge_eq
    (show S.newEdge (.inr p, s) = S.newEdge (.inr q, t) from hp.trans hq.symm)
  simp only at hs
  subst hs
  obtain ⟨w⟩ := S.region.face_reachable S.isLevel S.connected S.sparse hlev
  have key : ∀ p q : S.region.Face, S.faceGraph.Walk p q →
      ∀ (hp : S.newEdge (.inr p, s) = (x, y)), ∃ hq : S.newEdge (.inr q, s) = (x, y),
        (S.newGraph.induce {n | S.newEdge n = (x, y)}).Reachable ⟨(.inr p, s), hp⟩
          ⟨(.inr q, s), hq⟩ := by
    intro p q w
    induction w with
    | nil => exact fun hp => ⟨hp, SimpleGraph.Reachable.refl _⟩
    | @cons a c d hac _ ih =>
      intro hp
      have hadj : S.newGraph.Adj ((.inr a, s) : S.New) ((.inr c, s) : S.New) := ⟨rfl, hac⟩
      have hc := (S.newEdge_eq_of_adj hadj).symm.trans hp
      obtain ⟨hq, hr⟩ := ih hc
      exact ⟨hq, (SimpleGraph.Adj.reachable
        (show (S.newGraph.induce {n | S.newEdge n = (x, y)}).Adj ⟨(.inr a, s), hp⟩
          ⟨(.inr c, s), hc⟩ from hadj)).trans hr⟩
  exact (key p q w hp).2

/-- The pattern of an edge is simply connected. -/
theorem simplyConnected_edge (x y : V) (H : Type) [Group H] (ω : S.New → S.New → H)
    (h₂ : ∀ m n, S.newEdge m = (x, y) → S.newGraph.Adj m n → ω m n * ω n m = 1)
    (h₃ : ∀ m n r, S.newEdge m = (x, y) → S.newGraph.Adj m n → S.newGraph.Adj n r →
      S.newGraph.Adj r m → ω m n * ω n r * ω r m = 1)
    (h₄ : ∀ m n r t, S.newEdge m = (x, y) → m ≠ r → n ≠ t → S.newGraph.Adj m n →
      S.newGraph.Adj n r → S.newGraph.Adj r t → S.newGraph.Adj t m → ¬ S.newGraph.Adj m r →
      ¬ S.newGraph.Adj n t → ω m n * ω n r * ω r t * ω t m = 1) :
    ∃ f : S.New → H, ∀ m n, S.newEdge m = (x, y) → S.newGraph.Adj m n →
      ω m n = (f m)⁻¹ * f n := by
  classical
  let ω' : L ⊕ S.region.Face → L ⊕ S.region.Face → H := fun a c =>
    if S.newEdge (a, false) = (x, y) then ω (a, false) (c, false)
    else if S.newEdge (a, true) = (x, y) then ω (a, true) (c, true) else 1
  have lift : ∀ (s : Bool) {a c}, S.surfaceGraph.Adj a c →
      S.newGraph.Adj ((a, s) : S.New) ((c, s) : S.New) := fun s _ _ h => ⟨rfl, h⟩
  have same : ∀ (s : Bool) {a c}, S.surfaceGraph.Adj a c →
      S.newEdge (a, s) = S.newEdge (c, s) := fun s _ _ h => S.newEdge_eq_of_adj (lift s h)
  have hne : ∀ a, S.newEdge (a, false) = (x, y) → S.newEdge (a, true) ≠ (x, y) := fun a h h' =>
    Bool.false_ne_true (S.eq_of_newEdge_eq (h.trans h'.symm)).1
  have val : ∀ (s : Bool) a c, S.newEdge (a, s) = (x, y) → ω' a c = ω (a, s) (c, s) := by
    intro s a c h
    cases s
    · simp only [ω', if_pos h]
    · simp only [ω', if_neg (fun h' => hne a h' h), if_pos h]
  have out : ∀ a c, (∀ s, S.newEdge (a, s) ≠ (x, y)) → ω' a c = 1 := fun a c h => by
    simp only [ω', if_neg (h false), if_neg (h true)]
  have k₂ : ∀ a c, S.surfaceGraph.Adj a c → ω' a c * ω' c a = 1 := fun a c h => by
    by_cases hs : ∃ s, S.newEdge (a, s) = (x, y)
    · obtain ⟨s, hs⟩ := hs
      rw [val s a c hs, val s c a ((same s h).symm.trans hs)]
      exact h₂ _ _ hs (lift s h)
    · rw [not_exists] at hs
      rw [out a c hs, out c a (fun s => (same s h) ▸ hs s), one_mul]
  have k₃ : ∀ a c d, S.surfaceGraph.Adj a c → S.surfaceGraph.Adj c d → S.surfaceGraph.Adj d a →
      ω' a c * ω' c d * ω' d a = 1 := fun p q r a b c => by
    by_cases hs : ∃ s, S.newEdge (p, s) = (x, y)
    · obtain ⟨s, hs⟩ := hs
      rw [val s p q hs, val s q r ((same s a).symm.trans hs), val s r p ((same s c).trans hs)]
      exact h₃ _ _ _ hs (lift s a) (lift s b) (lift s c)
    · rw [not_exists] at hs
      rw [out p q hs, out q r (fun s => (same s a) ▸ hs s),
        out r p (fun s => (same s c).symm ▸ hs s), one_mul, one_mul]
  obtain ⟨f, hf⟩ := S.region.face_cocycle S.closed S.simplyConnected S.sparse
    (ω := fun p q => ω' (.inr p) (.inr q)) (fun p q h => k₂ (.inr p) (.inr q) h)
    (fun p q r a b c => k₃ (.inr p) (.inr q) (.inr r) a b c)
    (fun p q r t hpr hqt a b c d n₁ n₂ => by
      by_cases hs : ∃ s, S.newEdge (.inr p, s) = (x, y)
      · obtain ⟨s, hs⟩ := hs
        have hq := (same s (a := .inr p) (c := .inr q) a).symm.trans hs
        rw [val s _ _ hs, val s _ _ hq,
          val s _ _ ((same s (a := .inr q) (c := .inr r) b).symm.trans hq),
          val s _ _ ((same s (a := .inr t) (c := .inr p) d).trans hs)]
        exact h₄ _ _ _ _ hs (fun e => hpr (Sum.inr_injective (congrArg Prod.fst e)))
          (fun e => hqt (Sum.inr_injective (congrArg Prod.fst e))) (lift s a) (lift s b)
          (lift s c) (lift s d) (fun e => n₁ e.2) (fun e => n₂ e.2)
      · rw [not_exists] at hs
        have hq : ∀ s, S.newEdge (.inr q, s) ≠ (x, y) := fun s =>
          (same s (a := .inr p) (c := .inr q) a) ▸ hs s
        rw [out _ _ hs, out _ _ hq,
          out _ _ (fun s => (same s (a := .inr q) (c := .inr r) b) ▸ hq s),
          out _ _ (fun s => (same s (a := .inr t) (c := .inr p) d).symm ▸ hs s),
          one_mul, one_mul, one_mul])
  let base : L → S.region.Face := fun l => S.positionFace (S.exists_line l).choose
  let f' : L ⊕ S.region.Face → H :=
    Sum.elim (fun l => f (base l) * ω' (.inr (base l)) (.inl l)) f
  have cone : ∀ l p, S.TouchAt (.inr l) p →
      f p * ω' (.inr p) (.inl l) = f' (.inl l) := by
    intro l p hp
    have hb : S.TouchAt (.inr l) (base l) := by
      simpa only [(S.exists_line l).choose_spec] using
        S.touchAt_positionFace (S.exists_line l).choose
    have hlev : S.region.faceLevel S.plane (base l) = S.region.faceLevel S.plane p :=
      (S.surfaceLevel_eq_of_adj (a := .inl l) (c := .inr (base l)) hb).symm.trans
        (S.surfaceLevel_eq_of_adj (a := .inl l) (c := .inr p) hp)
    have hrt := S.reflTransGen_touch hb hp hlev
    clear hlev hp
    induction hrt with
    | refl => rfl
    | @tail c d _ hcd ih =>
      rw [← ih]
      obtain ⟨hadj, hc, hd⟩ := hcd
      have e₁ := k₃ (.inr c) (.inr d) (.inl l) hadj hd hc
      have e₂ := k₂ (.inr c) (.inl l) hc
      rw [show ω' (.inr c) (.inr d) = (f c)⁻¹ * f d from hf c d hadj, mul_eq_one_iff_eq_inv,
        ← eq_inv_of_mul_eq_one_left e₂, mul_assoc, inv_mul_eq_iff_eq_mul] at e₁
      exact e₁
  refine ⟨fun n => f' n.1, ?_⟩
  rintro ⟨a, s⟩ ⟨c, t⟩ hm ⟨e, hadj⟩
  simp only at e
  subst e
  rw [← val s a c hm]
  rcases a with l | p <;> rcases c with l' | q
  · exact absurd hadj S.surfaceGraph_inl_inl
  · show ω' _ _ = (f' (.inl l))⁻¹ * f q
    rw [← cone l q hadj, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact eq_inv_of_mul_eq_one_left (k₂ (.inl l) (.inr q) hadj)
  · show ω' _ _ = (f p)⁻¹ * f' (.inl l')
    rw [← cone l' p hadj, inv_mul_cancel_left]
  · exact hf p q hadj

/-- Finitely many new faces up to the group. -/
theorem finite_faces : ∃ E : Finset S.New, ∀ n, ∃ g : G, g • n ∈ E := by
  classical
  obtain ⟨E₀, hE₀⟩ := S.finite_vert
  obtain ⟨E₁, hE₁⟩ := S.finite_simplex
  obtain ⟨⟨E, hE⟩, -⟩ := S.region.exists_orbit_faces hE₀ hE₁
  obtain ⟨ET, hET⟩ := S.finite_touchAt
  refine ⟨((ET.image Prod.fst).toRight.disjSum E) ×ˢ (Finset.univ : Finset Bool), ?_⟩
  rintro ⟨l | p, s⟩
  · obtain ⟨z, hz⟩ := S.exists_line l
    obtain ⟨g, hg⟩ := hET _ _ (S.touchAt_positionFace z)
    refine ⟨g, Finset.mem_product.2 ⟨Finset.inl_mem_disjSum.2 (Finset.mem_toRight.2
      (Finset.mem_image.2 ⟨_, hg, ?_⟩)), Finset.mem_univ _⟩⟩
    rw [hz]; rfl
  · exact (hE p).imp fun g hg =>
      Finset.mem_product.2 ⟨Finset.inr_mem_disjSum.2 hg, Finset.mem_univ _⟩

/-- Finitely many adjacent pairs of new faces up to the group. -/
theorem finite_adj : ∃ E : Finset (S.New × S.New), ∀ n m, S.newGraph.Adj n m →
    ∃ g : G, (g • n, g • m) ∈ E := by
  classical
  obtain ⟨E₀, hE₀⟩ := S.finite_vert
  obtain ⟨E₁, hE₁⟩ := S.finite_simplex
  obtain ⟨-, C, hC⟩ := S.region.exists_orbit_faces hE₀ hE₁
  obtain ⟨ET, hET⟩ := S.finite_touchAt
  let pts : Finset (L ⊕ S.region.Face) :=
    (ET.image Prod.fst).toRight.disjSum ((ET.image Prod.snd) ∪ C.biUnion id)
  refine ⟨(pts ×ˢ (Finset.univ : Finset Bool)) ×ˢ (pts ×ˢ (Finset.univ : Finset Bool)), ?_⟩
  have hmix : ∀ {l p}, S.TouchAt (.inr l) p → ∃ g : G, Sum.inl (g • l) ∈ pts ∧
      Sum.inr (S.region.faceHom g p) ∈ pts := fun h => by
    obtain ⟨g, hg⟩ := hET _ _ h
    exact ⟨g, Finset.inl_mem_disjSum.2 (Finset.mem_toRight.2 (Finset.mem_image.2 ⟨_, hg, rfl⟩)),
      Finset.inr_mem_disjSum.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hg, rfl⟩))⟩
  have mem : ∀ {g : G} {a c : L ⊕ S.region.Face} {s t : Bool},
      Sum.map (g • ·) (S.region.faceHom g) a ∈ pts →
      Sum.map (g • ·) (S.region.faceHom g) c ∈ pts →
      (((Sum.map (g • ·) (S.region.faceHom g) a, s) : S.New),
          ((Sum.map (g • ·) (S.region.faceHom g) c, t) : S.New)) ∈
        (pts ×ˢ (Finset.univ : Finset Bool)) ×ˢ (pts ×ˢ (Finset.univ : Finset Bool)) :=
    fun ha hc => Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha, Finset.mem_univ _⟩,
      Finset.mem_product.2 ⟨hc, Finset.mem_univ _⟩⟩
  rintro ⟨l | p, s⟩ ⟨l' | q, t⟩ ⟨-, h⟩
  · exact absurd h S.surfaceGraph_inl_inl
  · exact (hmix h).imp fun g hg => mem (a := .inl l) (c := .inr q) hg.1 hg.2
  · exact (hmix h).imp fun g hg => mem (a := .inr p) (c := .inl l') hg.2 hg.1
  · obtain ⟨g, hg⟩ := hC _ (pair_mem_cliques (SimpleGraph.deleteEdges_le _ h))
    have hin : ∀ r ∈ ({p, q} : Finset S.region.Face),
        Sum.inr (S.region.faceHom g r) ∈ pts := fun r hr =>
      Finset.inr_mem_disjSum.2 (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, hg, Finset.mem_image_of_mem _ hr⟩))
    exact ⟨g, mem (a := .inr p) (c := .inr q) (hin p (by simp)) (hin q (by simp))⟩

/-- Finitely many touching pairs up to the group. -/
theorem finite_touch : ∃ E : Finset (F × S.New), ∀ u n, S.Touch u n →
    ∃ g : G, (g • u, g • n) ∈ E := by
  classical
  obtain ⟨ET, hET⟩ := S.finite_touchAt
  refine ⟨(ET.image Prod.fst).toLeft ×ˢ
    (((∅ : Finset L).disjSum (ET.image Prod.snd)) ×ˢ (Finset.univ : Finset Bool)), ?_⟩
  rintro u ⟨a, s⟩ ⟨p, hn, h⟩
  simp only at hn
  subst hn
  obtain ⟨g, hg⟩ := hET _ _ h
  exact ⟨g, Finset.mem_product.2 ⟨Finset.mem_toLeft.2 (Finset.mem_image.2 ⟨_, hg, rfl⟩),
    Finset.mem_product.2 ⟨Finset.inr_mem_disjSum.2 (Finset.mem_image.2 ⟨_, hg, rfl⟩),
      Finset.mem_univ _⟩⟩⟩

/-- An invariant colouring of the pattern with finitely many colours. -/
theorem colouring : ∃ (n : ℕ) (c : S.New → Fin n),
    (∀ a b, S.newGraph.Adj a b → c a ≠ c b) ∧ ∀ (g : G) a, c (g • a) = c a := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option (Node S.region.fineRegion.Colour))
  let col : L ⊕ S.region.Face → Option (Node S.region.fineRegion.Colour) :=
    Sum.elim (fun _ => none) fun p => some (fineColour S.region.fineRegion.colour p)
  refine ⟨m, fun n => e (col n.1), ?_, ?_⟩
  · rintro ⟨l | p, s⟩ ⟨l' | q, t⟩ h he <;>
      simp only [col, Sum.elim_inl, Sum.elim_inr, e.injective.eq_iff, reduceCtorEq,
        Option.some.injEq] at he
    · exact S.surfaceGraph_inl_inl h.2
    · exact fineColour_ne S.region.fineRegion.colour S.region.fineRegion.colour_injOn
        (SimpleGraph.deleteEdges_le _ h.2) he
  · rintro g ⟨l | p, s⟩
    · rfl
    · exact congrArg e (congrArg some (fineColour_invariant S.region.fineRegion.colour
        S.region.fineRegion.act S.region.fineRegion.act_mem S.region.fineRegion.colour_act g p))

/-- **The pattern of new faces of a cut region.** -/
def newFaces : NewFaces σ S.New where
  edge := S.newEdge
  mate := S.mate
  H := S.newGraph
  Touch := S.Touch
  edge_smul := S.newEdge_smul
  mate_smul _ _ := rfl
  adj_edge := S.adj_newEdge
  edge_mate _ := sideEdge_not _ _
  mate_mate n := Prod.ext rfl (Bool.not_not n.2)
  adj_smul g _ _ h := S.newGraph_smul g h
  touch_smul g _ _ h := S.touch_smul g h
  edge_eq_of_adj := S.newEdge_eq_of_adj
  adj_mate h := ⟨congrArg (!·) h.1, h.2⟩
  mem_of_touch := S.mem_of_touch
  touch_mate h := h
  exists_touch := S.exists_touch
  exists_edge _ _ := S.exists_newEdge
  connected_edge := S.connected_edge
  simplyConnected_edge := S.simplyConnected_edge
  finite_faces := S.finite_faces
  finite_adj := S.finite_adj
  finite_touch := S.finite_touch
  exists_colouring := S.colouring

end CutRegion

end Manifold3.Pattern

end
