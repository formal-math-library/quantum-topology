/-
Trees of pieces from incidences of faces and patterns of new faces.
-/
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# Trees of pieces from skeletons

A cut gives a tree with the parent faces incident to its vertices, a skeleton; a pattern on the
lifts of the surface gives, for every oriented edge, new faces with the parent faces which they
touch. The kept faces of the children are the incidences, and these data make a tree of pieces.

## Main definitions

* `Manifold3.Pattern.Skeleton`: the tree with the incidences.
* `Manifold3.Pattern.NewFaces`: a pattern on the edges.
* `Manifold3.Pattern.NewFaces.treeOfPieces`: the tree of pieces, given the signs of its
  triangles and the squares at the two sides of an edge.
-/

noncomputable section

namespace Manifold3.Pattern

/-- A tree with an incidence relation to the faces of the piece `(G, F, D)`, as a cut gives. -/
structure Skeleton (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F) (V : Type)
    [MulAction G V] where
  /-- The tree. -/
  T : SimpleGraph V
  /-- The faces at a vertex. -/
  S : V → Set F
  /-- It is a tree. -/
  isTree : T.IsTree
  /-- The group preserves it. -/
  adj_smul : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y)
  /-- No edge is inverted. -/
  not_inversion : ∀ (g : G) {x y : V}, T.Adj x y → ¬ (g • x = y ∧ g • y = x)
  /-- Finitely many oriented edges up to the group. -/
  finite_edges : ∃ E : Finset (V × V), ∀ x y, T.Adj x y → ∃ g : G, (g • x, g • y) ∈ E
  /-- Finitely many vertices up to the group. -/
  finite_vertices : ∃ E : Finset V, ∀ x, ∃ g : G, g • x ∈ E
  /-- Adjacency of faces is invariant. -/
  isInvariant : CoxeterExtension.IsInvariant G D
  /-- The faces at a vertex move with it. -/
  smul_mem : ∀ (g : G) {x u}, u ∈ S x → g • u ∈ S (g • x)
  /-- Every face is at some vertex. -/
  exists_mem : ∀ u, ∃ x, u ∈ S x
  /-- Adjacent faces meet at some vertex. -/
  exists_mem_of_adj : ∀ {u v}, D.Adj u v → ∃ x, u ∈ S x ∧ v ∈ S x
  /-- The vertices of a face form a subtree. -/
  preconnected : ∀ u, (T.induce {x | u ∈ S x}).Preconnected
  /-- Finitely many incidences of pairs of equal or adjacent faces up to the group. -/
  finite_incidence : ∃ E : Finset (V × F × F), ∀ x u v, u ∈ S x → v ∈ S x →
    (u = v ∨ D.Adj u v) → ∃ g : G, (g • x, g • u, g • v) ∈ E
  /-- The group has no torsion. -/
  torsionFree : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1
  /-- The faces have an invariant colouring with finitely many colours. -/
  exists_colouring : ∃ (n : ℕ) (c : F → Fin n),
    (∀ u v, D.Adj u v → c u ≠ c v) ∧ ∀ (g : G) u, c (g • u) = c u

/-- A pattern of new faces on the oriented edges of a skeleton. -/
structure NewFaces {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {V : Type}
    [MulAction G V] (σ : Skeleton G D V) (N : Type) [MulAction G N] where
  /-- The oriented edge of a new face, leaving the vertex where the face is. -/
  edge : N → V × V
  /-- The new face on the other side. -/
  mate : N → N
  /-- Adjacency of new faces. -/
  H : SimpleGraph N
  /-- A parent face touches a new face. -/
  Touch : F → N → Prop
  /-- The edge moves with the face. -/
  edge_smul : ∀ (g : G) n, edge (g • n) = g • edge n
  /-- The other side moves with the face. -/
  mate_smul : ∀ (g : G) n, mate (g • n) = g • mate n
  /-- New faces lie on edges. -/
  adj_edge : ∀ n, σ.T.Adj (edge n).1 (edge n).2
  /-- The other side is on the reversed edge. -/
  edge_mate : ∀ n, edge (mate n) = (edge n).swap
  /-- The two sides correspond to each other. -/
  mate_mate : ∀ n, mate (mate n) = n
  /-- Adjacency is invariant. -/
  adj_smul : ∀ (g : G) {n m}, H.Adj n m → H.Adj (g • n) (g • m)
  /-- Touching is invariant. -/
  touch_smul : ∀ (g : G) {u n}, Touch u n → Touch (g • u) (g • n)
  /-- Adjacent new faces belong to one edge. -/
  edge_eq_of_adj : ∀ {n m}, H.Adj n m → edge n = edge m
  /-- The two sides of an edge have the same pattern. -/
  adj_mate : ∀ {n m}, H.Adj n m → H.Adj (mate n) (mate m)
  /-- A face that touches is at both ends. -/
  mem_of_touch : ∀ {u n}, Touch u n → u ∈ σ.S (edge n).1 ∧ u ∈ σ.S (edge n).2
  /-- The two sides are touched alike. -/
  touch_mate : ∀ {u n}, Touch u n → Touch u (mate n)
  /-- A face at both ends of an edge touches a new face of the edge. -/
  exists_touch : ∀ {u x y}, σ.T.Adj x y → u ∈ σ.S x → u ∈ σ.S y →
    ∃ n, edge n = (x, y) ∧ Touch u n
  /-- Every edge has new faces. -/
  exists_edge : ∀ x y, σ.T.Adj x y → ∃ n, edge n = (x, y)
  /-- The new faces of an edge form a connected pattern. -/
  connected_edge : ∀ x y, (H.induce {n | edge n = (x, y)}).Preconnected
  /-- The pattern of an edge is simply connected. -/
  simplyConnected_edge : ∀ x y (A : Type) [Group A] (ω : N → N → A),
    (∀ m n, edge m = (x, y) → H.Adj m n → ω m n * ω n m = 1) →
    (∀ m n r, edge m = (x, y) → H.Adj m n → H.Adj n r → H.Adj r m →
      ω m n * ω n r * ω r m = 1) →
    (∀ m n r t, edge m = (x, y) → m ≠ r → n ≠ t → H.Adj m n → H.Adj n r → H.Adj r t →
      H.Adj t m → ¬ H.Adj m r → ¬ H.Adj n t → ω m n * ω n r * ω r t * ω t m = 1) →
    ∃ f : N → A, ∀ m n, edge m = (x, y) → H.Adj m n → ω m n = (f m)⁻¹ * f n
  /-- Finitely many new faces up to the group. -/
  finite_faces : ∃ E : Finset N, ∀ n, ∃ g : G, g • n ∈ E
  /-- Finitely many adjacent pairs of new faces up to the group. -/
  finite_adj : ∃ E : Finset (N × N), ∀ n m, H.Adj n m → ∃ g : G, (g • n, g • m) ∈ E
  /-- Finitely many touching pairs up to the group. -/
  finite_touch : ∃ E : Finset (F × N), ∀ u n, Touch u n → ∃ g : G, (g • u, g • n) ∈ E
  /-- The new faces have an invariant colouring with finitely many colours. -/
  exists_colouring : ∃ (n : ℕ) (c : N → Fin n),
    (∀ a b, H.Adj a b → c a ≠ c b) ∧ ∀ (g : G) a, c (g • a) = c a

variable {G F V N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G N] {σ : Skeleton G D V}

namespace Skeleton

/-- The kept faces of the children: the incidences. -/
def Kept (σ : Skeleton G D V) : Type := {k : V × F // k.2 ∈ σ.S k.1}

/-- The group moves the incidences. -/
instance : MulAction G σ.Kept where
  smul g k := ⟨g • k.1, σ.smul_mem g k.2⟩
  one_smul k := Subtype.ext (one_smul G k.1)
  mul_smul g h k := Subtype.ext (mul_smul g h k.1)

/-- The value of a moved incidence. -/
@[simp] theorem val_smul (g : G) (k : σ.Kept) : (g • k).1 = g • k.1 :=
  rfl

end Skeleton

namespace NewFaces

variable (𝒩 : NewFaces σ N)

/-- Adjacency of the faces of the children. -/
def childAdj : SimpleGraph (σ.Kept ⊕ N) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl k, .inl k' => k.1.1 = k'.1.1 ∧ D.Adj k.1.2 k'.1.2
    | .inl k, .inr n => k.1.1 = (𝒩.edge n).1 ∧ 𝒩.Touch k.1.2 n
    | .inr _, .inl _ => False
    | .inr n, .inr m => 𝒩.H.Adj n m

/-- Two kept faces are adjacent as their parents are, at one vertex. -/
theorem childAdj_inl_inl {k k' : σ.Kept} :
    𝒩.childAdj.Adj (.inl k) (.inl k') ↔ k.1.1 = k'.1.1 ∧ D.Adj k.1.2 k'.1.2 := by
  rw [childAdj, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h => ⟨fun e => h.2.ne (congrArg (fun k => k.1.2) (Sum.inl_injective e)), .inl h⟩⟩

/-- A kept face is adjacent to the new faces it touches at its vertex. -/
theorem childAdj_inl_inr {k : σ.Kept} {n : N} :
    𝒩.childAdj.Adj (.inl k) (.inr n) ↔ k.1.1 = (𝒩.edge n).1 ∧ 𝒩.Touch k.1.2 n := by
  simp [childAdj]

/-- New faces are adjacent as in their pattern. -/
theorem childAdj_inr_inr {n m : N} : 𝒩.childAdj.Adj (.inr n) (.inr m) ↔ 𝒩.H.Adj n m := by
  rw [childAdj, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,
    fun h => ⟨fun e => h.ne (Sum.inr_injective e), .inl h⟩⟩

/-- **The tree of pieces of a skeleton with new faces.** -/
def treeOfPieces {s : F → F → F → SignType}
    (sign : σ.Kept ⊕ N → σ.Kept ⊕ N → σ.Kept ⊕ N → SignType)
    (hstab : ∀ n : N, ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)
    (hlink : ∀ n a b, 𝒩.childAdj.Adj (.inr n) a → 𝒩.childAdj.Adj (.inr n) b → Relation.ReflTransGen
      (fun c d => 𝒩.childAdj.Adj (.inr n) c ∧ 𝒩.childAdj.Adj (.inr n) d ∧
        (𝒩.childAdj.Adj c d ∨ ∃ e, e ≠ .inr n ∧ 𝒩.childAdj.Adj c e ∧ 𝒩.childAdj.Adj d e)) a b)
    (hfree : ∀ (n : N) a (g : G), 𝒩.childAdj.Adj (.inr n) a → g • n = n →
      Sum.map (g • ·) (g • ·) a = a → g = 1)
    (hpair : ∀ n m (g : G), 𝒩.edge n = 𝒩.edge m → n ≠ m → g • n = n → g • m = m → g = 1)
    (htouch : ∀ k x y, (𝒩.childAdj.induce
      {a | ∃ n, a = .inr n ∧ 𝒩.edge n = (x, y) ∧ 𝒩.childAdj.Adj (.inl k) (.inr n)}).Preconnected)
    (hcommon : ∀ {k k' n m}, 𝒩.childAdj.Adj (.inl k) (.inl k') →
      𝒩.childAdj.Adj (.inl k) (.inr n) → 𝒩.childAdj.Adj (.inl k') (.inr m) →
      𝒩.edge n = 𝒩.edge m →
      ∃ r, 𝒩.edge r = 𝒩.edge n ∧ 𝒩.childAdj.Adj (.inl k) (.inr r) ∧
        𝒩.childAdj.Adj (.inl k') (.inr r))
    (hsquare : ∀ {n a b a' b' c}, 𝒩.childAdj.Adj (.inr n) a → 𝒩.childAdj.Adj (.inr n) b → a ≠ b →
      ¬ 𝒩.childAdj.Adj a b → 𝒩.childAdj.Adj a c → 𝒩.childAdj.Adj b c → c ≠ .inr n →
      Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) a a' →
      Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) b b' →
      ∃ c', c' ≠ .inr (𝒩.mate n) ∧ 𝒩.childAdj.Adj a' c' ∧ 𝒩.childAdj.Adj b' c')
    (hold : ∀ {k k' k''}, 𝒩.childAdj.Adj (.inl k) (.inl k') →
      𝒩.childAdj.Adj (.inl k') (.inl k'') → 𝒩.childAdj.Adj (.inl k'') (.inl k) →
      sign (.inl k) (.inl k') (.inl k'') = s k.1.2 k'.1.2 k''.1.2)
    (hsmul : ∀ (g : G) {a b c}, 𝒩.childAdj.Adj a b → 𝒩.childAdj.Adj b c → 𝒩.childAdj.Adj c a →
      sign (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b) (Sum.map (g • ·) (g • ·) c) =
        sign a b c)
    (hmate : ∀ {n a b a' b'}, 𝒩.childAdj.Adj (.inr n) a → 𝒩.childAdj.Adj a b →
      𝒩.childAdj.Adj b (.inr n) →
      Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) a a' →
      Opposite (fun k : σ.Kept => k.1.1) (fun k => k.1.2) 𝒩.edge 𝒩.mate (𝒩.edge n) b b' →
      sign (.inr (𝒩.mate n)) a' b' = -sign (.inr n) a b)
    (htriangle : ∀ x y, σ.T.Adj x y → ∃ n a b, 𝒩.edge n = (x, y) ∧
      𝒩.childAdj.Adj (.inr n) a ∧ 𝒩.childAdj.Adj a b ∧ 𝒩.childAdj.Adj b (.inr n)) :
    TreeOfPieces G D s V σ.Kept N where
  T := σ.T
  isTree := σ.isTree
  adj_smul := σ.adj_smul
  not_inversion := σ.not_inversion
  finite_edges := σ.finite_edges
  finite_vertices := σ.finite_vertices
  kv k := k.1.1
  old k := k.1.2
  edge := 𝒩.edge
  mate := 𝒩.mate
  D' := 𝒩.childAdj
  kv_smul _ _ := rfl
  old_smul _ _ := rfl
  edge_smul := 𝒩.edge_smul
  mate_smul := 𝒩.mate_smul
  adj_edge := 𝒩.adj_edge
  edge_mate := 𝒩.edge_mate
  mate_mate := 𝒩.mate_mate
  adj'_smul g {a b} h := by
    have mixed : ∀ {k : σ.Kept} {n : N}, 𝒩.childAdj.Adj (.inl k) (.inr n) →
        𝒩.childAdj.Adj (.inl (g • k)) (.inr (g • n)) := fun h =>
      𝒩.childAdj_inl_inr.2
        ⟨by rw [𝒩.edge_smul, Prod.smul_fst, ← (𝒩.childAdj_inl_inr.1 h).1]; rfl,
          𝒩.touch_smul g (𝒩.childAdj_inl_inr.1 h).2⟩
    rcases a with k | n <;> rcases b with k' | m
    · obtain ⟨h₁, h₂⟩ := 𝒩.childAdj_inl_inl.1 h
      exact 𝒩.childAdj_inl_inl.2 ⟨congrArg (g • ·) h₁, σ.isInvariant g h₂⟩
    · exact mixed h
    · exact (mixed h.symm).symm
    · exact 𝒩.childAdj_inr_inr.2 (𝒩.adj_smul g (𝒩.childAdj_inr_inr.1 h))
  adj'_vertex {a b} h := by
    rcases a with k | n <;> rcases b with k' | m
    · exact (𝒩.childAdj_inl_inl.1 h).1
    · exact (𝒩.childAdj_inl_inr.1 h).1
    · exact (𝒩.childAdj_inl_inr.1 h.symm).1.symm
    · exact congrArg Prod.fst (𝒩.edge_eq_of_adj (𝒩.childAdj_inr_inr.1 h))
  old_injective h h' := Subtype.ext (Prod.ext h h')
  old_surjective u := by
    obtain ⟨x, hx⟩ := σ.exists_mem u
    exact ⟨⟨(x, u), hx⟩, rfl⟩
  adj_old h := 𝒩.childAdj_inl_inl.trans (and_iff_right h)
  adj_lift {u v} h := by
    obtain ⟨x, hx, hx'⟩ := σ.exists_mem_of_adj h
    exact ⟨⟨(x, u), hx⟩, ⟨(x, v), hx'⟩, rfl, rfl, rfl⟩
  connected_old u := by
    have : {x | ∃ k : σ.Kept, k.1.1 = x ∧ k.1.2 = u} = {x | u ∈ σ.S x} := by
      ext x
      exact ⟨fun ⟨k, h₁, h₂⟩ => h₁ ▸ h₂ ▸ k.2, fun h => ⟨⟨(x, u), h⟩, rfl, rfl⟩⟩
    rw [this]
    exact σ.preconnected u
  cross_iff k y hy := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k', rfl, hk'⟩
      obtain ⟨n, hn, ht⟩ := 𝒩.exists_touch hy k.2 (hk' ▸ k'.2)
      exact ⟨n, hn, 𝒩.childAdj_inl_inr.2 ⟨by rw [hn], ht⟩⟩
    · rintro ⟨n, hn, h⟩
      have := (𝒩.mem_of_touch (𝒩.childAdj_inl_inr.1 h).2).2
      rw [hn] at this
      exact ⟨⟨(y, k.1.2), this⟩, rfl, rfl⟩
  edge_eq_of_adj h := 𝒩.edge_eq_of_adj (𝒩.childAdj_inr_inr.1 h)
  adj_mate h := 𝒩.childAdj_inr_inr.2 (𝒩.adj_mate (𝒩.childAdj_inr_inr.1 h))
  adj_mate_old {k n} h := by
    have ht := (𝒩.childAdj_inl_inr.1 h).2
    refine ⟨⟨((𝒩.edge n).2, k.1.2), (𝒩.mem_of_touch ht).2⟩, rfl, rfl, ?_⟩
    exact 𝒩.childAdj_inl_inr.2 ⟨by rw [𝒩.edge_mate]; rfl, 𝒩.touch_mate ht⟩
  connected_touch := htouch
  exists_common_touch := hcommon
  square_mate := hsquare
  sign := sign
  sign_old := hold
  sign_mate := hmate
  exists_triangle := htriangle
  exists_edge := 𝒩.exists_edge
  connected_edge x y := by
    let f : 𝒩.H.induce {n | 𝒩.edge n = (x, y)} →g
        𝒩.childAdj.induce {a | ∃ n, a = Sum.inr n ∧ 𝒩.edge n = (x, y)} :=
      { toFun := fun n => ⟨.inr n.1, n.1, rfl, n.2⟩
        map_rel' := fun {n m} h => 𝒩.childAdj_inr_inr.2 h }
    refine (𝒩.connected_edge x y).map f fun ⟨a, n, ha, hn⟩ => ⟨⟨n, hn⟩, Subtype.ext ha.symm⟩
  simplyConnected_edge x y A _ ω h₁ h₂ h₃ := by
    simp only [childAdj_inr_inr] at h₁ h₂ h₃ ⊢
    exact 𝒩.simplyConnected_edge x y A ω h₁ h₂ h₃
  torsionFree := σ.torsionFree
  stabiliser_comm := hstab
  connected_link := hlink
  free_adj := hfree
  free_pair := hpair
  sign_smul := hsmul
  exists_colouring_old := σ.exists_colouring
  finite_faces := by
    classical
    obtain ⟨E, hE⟩ := σ.finite_incidence
    obtain ⟨E', hE'⟩ := 𝒩.finite_faces
    let K : Set σ.Kept := {k | (k.1.1, k.1.2, k.1.2) ∈ E}
    have hK : K.Finite := E.finite_toSet.preimage fun k _ k' _ e => by
      simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Prod.ext e.1 e.2.1)
    refine ⟨hK.toFinset.disjSum E', fun a => ?_⟩
    rcases a with k | n
    · obtain ⟨g, hg⟩ := hE k.1.1 k.1.2 k.1.2 k.2 k.2 (.inl rfl)
      exact ⟨g, Finset.inl_mem_disjSum.2 (hK.mem_toFinset.2 hg)⟩
    · obtain ⟨g, hg⟩ := hE' n
      exact ⟨g, Finset.inr_mem_disjSum.2 hg⟩
  finite_adj := by
    classical
    obtain ⟨E, hE⟩ := σ.finite_incidence
    obtain ⟨Et, hEt⟩ := 𝒩.finite_touch
    obtain ⟨En, hEn⟩ := 𝒩.finite_adj
    let A : Set ((σ.Kept ⊕ N) × (σ.Kept ⊕ N)) :=
      {p | ∃ k k' : σ.Kept, p = (.inl k, .inl k') ∧ k'.1.1 = k.1.1 ∧
        (k.1.1, k.1.2, k'.1.2) ∈ E}
    let B : Set ((σ.Kept ⊕ N) × (σ.Kept ⊕ N)) :=
      {p | ∃ (k : σ.Kept) (n : N), p = (.inl k, .inr n) ∧ k.1.1 = (𝒩.edge n).1 ∧
        (k.1.2, n) ∈ Et}
    have hB : B.Finite := by
      refine Set.Finite.of_finite_image (f := fun p => Prod.map
        (Sum.elim (fun k : σ.Kept => some k.1.2) fun _ => none)
        (Sum.elim (fun _ => none) fun n : N => some n) p)
        ((Et.finite_toSet.image fun p => (some p.1, some p.2)).subset ?_) ?_
      · rintro _ ⟨_, ⟨k, n, rfl, -, h⟩, rfl⟩
        exact ⟨(k.1.2, n), h, rfl⟩
      · rintro _ ⟨k, n, rfl, hk, -⟩ _ ⟨k', n', rfl, hk', -⟩ e
        simp only [Prod.map, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Option.some.injEq] at e
        obtain ⟨e₁, rfl⟩ := e
        rw [show k = k' from Subtype.ext (Prod.ext (hk.trans hk'.symm) e₁)]
    have hA : A.Finite := by
      refine Set.Finite.of_finite_image (f := fun p => Prod.map
        (Sum.elim (fun k : σ.Kept => some k.1) fun _ => none)
        (Sum.elim (fun k : σ.Kept => some k.1) fun _ => none) p)
        ((E.finite_toSet.image fun p => (some (p.1, p.2.1), some (p.1, p.2.2))).subset ?_) ?_
      · rintro _ ⟨_, ⟨k, k', rfl, h', h⟩, rfl⟩
        exact ⟨_, h, by simp [Prod.ext_iff, h']⟩
      · rintro _ ⟨k, l, rfl, -, -⟩ _ ⟨k', l', rfl, -, -⟩ e
        simp only [Prod.map, Sum.elim_inl, Prod.mk.injEq, Option.some.injEq] at e
        rw [Subtype.ext e.1, Subtype.ext e.2]
    refine ⟨(hA.union (hB.union ((hB.image Prod.swap).union
      (En.finite_toSet.image (Prod.map (Sum.inr (α := σ.Kept)) Sum.inr))))).toFinset,
      fun a b h => ?_⟩
    simp only [Set.Finite.mem_toFinset]
    have mixed : ∀ {k : σ.Kept} {n : N}, 𝒩.childAdj.Adj (.inl k) (.inr n) →
        ∃ g : G, ((Sum.inl (g • k), Sum.inr (g • n)) : (σ.Kept ⊕ N) × (σ.Kept ⊕ N)) ∈ B := by
      intro k n h
      obtain ⟨h₁, h₂⟩ := 𝒩.childAdj_inl_inr.1 h
      obtain ⟨g, hg⟩ := hEt _ _ h₂
      exact ⟨g, g • k, g • n, rfl, by rw [𝒩.edge_smul, Prod.smul_fst, ← h₁]; rfl, hg⟩
    rcases a with k | n <;> rcases b with k' | m
    · obtain ⟨h₁, h₂⟩ := 𝒩.childAdj_inl_inl.1 h
      obtain ⟨g, hg⟩ := hE k.1.1 k.1.2 k'.1.2 k.2 (h₁ ▸ k'.2) (.inr h₂)
      exact ⟨g, .inl ⟨g • k, g • k', rfl, congrArg (g • ·) h₁.symm, hg⟩⟩
    · obtain ⟨g, hg⟩ := mixed h
      exact ⟨g, .inr (.inl hg)⟩
    · obtain ⟨g, hg⟩ := mixed h.symm
      exact ⟨g, .inr (.inr (.inl ⟨_, hg, rfl⟩))⟩
    · obtain ⟨g, hg⟩ := hEn n m (𝒩.childAdj_inr_inr.1 h)
      exact ⟨g, .inr (.inr (.inr ⟨_, hg, rfl⟩))⟩
  exists_colouring := by
    obtain ⟨p, c, hc, hc'⟩ := σ.exists_colouring
    obtain ⟨q, d, hd, hd'⟩ := 𝒩.exists_colouring
    refine ⟨p + q, fun a => finSumFinEquiv (Sum.map (fun k : σ.Kept => c k.1.2) d a),
      fun a b h e => ?_, fun g a => ?_⟩
    · replace e := finSumFinEquiv.injective e
      rcases a with k | n <;> rcases b with k' | m
      · exact hc _ _ (𝒩.childAdj_inl_inl.1 h).2 (Sum.inl_injective e)
      · exact Sum.inl_ne_inr e
      · exact Sum.inr_ne_inl e
      · exact hd _ _ (𝒩.childAdj_inr_inr.1 h) (Sum.inr_injective e)
    · rcases a with k | n
      · exact congrArg (fun i => finSumFinEquiv (Sum.inl i)) (hc' g k.1.2)
      · exact congrArg (fun i => finSumFinEquiv (Sum.inr i)) (hd' g n)

end NewFaces

end Manifold3.Pattern

end
