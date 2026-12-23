/-
Connectedness in the children of a skeleton with new faces.
-/
import Canon.Lemmas.Manifold3.Pattern.Skeleton

/-!
# Connected faces of a child

Connected parent faces stay connected at every vertex where both are kept.  A path of parent faces
leaves the vertex only into the branch beyond one neighbour at a time, and there the connected
pattern of new faces of that edge takes its place.

## Main results

* `Manifold3.Pattern.NewFaces.reachable_kept`: connected parents give connected kept faces.
* `Manifold3.Pattern.NewFaces.reachable_crossing`: a face crossing an edge reaches its new faces.
* `Manifold3.Pattern.TreeOfPieces.reachable_childGraph`: paths of child faces stay in one child.
-/

noncomputable section

namespace Manifold3.Pattern

variable {G F V N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G N]

namespace NewFaces

variable {σ : Skeleton G D V} (𝒩 : NewFaces σ N)

/-- The new faces of one edge are connected in the child. -/
theorem reachable_new {n n' : N} (h : 𝒩.edge n = 𝒩.edge n') :
    𝒩.childAdj.Reachable (.inr n) (.inr n') := by
  let f : 𝒩.H.induce {i | 𝒩.edge i = 𝒩.edge n} →g 𝒩.childAdj :=
    { toFun := fun i => .inr i.1
      map_rel' := fun h => 𝒩.childAdj_inr_inr.2 h }
  exact (𝒩.connected_edge _ _ ⟨n, rfl⟩ ⟨n', h.symm⟩).map f

/-- A kept face that crosses an edge at its vertex reaches the new faces of the edge. -/
theorem reachable_crossing {k : σ.Kept} {n : N} (hx : k.1.1 = (𝒩.edge n).1)
    (hu : k.1.2 ∈ σ.S (𝒩.edge n).2) : 𝒩.childAdj.Reachable (.inl k) (.inr n) := by
  obtain ⟨n', hn', ht⟩ := 𝒩.exists_touch (𝒩.adj_edge n) (hx ▸ k.2) hu
  exact (𝒩.childAdj_inl_inr.2 ⟨by rw [hn', hx], ht⟩).reachable.trans (𝒩.reachable_new hn')

/-- A child face at `x` represents the parent face `u`: it is the kept face, or a new face of
the edge towards the subtree of `u`. -/
private def Represents (x : V) (u : F) : σ.Kept ⊕ N → Prop
  | .inl k => k.1 = (x, u)
  | .inr n => (𝒩.edge n).1 = x ∧ u ∉ σ.S x ∧
      ∃ (z : V) (q : σ.T.Walk (𝒩.edge n).2 z), u ∈ σ.S z ∧ x ∉ q.support

/-- A walk that avoids a vertex does not join two of its neighbours. -/
private theorem eq_of_walk_avoiding (σ : Skeleton G D V) {x y y' : V} (hy : σ.T.Adj x y)
    (hy' : σ.T.Adj x y') (q : σ.T.Walk y y') (hq : x ∉ q.support) : y = y' := by
  classical
  by_contra hne
  let r : σ.T.Walk y y' := .cons hy.symm (.cons hy' .nil)
  have hr : r.IsPath := by simp [r, hy.symm.ne, hy'.ne, hne]
  have h := (σ.isTree.2.subsingleton_path y y').elim ⟨q.bypass, q.bypass_isPath⟩ ⟨r, hr⟩
  refine hq (q.support_bypass_subset_support ?_)
  rw [show q.bypass = r from congrArg Subtype.val h]
  simp [r]

/-- The vertices of a face are joined by walks among them. -/
private theorem exists_walk (σ : Skeleton G D V) (u : F) {x y : V} (hx : u ∈ σ.S x)
    (hy : u ∈ σ.S y) : ∃ q : σ.T.Walk x y, ∀ z ∈ q.support, u ∈ σ.S z := by
  obtain ⟨q⟩ := σ.preconnected u ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨q.map (SimpleGraph.Embedding.induce _).toHom, fun z hz => ?_⟩
  erw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨i, -, rfl⟩ := hz
  exact i.2

/-- Every parent face is represented at every vertex. -/
private theorem exists_represents (x : V) (u : F) : ∃ a, 𝒩.Represents x u a := by
  classical
  by_cases hu : u ∈ σ.S x
  · exact ⟨.inl ⟨(x, u), hu⟩, rfl⟩
  obtain ⟨z, hz⟩ := σ.exists_mem u
  obtain ⟨q, hq⟩ := σ.isTree.1.exists_isPath x z
  cases q with
  | nil => exact absurd hz hu
  | @cons _ y _ h q =>
    obtain ⟨n, hn⟩ := 𝒩.exists_edge x y h
    have hq' := (SimpleGraph.Walk.cons_isPath_iff h q).1 hq
    exact ⟨.inr n, by rw [hn], hu, z, q.copy (by rw [hn]) rfl, hz, by simpa using hq'.2⟩

/-- All representatives of a face at a vertex are connected. -/
private theorem reachable_represents {x : V} {u : F} {a b : σ.Kept ⊕ N}
    (ha : 𝒩.Represents x u a) (hb : 𝒩.Represents x u b) : 𝒩.childAdj.Reachable a b := by
  rcases a with k | n <;> rcases b with k' | n'
  · rw [Subtype.ext (ha.trans hb.symm)]
  · exact absurd (by simpa [show k.1 = (x, u) from ha] using k.2) hb.2.1
  · exact absurd (by simpa [show k'.1 = (x, u) from hb] using k'.2) ha.2.1
  · obtain ⟨hn, hu, z, q, hz, hq⟩ := ha
    obtain ⟨hn', -, z', q', hz', hq'⟩ := hb
    obtain ⟨r, hr⟩ := exists_walk σ u hz hz'
    refine 𝒩.reachable_new (Prod.ext (hn.trans hn'.symm) ?_)
    refine eq_of_walk_avoiding σ (hn ▸ 𝒩.adj_edge n) (hn' ▸ 𝒩.adj_edge n')
      ((q.append r).append q'.reverse) ?_
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse, not_or]
    exact ⟨⟨hq, fun h => hu (hr x h)⟩, hq'⟩

/-- Adjacent parent faces have connected representatives. -/
private theorem exists_reachable_of_adj (x : V) {u u' : F} (h : D.Adj u u') :
    ∃ a b, 𝒩.Represents x u a ∧ 𝒩.Represents x u' b ∧ 𝒩.childAdj.Reachable a b := by
  classical
  wlog hmem : u' ∈ σ.S x → u ∈ σ.S x generalizing u u'
  · obtain ⟨a, b, ha, hb, hab⟩ := this h.symm fun hu => (hmem fun _ => hu).elim
    exact ⟨b, a, hb, ha, hab.symm⟩
  by_cases hu' : u' ∈ σ.S x
  · let a : σ.Kept := ⟨(x, u), hmem hu'⟩
    let b : σ.Kept := ⟨(x, u'), hu'⟩
    have hab : 𝒩.childAdj.Adj (.inl a) (.inl b) := 𝒩.childAdj_inl_inl.2 ⟨rfl, h⟩
    exact ⟨.inl a, .inl b, rfl, rfl, hab.reachable⟩
  obtain ⟨z, hz, hz'⟩ := σ.exists_mem_of_adj h
  by_cases hu : u ∈ σ.S x
  · obtain ⟨r, hr⟩ := exists_walk σ u hu hz
    have hr' : ∀ i ∈ r.bypass.support, u ∈ σ.S i :=
      fun i hi => hr i (r.support_bypass_subset_support hi)
    revert hr'
    generalize hp : r.bypass = p
    have hpp : p.IsPath := hp ▸ r.bypass_isPath
    intro hr'
    clear hp
    cases p with
    | nil => exact absurd hz' hu'
    | @cons _ y _ hy q =>
      obtain ⟨n, hn⟩ := 𝒩.exists_edge x y hy
      refine ⟨.inl ⟨(x, u), hu⟩, .inr n, rfl, ?_, 𝒩.reachable_crossing (by rw [hn]) ?_⟩
      · exact ⟨by rw [hn], hu', z, q.copy (by rw [hn]) rfl, hz',
          by simpa using ((SimpleGraph.Walk.cons_isPath_iff hy q).1 hpp).2⟩
      · rw [hn]
        exact hr' y (List.mem_cons_of_mem _ q.start_mem_support)
  · obtain ⟨p, hpp⟩ := σ.isTree.1.exists_isPath x z
    cases p with
    | nil => exact absurd hz hu
    | @cons _ y _ hy q =>
      obtain ⟨n, hn⟩ := 𝒩.exists_edge x y hy
      have hq := ((SimpleGraph.Walk.cons_isPath_iff hy q).1 hpp).2
      exact ⟨.inr n, .inr n, ⟨by rw [hn], hu, z, q.copy (by rw [hn]) rfl, hz, by simpa using hq⟩,
        ⟨by rw [hn], hu', z, q.copy (by rw [hn]) rfl, hz', by simpa using hq⟩, .refl _⟩

/-- **Connected parents give connected kept faces** at every vertex where both are kept. -/
theorem reachable_kept {k k' : σ.Kept} (hx : k.1.1 = k'.1.1)
    (h : D.Reachable k.1.2 k'.1.2) : 𝒩.childAdj.Reachable (.inl k) (.inl k') := by
  suffices key : ∀ {u u' : F} (_ : D.Walk u u') {a b : σ.Kept ⊕ N},
      𝒩.Represents k.1.1 u a → 𝒩.Represents k.1.1 u' b → 𝒩.childAdj.Reachable a b by
    obtain ⟨q⟩ := h
    exact key q (show k.1 = (k.1.1, k.1.2) from rfl) (show k'.1 = (k.1.1, k'.1.2) from hx ▸ rfl)
  intro u u' q
  induction q with
  | nil => exact fun ha hb => 𝒩.reachable_represents ha hb
  | @cons u₁ u₂ u₃ h₁₂ _ ih =>
    intro a b ha hb
    obtain ⟨a', c, ha', hc, hac⟩ := 𝒩.exists_reachable_of_adj k.1.1 h₁₂
    exact ((𝒩.reachable_represents ha ha').trans hac).trans (ih hc hb)

end NewFaces

/-- Paths of child faces stay in one child. -/
theorem TreeOfPieces.reachable_childGraph {s : F → F → F → SignType} {K : Type} [MulAction G K]
    (𝒯 : TreeOfPieces G D s V K N) {x : V} {a b : 𝒯.Child x} (h : 𝒯.D'.Reachable a.1 b.1) :
    (𝒯.childGraph x).Reachable a b := by
  obtain ⟨q⟩ := h
  suffices key : ∀ {i j : K ⊕ N} (_ : 𝒯.D'.Walk i j) (hi : 𝒯.vertexOf i = x)
      (hj : 𝒯.vertexOf j = x), (𝒯.childGraph x).Reachable ⟨i, hi⟩ ⟨j, hj⟩ from key q a.2 b.2
  intro i j q
  induction q with
  | nil => exact fun _ _ => .refl _
  | @cons i₁ i₂ i₃ h₁₂ _ ih =>
    intro hi hj
    have hmid : 𝒯.vertexOf i₂ = x := (𝒯.adj'_vertex h₁₂).symm.trans hi
    exact (SimpleGraph.Adj.reachable (u := (⟨i₁, hi⟩ : 𝒯.Child x)) (v := ⟨i₂, hmid⟩) h₁₂).trans
      (ih hmid hj)

end Manifold3.Pattern

end
