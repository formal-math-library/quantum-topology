/-
Two cells at an edge of two kept faces.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionKept
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Two cells at a kept edge

Two adjacent parent faces at one vertex of the tree either share one edge there, and then their
two triangles lie one at each end while the label changes once between them, or they share none,
and then by the Helly property every triangle is at the vertex while a square is there as a whole
or is cut once between two opposite sides.  So the two parent cells give two cells of the child.

## Main results

* `Manifold3.Pattern.Skeleton.exists_adj_mem`: two faces at two vertices share a first edge.
* `Manifold3.Pattern.Skeleton.mem_of_helly`: a common neighbour is at the only common vertex.
* `Manifold3.Pattern.CutRegion.kept_cells_of_parent`: two cells at a kept edge.

This file contains auxiliary lemmas only.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]

namespace Skeleton

variable (σ : Skeleton G D V)

/-- The path between two vertices of a face has all its vertices at the face. -/
theorem exists_path_mem {u : F} {x z : V} (hx : u ∈ σ.S x) (hz : u ∈ σ.S z) :
    ∃ P : σ.T.Walk x z, P.IsPath ∧ ∀ y ∈ P.support, u ∈ σ.S y := by
  classical
  obtain ⟨P⟩ := σ.preconnected u ⟨x, hx⟩ ⟨z, hz⟩
  let f := (SimpleGraph.Embedding.induce (G := σ.T) {y | u ∈ σ.S y}).toHom
  refine ⟨(P.toPath.1.map f : σ.T.Walk x z), P.toPath.2.map Subtype.val_injective,
    fun y hy => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1
    ((congrArg (y ∈ ·) (SimpleGraph.Walk.support_map f P.toPath.1)).mp hy)
  exact a.2

/-- Two faces at two vertices are both at a neighbour of the first. -/
theorem exists_adj_mem {u v : F} {x z : V} (hux : u ∈ σ.S x) (hvx : v ∈ σ.S x) (huz : u ∈ σ.S z)
    (hvz : v ∈ σ.S z) (hne : x ≠ z) : ∃ y, σ.T.Adj x y ∧ u ∈ σ.S y ∧ v ∈ σ.S y := by
  obtain ⟨P, hP, hPu⟩ := σ.exists_path_mem hux huz
  obtain ⟨Q, hQ, hQv⟩ := σ.exists_path_mem hvx hvz
  obtain rfl : P = Q := (σ.isTree.existsUnique_path x z).unique hP hQ
  cases P with
  | nil => exact absurd rfl hne
  | cons h _ => exact ⟨_, h, hPu _ (by simp), hQv _ (by simp)⟩

/-- **A common neighbour of two faces that share one vertex only is there.** -/
theorem mem_of_helly {u v w : F} {x : V} (hux : u ∈ σ.S x) (hvx : v ∈ σ.S x)
    (honly : ∀ y, u ∈ σ.S y → v ∈ σ.S y → y = x) (hu : D.Adj u w) (hv : D.Adj v w) :
    w ∈ σ.S x := by
  obtain ⟨a, hua, hwa⟩ := σ.exists_mem_of_adj hu
  obtain ⟨b, hvb, hwb⟩ := σ.exists_mem_of_adj hv
  obtain ⟨P, hP, hPu⟩ := σ.exists_path_mem hua hux
  obtain ⟨Q, hQ, hQv⟩ := σ.exists_path_mem hvx hvb
  obtain ⟨R, hR, hRw⟩ := σ.exists_path_mem hwa hwb
  have hPQ : (P.append Q).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
    refine ⟨hP.support_nodup, hQ.support_nodup.tail, fun y hy hy' => ?_⟩
    obtain rfl := honly y (hPu y hy) (hQv y (List.mem_of_mem_tail hy'))
    have := hQ.support_nodup
    rw [← Q.cons_tail_support, List.nodup_cons] at this
    exact this.1 hy'
  refine hRw x ?_
  rw [(σ.isTree.existsUnique_path a b).unique hR hPQ, SimpleGraph.Walk.mem_support_append_iff]
  exact .inl P.end_mem_support

end Skeleton

namespace CutRegion

variable [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The label changes between two parent faces after a position. -/
def IsChange (u v : F) (w : S.region.Pos) : Prop :=
  (S.label w = .inl u ∧ S.label (S.region.next w) = .inl v) ∨
    (S.label w = .inl v ∧ S.label (S.region.next w) = .inl u)

variable {S}

/-- The two faces of a change are at both ends of the edge there. -/
theorem IsChange.mem {u v : F} {w : S.region.Pos} (h : S.IsChange u v w) :
    (u ∈ σ.S (S.plane (S.region.bd w)).1 ∧ u ∈ σ.S (S.plane (S.region.bd w)).2) ∧
      v ∈ σ.S (S.plane (S.region.bd w)).1 ∧ v ∈ σ.S (S.plane (S.region.bd w)).2 := by
  have hP : S.plane (S.region.bd (S.region.next w)) = S.plane (S.region.bd w) :=
    S.isLevel _ (S.region.isBoundary.edge_mem w) _ (by simp) _ (by simp)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> have m₁ := S.mem_label w _ h₁ <;>
    have m₂ := S.mem_label _ _ h₂ <;> rw [hP] at m₂
  exacts [⟨m₁, m₂⟩, ⟨m₂, m₁⟩]

variable (S)

/-- A square read backwards from its second face. -/
theorem isSquare_reverse {a b c d : F} (h : IsSquare D a b c d) : IsSquare D b a d c :=
  ⟨h.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

variable
  (hedge : ∀ {u v x y}, D.Adj u v → σ.T.Adj x y → u ∈ σ.S x → v ∈ σ.S x → u ∈ σ.S y →
    v ∈ σ.S y → (∀ w w', ¬ IsSquare D u v w w') ∧ ∃ wx wy, {w | D.Adj u w ∧ D.Adj v w} = {wx, wy} ∧
      wx ∈ σ.S x ∧ wx ∉ σ.S y ∧ wy ∈ σ.S y ∧ wy ∉ σ.S x)
  (huniq : ∀ {u v x y y'}, D.Adj u v → σ.T.Adj x y → σ.T.Adj x y' → u ∈ σ.S x → v ∈ σ.S x →
    u ∈ σ.S y → v ∈ σ.S y → u ∈ σ.S y' → v ∈ σ.S y' → y = y')
  (hchange : ∀ {u v} {w w' : S.region.Pos}, u ≠ v → S.IsChange u v w → S.IsChange u v w' →
    S.plane (S.region.bd w) = S.plane (S.region.bd w') → w = w')
  (hsquare : ∀ {u w v} {i : S.region.Pos}, u ≠ w → ¬ D.Adj u w → S.IsChange u w i → D.Adj u v →
    D.Adj w v → (v ∈ σ.S (S.plane (S.region.bd i)).1 ∨ v ∈ σ.S (S.plane (S.region.bd i)).2) →
    ∃ y, IsSquare D u v w y)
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
  (heq : ∀ a b c d, IsSquare D a b c d → ∀ w, D.Adj a w → D.Adj c w → w = b ∨ w = d)
  (hcrossed : ∀ (n : S.New) (k k' : σ.Kept), k ≠ k' →
    S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
    ¬ D.Adj k.1.2 k'.1.2 →
    {c | S.newFaces.childAdj.Adj (.inl k) c ∧ S.newFaces.childAdj.Adj (.inl k') c}.encard = 2)
  (hcommon : ∀ u v, D.Adj u v →
    {w | D.Adj u w ∧ D.Adj v w}.encard + {e : F × F | IsSquare D u v e.1 e.2}.encard = 2)

include hsquare hcases heq hcrossed in
/-- Where two faces share no edge at their vertex, each square at them with just the face opposite
the second one at the vertex is cut once: one square of the child with a new face. -/
theorem encard_crossing_squares {k k' : σ.Kept} (hv : k.1.1 = k'.1.1) (h : D.Adj k.1.2 k'.1.2) :
    {e : σ.Kept × S.New | e.1 ≠ k ∧ ¬ D.Adj k.1.2 e.1.1.2 ∧ D.Adj k'.1.2 e.1.1.2 ∧
        S.newFaces.childAdj.Adj (.inl k) (.inr e.2) ∧
        S.newFaces.childAdj.Adj (.inl e.1) (.inr e.2)}.encard =
      {e : F × F | IsSquare D k.1.2 k'.1.2 e.1 e.2 ∧ e.1 ∈ σ.S k.1.1 ∧
        e.2 ∉ σ.S k.1.1}.encard := by
  classical
  obtain ⟨⟨x, u⟩, hu⟩ := k
  obtain ⟨⟨x', v⟩, hv'⟩ := k'
  obtain rfl : x = x' := hv
  simp only at h hu hv' ⊢
  set k : σ.Kept := ⟨(x, u), hu⟩
  set k' : σ.Kept := ⟨(x, v), hv'⟩
  set A := {e : F × F | IsSquare D u v e.1 e.2 ∧ e.1 ∈ σ.S x ∧ e.2 ∉ σ.S x}
  set B := {e : σ.Kept × S.New | e.1 ≠ k ∧ ¬ D.Adj u e.1.1.2 ∧ D.Adj v e.1.1.2 ∧
    S.newFaces.childAdj.Adj (.inl k) (.inr e.2) ∧
    S.newFaces.childAdj.Adj (.inl e.1) (.inr e.2)}
  -- a crossing with one more kept neighbour has no other face between its two sides
  have two : ∀ {e : σ.Kept × S.New}, e ∈ B → ∀ {c}, c ≠ Sum.inl k' →
      S.newFaces.childAdj.Adj (.inl k) c → S.newFaces.childAdj.Adj (.inl e.1) c →
      c = Sum.inr e.2 := by
    rintro ⟨⟨⟨y, a⟩, ha⟩, n⟩ ⟨hne, hna, hva, hn, hn'⟩ c hc h₁ h₂
    obtain ⟨p, q, hpq, hset⟩ := Set.encard_eq_two.1 (hcrossed n k _ hne.symm hn hn' hna)
    have hy : x = y := (S.newFaces.childAdj_inl_inr.1 hn).1.trans
      (S.newFaces.childAdj_inl_inr.1 hn').1.symm
    have hk' := hset.subset (show Sum.inl k' ∈ _ from
      ⟨S.newFaces.childAdj_inl_inl.2 ⟨rfl, h⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨hy.symm, hva.symm⟩⟩)
    have hc' := hset.subset (show c ∈ _ from ⟨h₁, h₂⟩)
    have hn'' := hset.subset (show Sum.inr n ∈ _ from ⟨hn, hn'⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk' hc' hn''
    rcases hk' with e₁ | e₁ <;> rcases hc' with e₂ | e₂ <;> rcases hn'' with e₃ | e₃
    all_goals first
      | exact e₂.trans e₃.symm
      | exact absurd (e₂.trans e₁.symm) hc
      | exact absurd (e₁.trans e₃.symm) Sum.inl_ne_inr
  have vert : ∀ {e : σ.Kept × S.New}, e ∈ B → e.1.1.1 = x := fun {e} he =>
    (S.newFaces.childAdj_inl_inr.1 he.2.2.2.2).1.trans
      (S.newFaces.childAdj_inl_inr.1 he.2.2.2.1).1.symm
  have parent : ∀ {e : σ.Kept × S.New}, e ∈ B → ∃ b, (e.1.1.2, b) ∈ A := by
    intro e he
    obtain ⟨hne, hna, hva, hn, hn'⟩ := id he
    have hx := vert he
    have hua : u ≠ e.1.1.2 := fun e' => hne (Subtype.ext (Prod.ext hx e'.symm))
    obtain ⟨i, hi, hend⟩ : ∃ i, S.IsChange u e.1.1.2 i ∧
        ((S.plane (S.region.bd i)).1 = x ∨ (S.plane (S.region.bd i)).2 = x) := by
      have h₁ := S.encard_new_common (k := k) (k' := e.1) hx.symm hne.symm
      obtain ⟨i, hi⟩ := Set.encard_ne_zero.1 (h₁.symm.trans_ne
        (Set.encard_ne_zero.2 ⟨e.2, hn, hn'⟩))
      exact ⟨i, hi.1, hi.2⟩
    obtain ⟨b, hb⟩ := hsquare hua hna hi h hva.symm
      (hend.imp (fun e' => by rw [e']; exact hv') fun e' => by rw [e']; exact hv')
    refine ⟨b, hb, hx ▸ e.1.2, fun hbx => Sum.inl_ne_inr (two he (c := .inl ⟨(x, b), hbx⟩)
      (fun e' => hb.2.2.2.2.2.1 (congrArg (fun j : σ.Kept => j.1.2) (Sum.inl_injective e')).symm)
      (S.newFaces.childAdj_inl_inl.2 ⟨rfl, hb.2.2.2.1.symm⟩)
      (S.newFaces.childAdj_inl_inl.2 ⟨hx, hb.2.2.1⟩))⟩
  have hinjA : Set.InjOn Prod.fst A := by
    rintro ⟨a, b⟩ ⟨hs, -⟩ ⟨a', b'⟩ ⟨hs', -⟩ (rfl : a = a')
    refine Prod.ext rfl ((heq u v a b hs b' hs'.2.2.2.1.symm hs'.2.2.1).resolve_left
      hs'.2.2.2.2.2.1.symm).symm
  have hinjB : Set.InjOn (fun e : σ.Kept × S.New => e.1.1.2) B := by
    intro e he e' he' hee
    have h₁ : e.1 = e'.1 := Subtype.ext (Prod.ext ((vert he).trans (vert he').symm) hee)
    exact Prod.ext h₁ (Sum.inr_injective
      (two he Sum.inr_ne_inl he'.2.2.2.1 (h₁.symm ▸ he'.2.2.2.2))).symm
  rw [← hinjB.encard_image, ← hinjA.encard_image]
  congr 1
  ext a
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨b, hb⟩ := parent he
    exact ⟨_, hb, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨hs, hax, hbx⟩, rfl⟩
    rcases hcases hs with hall | ⟨hv₁, hb₁, hch⟩ | ⟨hu₁, ha₁, -⟩
    · exact absurd ((hall x).2 hu).2 hbx
    · obtain ⟨y₀, hby, hay⟩ := σ.exists_mem_of_adj hs.2.2.1.symm
      obtain ⟨y₁, huy, hby₁⟩ := σ.exists_mem_of_adj hs.2.2.2.1.symm
      obtain rfl := hb₁ hby hby₁
      obtain ⟨y, hxy, huy', hay'⟩ :=
        σ.exists_adj_mem hu hax huy hay fun e => hbx (e ▸ hby)
      obtain ⟨i, hi, hP⟩ := hch hxy hu hax huy' hay'
      have h₁ := S.encard_new_common (k := k) (k' := ⟨(x, a), hax⟩) rfl
        fun e => hs.2.2.2.2.1 (congrArg (fun j : σ.Kept => j.1.2) e)
      obtain ⟨n, hn, hn'⟩ := Set.encard_ne_zero.1 (h₁.trans_ne (Set.encard_ne_zero.2 ⟨i, hi,
        hP.imp (fun e => by rw [e]) (fun e => by rw [e])⟩))
      exact ⟨(⟨(x, a), hax⟩, n), ⟨fun e => hs.2.2.2.2.1
        (congrArg (fun j : σ.Kept => j.1.2) e).symm, hs.2.2.2.2.2.2.1, hs.2.1, hn, hn'⟩, rfl⟩
    · obtain ⟨z, haz, hbz⟩ := σ.exists_mem_of_adj hs.2.2.1
      exact absurd (ha₁ hax haz ▸ hbz) hbx

include hedge huniq hchange hsquare hcases heq hcrossed hcommon in
/-- **An edge of two kept faces has two cells.** -/
theorem kept_cells_of_parent (k k' : σ.Kept)
    (hadj : S.newFaces.childAdj.Adj (.inl k) (.inl k')) :
    {w | S.newFaces.childAdj.Adj (.inl k) w ∧ S.newFaces.childAdj.Adj (.inl k') w}.encard +
      {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
        IsSquare S.newFaces.childAdj (.inl k) (.inl k') e.1 e.2}.encard = 2 := by
  classical
  obtain ⟨hkv, hD⟩ := S.newFaces.childAdj_inl_inl.1 hadj
  have hne : k ≠ k' := fun e => hD.ne (by rw [e])
  rw [S.encard_common_kept, S.encard_squares_kept hadj, S.encard_new_common hkv hne]
  obtain ⟨⟨x, u⟩, hu⟩ := k
  obtain ⟨⟨x', v⟩, hv⟩ := k'
  obtain rfl : x = x' := hkv
  simp only at hD hu hv ⊢
  -- the kept third faces are the common neighbours at the vertex
  have htri : {j : σ.Kept | (j.1.1 = x ∧ D.Adj u j.1.2) ∧ (j.1.1 = x ∧ D.Adj v j.1.2)}.encard =
      {w | (D.Adj u w ∧ D.Adj v w) ∧ w ∈ σ.S x}.encard := by
    have hinj : Set.InjOn (fun j : σ.Kept => j.1.2)
        {j : σ.Kept | (j.1.1 = x ∧ D.Adj u j.1.2) ∧ (j.1.1 = x ∧ D.Adj v j.1.2)} :=
      fun j hj j' hj' e => Subtype.ext (Prod.ext (hj.1.1.trans hj'.1.1.symm) e)
    rw [← hinj.encard_image]
    congr 1
    ext w
    exact ⟨fun ⟨j, ⟨⟨e, h₁⟩, _, h₂⟩, hw⟩ => hw ▸ ⟨⟨h₁, h₂⟩, e ▸ j.2⟩,
      fun ⟨⟨h₁, h₂⟩, hw⟩ => ⟨⟨(x, w), hw⟩, ⟨⟨rfl, h₁⟩, rfl, h₂⟩, rfl⟩⟩
  rw [htri]
  -- a crossing beside the edge means a square of the parent there
  have noCross : (∀ w w', ¬ IsSquare D u v w w') → ∀ {a : σ.Kept} {n : S.New},
      a ≠ ⟨(x, u), hu⟩ → ¬ D.Adj u a.1.2 → D.Adj v a.1.2 →
      S.newFaces.childAdj.Adj (.inl ⟨(x, u), hu⟩) (.inr n) →
      S.newFaces.childAdj.Adj (.inl a) (.inr n) → False := by
    intro hno a n hna hnu hva hn hn'
    have hx : x = a.1.1 := (S.newFaces.childAdj_inl_inr.1 hn).1.trans
      (S.newFaces.childAdj_inl_inr.1 hn').1.symm
    have h₁ := S.encard_new_common (k := ⟨(x, u), hu⟩) (k' := a) hx hna.symm
    obtain ⟨i, hi, hend⟩ :=
      Set.encard_ne_zero.1 (h₁.symm.trans_ne (Set.encard_ne_zero.2 ⟨n, hn, hn'⟩))
    obtain ⟨b, hb⟩ := hsquare (fun e => hna (Subtype.ext (Prod.ext hx.symm e.symm))) hnu hi hD
      hva.symm (hend.imp (fun e => by rw [e]; exact hv) fun e => by rw [e]; exact hv)
    exact hno _ _ hb
  by_cases hshare : ∃ y, σ.T.Adj x y ∧ u ∈ σ.S y ∧ v ∈ σ.S y
  · obtain ⟨y, hxy, huy, hvy⟩ := hshare
    obtain ⟨hno, wx, wy, hN, hwx, -, -, hwy⟩ := hedge hD hxy hu hv huy hvy
    have hT : {w | (D.Adj u w ∧ D.Adj v w) ∧ w ∈ σ.S x} = {wx} := by
      ext w
      refine ⟨fun ⟨hw, hwS⟩ => ?_, fun e => e ▸ ⟨hN.ge (Set.mem_insert wx _), hwx⟩⟩
      exact (show w = wx ∨ w = wy from hN.subset hw).resolve_right fun e => hwy (e ▸ hwS)
    have hplane : ∀ i, S.IsChange u v i →
        ((S.plane (S.region.bd i)).1 = x ∨ (S.plane (S.region.bd i)).2 = x) →
        S.plane (S.region.bd i) = (x, y) ∨ S.plane (S.region.bd i) = (y, x) := by
      intro i hi he
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi.mem
      rcases he with he | he
      · exact .inl (Prod.ext he
          (huniq hD (he ▸ S.adj_plane _) hxy hu hv h2 h4 huy hvy))
      · exact .inr (Prod.ext
          (huniq hD (he ▸ (S.adj_plane _).symm) hxy hu hv h1 h3 huy hvy) he)
    have hone : {i | S.IsChange u v i ∧
        ((S.plane (S.region.bd i)).1 = x ∨ (S.plane (S.region.bd i)).2 = x)}.encard = 1 := by
      obtain ⟨a, ha, hPa⟩ := S.exists_label hxy hu huy
      obtain ⟨b, hb, hPb⟩ := S.exists_label hxy hv hvy
      have hsame : ∀ {a b : S.region.Vert}, (S.plane a = (x, y) ∨ S.plane a = (y, x)) →
          (S.plane b = (x, y) ∨ S.plane b = (y, x)) → S.plane a = S.plane b := by
        intro a b h₁ h₂
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact h₁.trans h₂.symm
        · exact absurd (by rw [h₁, h₂]; rfl) (S.plane_ne_swap a b)
        · exact absurd (by rw [h₁, h₂]; rfl) (S.plane_ne_swap a b)
        · exact h₁.trans h₂.symm
      obtain ⟨i, hi, hiuv⟩ := S.exists_change a b u v ha hb hD (hsame hPa hPb)
      refine Set.encard_eq_one.2 ⟨i, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hiuv, ?_⟩,
        fun j ⟨hj, hje⟩ => hchange hD.ne hj hiuv ((hsame (hplane j hj hje) hPa).trans hi.symm)⟩⟩
      rw [hi]
      exact hPa.imp (fun e => by rw [e]) (fun e => by rw [e])
    simp only [IsChange] at hone
    rw [hT, hone, Set.encard_singleton,
      Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e he => hno _ _ he.2.2),
      Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e he =>
        noCross hno he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2),
      Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun e he => ?_)]
    · norm_num
    obtain ⟨hne', hn₁, hn₂, hn, hn'⟩ := he
    have hx : x = e.2.1.1 := (S.newFaces.childAdj_inl_inr.1 hn).1.trans
      (S.newFaces.childAdj_inl_inr.1 hn').1.symm
    have h₁ := S.encard_new_common (k := ⟨(x, v), hv⟩) (k' := e.2) hx hne'.symm
    obtain ⟨i, hi, hend⟩ :=
      Set.encard_ne_zero.1 (h₁.symm.trans_ne (Set.encard_ne_zero.2 ⟨e.1, hn, hn'⟩))
    obtain ⟨b, hb⟩ := hsquare (fun e' => hne' (Subtype.ext (Prod.ext hx.symm e'.symm))) hn₁ hi
      hD.symm hn₂.symm (hend.imp (fun e => by rw [e]; exact hu) fun e => by rw [e]; exact hu)
    exact hno _ _ (isSquare_reverse hb)
  -- no common edge: all parent cells give one each
  have honly : ∀ y, u ∈ σ.S y → v ∈ σ.S y → y = x := fun y huy hvy => by_contra fun hy =>
    hshare (σ.exists_adj_mem hu hv huy hvy (Ne.symm hy))
  have hT : {w | (D.Adj u w ∧ D.Adj v w) ∧ w ∈ σ.S x} = {w | D.Adj u w ∧ D.Adj v w} :=
    Set.ext fun w => ⟨And.left, fun h => ⟨h, σ.mem_of_helly hu hv honly h.1 h.2⟩⟩
  have hC : {i | ((S.label i = .inl u ∧ S.label (S.region.next i) = .inl v) ∨
      (S.label i = .inl v ∧ S.label (S.region.next i) = .inl u)) ∧
      ((S.plane (S.region.bd i)).1 = x ∨ (S.plane (S.region.bd i)).2 = x)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun i ⟨hi, he⟩ => hshare ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := IsChange.mem (S := S) hi
    rcases he with e | e
    · exact ⟨_, e ▸ S.adj_plane _, h2, h4⟩
    · exact ⟨_, e ▸ (S.adj_plane _).symm, h1, h3⟩
  rw [hT, hC, Set.encard_empty, add_zero]
  set Q := {e : F × F | IsSquare D u v e.1 e.2}
  -- the squares with both, the one, or the other further face at the vertex
  have hQ0 : {e : σ.Kept × σ.Kept | e.1.1.1 = x ∧ e.2.1.1 = x ∧
      IsSquare D u v e.1.1.2 e.2.1.2}.encard =
        {e ∈ Q | e.1 ∈ σ.S x ∧ e.2 ∈ σ.S x}.encard := by
    have hinj : Set.InjOn (fun e : σ.Kept × σ.Kept => (e.1.1.2, e.2.1.2))
        {e : σ.Kept × σ.Kept | e.1.1.1 = x ∧ e.2.1.1 = x ∧
          IsSquare D u v e.1.1.2 e.2.1.2} := fun e he e' he' heq' => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 heq'
      exact Prod.ext (Subtype.ext (Prod.ext (he.1.trans he'.1.symm) h₁))
        (Subtype.ext (Prod.ext (he.2.1.trans he'.2.1.symm) h₂))
    rw [← hinj.encard_image]
    congr 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨i, j⟩, ⟨h₁, h₂, hs⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨hs, h₁ ▸ i.2, h₂ ▸ j.2⟩
    · rintro ⟨hs, ha, hb⟩
      exact ⟨(⟨(x, a), ha⟩, ⟨(x, b), hb⟩), ⟨rfl, rfl, hs⟩, rfl⟩
  have hQ1 := S.encard_crossing_squares hsquare hcases heq hcrossed
    (k := ⟨(x, u), hu⟩) (k' := ⟨(x, v), hv⟩) rfl hD
  have hQ2 : {e : S.New × σ.Kept | e.2 ≠ ⟨(x, v), hv⟩ ∧ ¬ D.Adj v e.2.1.2 ∧ D.Adj u e.2.1.2 ∧
      S.newFaces.childAdj.Adj (.inl ⟨(x, v), hv⟩) (.inr e.1) ∧
      S.newFaces.childAdj.Adj (.inl e.2) (.inr e.1)}.encard =
        {e ∈ Q | e.1 ∉ σ.S x ∧ e.2 ∈ σ.S x}.encard := by
    have h₁ := S.encard_crossing_squares hsquare hcases heq hcrossed
      (k := ⟨(x, v), hv⟩) (k' := ⟨(x, u), hu⟩) rfl hD.symm
    simp only at h₁
    rw [← Prod.swap_injective.encard_image, ← Prod.swap_injective.encard_image
      {e ∈ Q | e.1 ∉ σ.S x ∧ e.2 ∈ σ.S x}]
    refine (Eq.trans ?_ h₁).trans ?_ <;> congr 1 <;> ext ⟨a, b⟩
    · simp
    · simp only [Q, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨hs, ha, hb⟩ => ⟨b, a, ⟨isSquare_reverse hs, hb, ha⟩, rfl, rfl⟩,
        fun ⟨b', a', ⟨hs, hb, ha⟩, e₁, e₂⟩ => e₁ ▸ e₂ ▸ ⟨isSquare_reverse hs, ha, hb⟩⟩
  simp only at hQ1
  rw [hQ0, hQ1, hQ2, ← hcommon u v hD]
  refine congrArg ({w | D.Adj u w ∧ D.Adj v w}.encard + ·) ?_
  have hsplit : Q = {e ∈ Q | e.1 ∈ σ.S x ∧ e.2 ∈ σ.S x} ∪
      ({e ∈ Q | e.1 ∈ σ.S x ∧ e.2 ∉ σ.S x} ∪ {e ∈ Q | e.1 ∉ σ.S x ∧ e.2 ∈ σ.S x}) := by
    ext ⟨a, b⟩
    refine ⟨fun hs => ?_, fun h => h.elim And.left fun h => h.elim And.left And.left⟩
    have hor : a ∈ σ.S x ∨ b ∈ σ.S x := by
      rcases hcases hs with hall | ⟨hv₁, -, -⟩ | ⟨hu₁, -, -⟩
      · exact .inl ((hall x).2 hu).1
      · obtain ⟨z, hvz, haz⟩ := σ.exists_mem_of_adj hs.2.1
        exact .inl (hv₁ hv hvz ▸ haz)
      · obtain ⟨z, huz, hbz⟩ := σ.exists_mem_of_adj hs.2.2.2.1.symm
        exact .inr (hu₁ hu huz ▸ hbz)
    by_cases ha : a ∈ σ.S x <;> by_cases hb : b ∈ σ.S x
    · exact .inl ⟨hs, ha, hb⟩
    · exact .inr (.inl ⟨hs, ha, hb⟩)
    · exact .inr (.inr ⟨hs, ha, hb⟩)
    · exact absurd hor (not_or.2 ⟨ha, hb⟩)
  rw [show {e : F × F | IsSquare D u v e.1 e.2} = _ from hsplit]
  rw [Set.encard_union_eq, Set.encard_union_eq]
  · rfl
  · rw [Set.disjoint_left]
    rintro e ⟨-, h₁, -⟩ ⟨-, h₂, -⟩
    exact h₂ h₁
  · rw [Set.disjoint_left]
    rintro e ⟨-, h₁, h₁'⟩ (⟨-, h₂, h₂'⟩ | ⟨-, h₂, h₂'⟩)
    exacts [h₂' h₁', h₂ h₁]

end CutRegion

end Manifold3.Pattern

end
