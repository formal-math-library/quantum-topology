/-
Surface patterns of the children of a tree of pieces.
-/
import Canon.Lemmas.Manifold3.Pattern.IdealCells
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# Surface patterns of children

The faces of a child are closed under adjacency, so the conditions on the cells of all faces of
the tree of pieces pass to each child, and finitely many orbits of the group give finitely many
orbits of the stabiliser of a vertex.

## Main results

* `Manifold3.Pattern.TreeOfPieces.isSurfacePattern_child`: the children are surface patterns.
-/

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType} (𝒯 : TreeOfPieces G D σ V K N)

/-- The vertex of a child face moves with it. -/
theorem vertexOf_map (g : G) (a : K ⊕ N) :
    𝒯.vertexOf (Sum.map (g • ·) (g • ·) a) = g • 𝒯.vertexOf a := by
  rcases a with k | n
  · exact 𝒯.kv_smul g k
  · exact congrArg Prod.fst (𝒯.edge_smul g n)

/-- From finitely many orbits of child faces, finitely many of those at one vertex up to its
stabiliser. -/
theorem exists_finset_stabilizer {α : Type} [DecidableEq α] (x : V) (act : G → α → α)
    (act_mul : ∀ g h a, act (g * h) a = act g (act h a)) (at' : α → V)
    (hat : ∀ g a, at' (act g a) = g • at' a) {P : α → Prop} {E : Finset α}
    (hE : ∀ a, P a → ∃ g, act g a ∈ E) :
    ∃ E' : Finset α, (∀ a ∈ E', at' a = x) ∧
      ∀ a, P a → at' a = x → ∃ g : MulAction.stabilizer G x, act (g : G) a ∈ E' := by
  classical
  let back : α → α := fun e =>
    if h : ∃ γ : G, γ • at' e = x then act h.choose e else e
  refine ⟨(E.image back).filter fun a => at' a = x, fun a ha => (Finset.mem_filter.1 ha).2,
    fun a hP hax => ?_⟩
  obtain ⟨g, hg⟩ := hE a hP
  have h : ∃ γ : G, γ • at' (act g a) = x :=
    ⟨g⁻¹, by rw [hat, inv_smul_smul, hax]⟩
  have hstab : h.choose * g ∈ MulAction.stabilizer G x := by
    show (h.choose * g) • x = x
    exact ((congrArg ((h.choose * g) • ·) hax.symm).trans (mul_smul _ _ _)).trans
      ((congrArg (h.choose • ·) (hat g a).symm).trans h.choose_spec)
  refine ⟨⟨h.choose * g, hstab⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hg, ?_⟩, ?_⟩⟩
  · simp only [back, dif_pos h, act_mul]
  · rw [hat, hax]
    exact hstab

/-- Finitely many pairs of adjacent faces of a child up to the stabiliser of its vertex. -/
theorem finite_adj_child (x : V) :
    ∃ E : Finset (𝒯.Child x × 𝒯.Child x), ∀ u v, (𝒯.childGraph x).Adj u v →
      ∃ g : MulAction.stabilizer G x, (g • u, g • v) ∈ E := by
  classical
  have act_mul : ∀ (g h : G) (a : K ⊕ N), Sum.map ((g * h) • ·) ((g * h) • ·) a =
      Sum.map (g • ·) (g • ·) (Sum.map (h • ·) (h • ·) a) := fun g h a => by
    rcases a with k | n <;> simp [mul_smul]
  obtain ⟨E, hE⟩ := 𝒯.finite_adj
  obtain ⟨E', -, hE'⟩ := exists_finset_stabilizer x
    (fun g (e : (K ⊕ N) × (K ⊕ N)) =>
      (Sum.map (g • ·) (g • ·) e.1, Sum.map (g • ·) (g • ·) e.2))
    (fun g h e => Prod.ext (act_mul g h e.1) (act_mul g h e.2)) (fun e => 𝒯.vertexOf e.1)
    (fun g e => 𝒯.vertexOf_map g e.1) (P := fun e => 𝒯.D'.Adj e.1 e.2) fun e he =>
      hE e.1 e.2 he
  refine ⟨E'.preimage (Prod.map Subtype.val Subtype.val)
    (Subtype.val_injective.prodMap Subtype.val_injective).injOn, fun u v huv => ?_⟩
  obtain ⟨g, hg⟩ := hE' (u.1, v.1) huv u.2
  exact ⟨g, Finset.mem_preimage.2 hg⟩

/-- **The children are surface patterns**, if the cells of all child faces make surfaces. -/
theorem isSurfacePattern_child (hclique : 𝒯.D'.CliqueFree 4)
    (htwo : ∀ a b, 𝒯.D'.Adj a b →
      {w | 𝒯.D'.Adj a w ∧ 𝒯.D'.Adj b w}.encard +
        {e : (K ⊕ N) × (K ⊕ N) | IsSquare 𝒯.D' a b e.1 e.2}.encard = 2)
    (heq : ∀ a b c d, IsSquare 𝒯.D' a b c d → ∀ w, 𝒯.D'.Adj a w → 𝒯.D'.Adj c w →
      w = b ∨ w = d)
    (hlink : ∀ u a b, 𝒯.D'.Adj u a → 𝒯.D'.Adj u b →
      Relation.ReflTransGen (IsCorner 𝒯.D' u) a b)
    (x : V) : IsSurfacePattern (MulAction.stabilizer G x) (𝒯.childGraph x) := by
  classical
  let C := 𝒯.Child x
  have lift : ∀ {u : C} {w : K ⊕ N}, 𝒯.D'.Adj u.1 w → 𝒯.vertexOf w = x :=
    fun {u _} h => (𝒯.adj'_vertex h).symm.trans u.2
  have square : ∀ {a b c d : C}, IsSquare (𝒯.childGraph x) a b c d ↔
      IsSquare 𝒯.D' a.1 b.1 c.1 d.1 := fun {a b c d} => by
    have hne : ∀ {p q : C}, p ≠ q ↔ p.1 ≠ q.1 :=
      fun {p q} => not_congr ⟨congrArg Subtype.val, Subtype.ext⟩
    simp only [IsSquare, hne]
    exact Iff.rfl
  have act_mul : ∀ (g h : G) (a : K ⊕ N), Sum.map ((g * h) • ·) ((g * h) • ·) a =
      Sum.map (g • ·) (g • ·) (Sum.map (h • ·) (h • ·) a) := fun g h a => by
    rcases a with k | n <;> simp [mul_smul]
  refine ⟨𝒯.isInvariant_childGraph x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := 𝒯.finite_faces
    obtain ⟨E', -, hE'⟩ := exists_finset_stabilizer x (fun g => Sum.map (g • ·) (g • ·)) act_mul
      𝒯.vertexOf 𝒯.vertexOf_map (P := fun _ => True) fun a _ => hE a
    refine ⟨E'.preimage Subtype.val Subtype.val_injective.injOn, fun u => ?_⟩
    obtain ⟨g, hg⟩ := hE' u.1 trivial u.2
    exact ⟨g, Finset.mem_preimage.2 hg⟩
  · exact 𝒯.finite_adj_child x
  · obtain ⟨n, c, hc, hc'⟩ := 𝒯.exists_colouring
    exact ⟨n, fun u => c u.1, fun u v h => hc _ _ h, fun g u => hc' (g : G) u.1⟩
  · intro s hs
    refine hclique (s.map ⟨fun a : C => a.1, fun _ _ => Subtype.ext⟩) ⟨?_,
      (Finset.card_map _).trans hs.2⟩
    intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hq
    intro hne
    exact hs.1 ha hb fun e => hne (congrArg _ e)
  · intro u v huv
    rw [← htwo u.1 v.1 huv]
    congr 1
    · rw [← Function.Injective.encard_image (f := fun a : 𝒯.Child x => a.1)
        (fun _ _ => Subtype.ext) {w | (𝒯.childGraph x).Adj u w ∧ (𝒯.childGraph x).Adj v w}]
      congr 1
      ext w
      exact ⟨fun ⟨w', hw', e⟩ => e ▸ hw', fun hw => ⟨⟨w, lift hw.1⟩, hw, rfl⟩⟩
    · rw [← Function.Injective.encard_image
        (f := fun e : 𝒯.Child x × 𝒯.Child x => (e.1.1, e.2.1)) (fun _ _ h => Prod.ext
          (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
        {e | IsSquare (𝒯.childGraph x) u v e.1 e.2}]
      congr 1
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        exact square.1 he'
      · intro he
        exact ⟨(⟨e.1, lift he.2.1⟩, ⟨e.2, lift he.2.2.2.1.symm⟩), square.2 he, rfl⟩
  · intro a b c d h w ha hc
    exact (heq _ _ _ _ (square.1 h) w.1 ha hc).imp Subtype.ext Subtype.ext
  · intro u a b ha hb
    have corner : ∀ {a b : C}, IsCorner 𝒯.D' u.1 a.1 b.1 → IsCorner (𝒯.childGraph x) u a b := by
      rintro a b ⟨h₁, h₂, h₃ | ⟨c, hc⟩⟩
      · exact ⟨h₁, h₂, .inl h₃⟩
      · exact ⟨h₁, h₂, .inr ⟨⟨c, lift hc.2.2.1⟩, square.2 hc⟩⟩
    suffices ∀ w, Relation.ReflTransGen (IsCorner 𝒯.D' u.1) a.1 w → ∀ hw : 𝒯.vertexOf w = x,
        Relation.ReflTransGen (IsCorner (𝒯.childGraph x) u) a ⟨w, hw⟩ from
      this b.1 (hlink _ _ _ ha hb) b.2
    intro w h
    induction h with
    | refl => exact fun _ => .refl
    | tail _ h' ih => exact fun hw => (ih (lift h'.1)).tail (corner (b := ⟨_, hw⟩) h')

end Manifold3.Pattern.TreeOfPieces

end
