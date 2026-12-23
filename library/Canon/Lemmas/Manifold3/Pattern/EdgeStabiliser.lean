/-
The stabiliser of an edge of a tree of pieces.
-/
import Canon.Lemmas.GroupTheory.ConnectedActionFG
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# Stabilisers of edges

The stabiliser of an edge of a tree of pieces acts on the new faces of the edge, which form a
connected pattern, with finitely many orbits of faces and of adjacencies, and on the kept faces
touching them with finitely many orbits. So it is finitely generated as soon as the stabilisers of
the faces are.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_finite_newFaces`: the new faces of an edge up to it.
* `Manifold3.Pattern.TreeOfPieces.exists_finite_touch`: the kept faces touching them up to it.
* `Manifold3.Pattern.TreeOfPieces.fg_edgeStabiliser`: finite generation.
-/

open MulAction Set

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (e : V × V)

/-- An element carrying a new face of an edge to one of the same edge stabilises the edge. -/
theorem mem_stabilizer_edge {g : G} {n m : N} (hn : 𝒯.edge n = e) (hm : 𝒯.edge m = e)
    (h : g • n = m) : g ∈ stabilizer G e := by
  rw [mem_stabilizer_iff, ← hn, ← 𝒯.edge_smul, h, hm, hn]

/-- Choosing representatives: a finite set of the pairs meets every translate inside the edge. -/
theorem exists_finite_of_finite {α : Type} [MulAction G α] {E : Set (N × α)} (hE : E.Finite)
    (S : Set (N × α)) (hS : ∀ p ∈ S, ∃ g : G, g • p ∈ E) (hedge : ∀ p ∈ S, 𝒯.edge p.1 = e) :
    ∃ R ⊆ S, R.Finite ∧ ∀ p ∈ S, ∃ g ∈ stabilizer G e, g • p ∈ R := by
  classical
  let pick : N × α → N × α := fun q => if h : ∃ p ∈ S, ∃ g : G, g • p = q then h.choose else q
  have hpick : ∀ {p : N × α} {g : G}, p ∈ S → pick (g • p) ∈ S ∧ ∃ x : G, x • pick (g • p) = g • p := by
    intro p g hp
    have h : ∃ p' ∈ S, ∃ x : G, x • p' = g • p := ⟨p, hp, g, rfl⟩
    simp only [pick, dif_pos h]
    exact h.choose_spec
  refine ⟨S ∩ pick '' E, inter_subset_left, (hE.image _).inter_of_right _, fun p hp => ?_⟩
  obtain ⟨g, hg⟩ := hS p hp
  obtain ⟨hS', x, hx⟩ := hpick (g := g) hp
  have e' : (x⁻¹ * g) • p = pick (g • p) := by rw [mul_smul, inv_smul_eq_iff, hx]
  exact ⟨x⁻¹ * g, 𝒯.mem_stabilizer_edge e (hedge p hp) (hedge _ hS') (congrArg Prod.fst e'),
    e'.symm ▸ ⟨hS', _, hg, rfl⟩⟩

/-- **Finitely many new faces of an edge up to its stabiliser.** -/
theorem exists_finite_newFaces :
    ∃ R : Set N, R.Finite ∧ (∀ r ∈ R, 𝒯.edge r = e) ∧
      ∀ n, 𝒯.edge n = e → ∃ g ∈ stabilizer G e, g • n ∈ R := by
  obtain ⟨E, hE⟩ := 𝒯.finite_faces
  have hfin : ((fun a => (a, a)) '' {n : N | (Sum.inr n : K ⊕ N) ∈ E}).Finite :=
    (E.finite_toSet.preimage Sum.inr_injective.injOn).image _
  have h₁ : ∀ p ∈ (fun a => (a, a)) '' {n : N | 𝒯.edge n = e},
      ∃ g : G, g • p ∈ (fun a => (a, a)) '' {n : N | (Sum.inr n : K ⊕ N) ∈ E} := by
    rintro _ ⟨n, -, rfl⟩
    obtain ⟨g, hg⟩ := hE (.inr n)
    exact ⟨g, g • n, hg, rfl⟩
  have h₂ : ∀ p ∈ (fun a => (a, a)) '' {n : N | 𝒯.edge n = e}, 𝒯.edge p.1 = e := by
    rintro _ ⟨n, hn, rfl⟩
    exact hn
  obtain ⟨R, hRS, hR, hRep⟩ := 𝒯.exists_finite_of_finite e hfin _ h₁ h₂
  refine ⟨Prod.fst '' R, hR.image _, ?_, fun n hn => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨n, hn, rfl⟩ := hRS hp
    exact hn
  · obtain ⟨g, hg, hgR⟩ := hRep (n, n) ⟨n, hn, rfl⟩
    exact ⟨g, hg, _, hgR, rfl⟩

/-- **Finitely many kept faces touch an edge up to its stabiliser.** -/
theorem exists_finite_touch :
    ∃ R : Set (N × K), R.Finite ∧
      (∀ p ∈ R, 𝒯.edge p.1 = e ∧ 𝒯.D'.Adj (.inl p.2) (.inr p.1)) ∧
      ∀ k n, 𝒯.edge n = e → 𝒯.D'.Adj (.inl k) (.inr n) →
        ∃ g ∈ stabilizer G e, (g • n, g • k) ∈ R := by
  obtain ⟨E, hE⟩ := 𝒯.finite_adj
  have hfin : {p : N × K | ((Sum.inl p.2 : K ⊕ N), (Sum.inr p.1 : K ⊕ N)) ∈ E}.Finite :=
    E.finite_toSet.preimage fun p _ q _ h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.2 h.1
  obtain ⟨R, hRS, hR, hRep⟩ := 𝒯.exists_finite_of_finite e hfin
    {p | 𝒯.edge p.1 = e ∧ 𝒯.D'.Adj (.inl p.2) (.inr p.1)}
    (fun p hp => (hE _ _ hp.2).imp fun g hg => hg) (fun p hp => hp.1)
  exact ⟨R, hR, fun p hp => hRS hp, fun k n hn hk => hRep (n, k) ⟨hn, hk⟩⟩

/-- **The stabiliser of an edge is finitely generated** if the stabilisers of its faces are. -/
theorem fg_edgeStabiliser {x y : V} (hxy : 𝒯.T.Adj x y)
    (hstab : ∀ n, 𝒯.edge n = (x, y) → (stabilizer G n).FG) : (stabilizer G (x, y)).FG := by
  let H := stabilizer G (x, y)
  let X : SubMulAction H N :=
    { carrier := {n | 𝒯.edge n = (x, y)}
      smul_mem' := fun g n (hn : 𝒯.edge n = (x, y)) => by
        show 𝒯.edge ((g : G) • n) = (x, y)
        rw [𝒯.edge_smul, hn, mem_stabilizer_iff.1 g.2] }
  obtain ⟨n₀, hn₀⟩ := 𝒯.exists_edge x y hxy
  have : Nonempty X := ⟨⟨n₀, hn₀⟩⟩
  obtain ⟨R, hR, hRe, hRrep⟩ := 𝒯.exists_finite_newFaces (x, y)
  obtain ⟨E, hE⟩ := 𝒯.finite_adj
  have hpairs : {p : N × N | ((Sum.inr p.1 : K ⊕ N), (Sum.inr p.2 : K ⊕ N)) ∈ E}.Finite :=
    E.finite_toSet.preimage fun p _ q _ h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2
  obtain ⟨W, hWS, hW, hWrep⟩ := 𝒯.exists_finite_of_finite (x, y) hpairs
    {p | 𝒯.edge p.1 = (x, y) ∧ 𝒯.D'.Adj (.inr p.1) (.inr p.2)}
    (fun p hp => (hE _ _ hp.2).imp fun g hg => hg) (fun p hp => hp.1)
  refine (Group.fg_iff_subgroup_fg H).1 (MulAction.fg_of_connected (G := H) (V := X)
    (fun a b => 𝒯.D'.Adj (.inr a.1) (.inr b.1)) (fun a b => ?_) (R := Subtype.val ⁻¹' R)
    (hR.preimage Subtype.val_injective.injOn) (fun a => ?_)
    (W := Prod.map Subtype.val Subtype.val ⁻¹' W)
    (hW.preimage (Subtype.val_injective.prodMap Subtype.val_injective).injOn) (fun a b hab => ?_)
    fun r _ => ?_)
  · have hconn := (𝒯.connected_edge x y) ⟨.inr a.1, a.1, rfl, a.2⟩ ⟨.inr b.1, b.1, rfl, b.2⟩
    obtain ⟨w⟩ := hconn
    suffices h : ∀ {p q}, (SimpleGraph.induce {c | ∃ n, c = Sum.inr n ∧ 𝒯.edge n = (x, y)}
        𝒯.D').Walk p q → ∀ a b : X, p.1 = .inr a.1 → q.1 = .inr b.1 →
        Relation.ReflTransGen (fun a b : X => 𝒯.D'.Adj (.inr a.1) (.inr b.1)) a b from
      h w a b rfl rfl
    intro p q w
    induction w with
    | nil =>
      intro a b ha hb
      rw [Subtype.ext (Sum.inr_injective (ha.symm.trans hb))]
    | @cons u v _ huv _ ih =>
      intro a b ha hb
      obtain ⟨c, hc, hce⟩ := v.2
      refine Relation.ReflTransGen.head ?_ (ih ⟨c, hce⟩ b hc hb)
      have h : 𝒯.D'.Adj u.1 v.1 := huv
      rwa [ha, hc] at h
  · obtain ⟨g, hg, hgR⟩ := hRrep a.1 a.2
    exact ⟨⟨g, hg⟩⁻¹, (⟨g, hg⟩ : H) • a, hgR, inv_smul_smul _ _⟩
  · obtain ⟨g, hg, hgW⟩ := hWrep (a.1, b.1) ⟨a.2, hab⟩
    exact ⟨⟨g, hg⟩, hgW⟩
  · have hle : stabilizer G r.1 ≤ H := fun g hg => 𝒯.mem_stabilizer_edge (x, y) r.2 r.2 hg
    have e : stabilizer H r = (stabilizer G r.1).subgroupOf H := by
      ext g
      simp [Subgroup.mem_subgroupOf, Subtype.ext_iff, Subgroup.smul_def]
    rw [e, ← Group.fg_iff_subgroup_fg]
    have : Group.FG (stabilizer G r.1) := (Group.fg_iff_subgroup_fg _).2 (hstab _ r.2)
    exact Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

end Manifold3.Pattern.TreeOfPieces
