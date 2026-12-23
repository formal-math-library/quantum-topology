/-
Surfaces that are glued from discs as a list of discs and edges says.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.Joins
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ComponentSides
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamEnds

/-!
# The shape of a surface

A list of discs and edges describes how a surface is glued. The corners of the discs lie on the free
boundary, and the edges tell which of them belong to one part of it.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.HasShape`: the surface is glued as a list says.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.exists_hasShape`: gluing two surfaces.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- An open and closed set contains all points of a component or none. -/
theorem _root_.IsClopen.mem_iff_of_mk_eq {T : Type*} [TopologicalSpace T] {U : Set T}
    (hU : IsClopen U) {x y : T} (h : ConnectedComponents.mk x = .mk y) : x ∈ U ↔ y ∈ U :=
  ⟨fun hx => hU.connectedComponent_subset hx (ConnectedComponents.coe_eq_coe'.1 h.symm),
    fun hy => hU.connectedComponent_subset hy (ConnectedComponents.coe_eq_coe'.1 h)⟩

/-- Open and closed parts of two pieces that agree where the pieces overlap form an open and closed
part of the whole. -/
theorem exists_isClopen_of_isOpenEmbedding {A B Z : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Z] {f : A → Z} {g : B → Z} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hfg : ∀ z, z ∈ range f ∨ z ∈ range g) {P : Set A} {Q : Set B}
    (hP : IsClopen P) (hQ : IsClopen Q) (h : ∀ x y, f x = g y → (x ∈ P ↔ y ∈ Q)) :
    ∃ U : Set Z, IsClopen U ∧ f ⁻¹' U = P ∧ g ⁻¹' U = Q := by
  have hi : f ⁻¹' (f '' P ∪ g '' Q) = P := by
    ext x
    refine ⟨?_, fun hx => .inl ⟨x, hx, rfl⟩⟩
    rintro (⟨x', hx, e⟩ | ⟨y, hy, e⟩)
    exacts [hf.injective e ▸ hx, (h x y e.symm).2 hy]
  have hj : g ⁻¹' (f '' P ∪ g '' Q) = Q := by
    ext y
    refine ⟨?_, fun hy => .inr ⟨y, hy, rfl⟩⟩
    rintro (⟨x, hx, e⟩ | ⟨y', hy, e⟩)
    exacts [(h x y e).1 hx, hg.injective e ▸ hy]
  have hV : ∀ V : Set Z, IsOpen (f ⁻¹' V) → IsOpen (g ⁻¹' V) → IsOpen V := fun V h1 h2 => by
    have h3 : V = f '' (f ⁻¹' V) ∪ g '' (g ⁻¹' V) := by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
        eq_comm, inter_eq_left]
      exact fun x _ => hfg x
    rw [h3]
    exact (hf.isOpenMap _ h1).union (hg.isOpenMap _ h2)
  refine ⟨_, ⟨isOpen_compl_iff.1 (hV _ ?_ ?_), hV _ ?_ ?_⟩, hi, hj⟩
  · rw [preimage_compl, hi]
    exact hP.isClosed.isOpen_compl
  · rw [preimage_compl, hj]
    exact hQ.isClosed.isOpen_compl
  · rw [hi]
    exact hP.isOpen
  · rw [hj]
    exact hQ.isOpen

namespace SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {m n : ℕ}

/-- The surface `X` is glued as the list `l` says: `q a` are points of the free boundary at the
corner before the slot `a`. -/
structure HasShape (X : SurfaceFamily α β n) (l : CellList α β)
    (q : ℕ → Set ((𝓡∂ 2).boundary X.carrier)) : Prop where
  mem_slots : ∀ {a x}, x ∈ q a → a ∈ l.slots
  nonempty : ∀ a ∈ l.slots, (q a).Nonempty
  mk_eq_side : ∀ {e a}, l.HasEnd e a → ∀ x ∈ q a, ConnectedComponents.mk x = X.side e e.isRight
  mk_next_eq_side : ∀ {e a}, l.HasEnd e a → ∀ x ∈ q (l.next a),
    ConnectedComponents.mk x = X.side e e.isLeft
  mk_eq_mk : ∀ {a b}, l.Joins a b → ∀ x ∈ q a, ∀ y ∈ q (l.next b),
    ConnectedComponents.mk x = ConnectedComponents.mk y
  mem_of_mk_eq : ∀ {P : Set ℕ}, (∀ a b, l.Joins a b → (a ∈ P ↔ l.next b ∈ P)) →
    ∀ {a b x y}, x ∈ q a → y ∈ q b → ConnectedComponents.mk x = .mk y → a ∈ P → b ∈ P
  mem_connectedComponent : ∀ {a x y}, x ∈ q a → y ∈ q (l.next a) → y.1 ∈ connectedComponent x.1
  exists_isClopen : ∀ {P : Set ℕ}, (∀ a, l.next a ∈ P ↔ a ∈ P) →
    (∀ a b, l.Joins a b → (a ∈ P ↔ b ∈ P)) → ∃ U : Set X.carrier, IsClopen U ∧
      (∀ a, ∀ x ∈ q a, x.1 ∈ U ↔ a ∈ P) ∧
        ∀ x : (𝓡∂ 2).boundary X.carrier, x.1 ∈ U → ∃ a, ∃ y ∈ q a, ConnectedComponents.mk y = .mk x

namespace HasShape

variable {X : SurfaceFamily α β n} {l : CellList α β} {q : ℕ → Set ((𝓡∂ 2).boundary X.carrier)}

/-- The collar of an open boundary belongs to the component of its slot. -/
theorem collarStrip_mem_iff (h : X.HasShape l q) (hl : l.IsNodal) {U : Set X.carrier}
    (hU : IsClopen U) {P : Set ℕ} (hP : ∀ a, ∀ x ∈ q a, x.1 ∈ U ↔ a ∈ P)
    {e : Fin α.numOpen ⊕ Fin β.numOpen} {a : ℕ} (ha : l.HasEnd e a) (b : ExtendedSimplex n)
    (z : halfAnnulus) : (X.collarStrip b e).toFun z ∈ U ↔ a ∈ P := by
  obtain ⟨x, hx⟩ := h.nonempty a (ha.mem_slots hl)
  obtain ⟨w, y, hy, -, hm⟩ := X.exists_mk_eq_side b e e.isRight
  rw [← hP a x hx]
  refine .trans ?_ ((hU.preimage continuous_subtype_val).mem_iff_of_mk_eq
    (hm.trans (h.mk_eq_side ha x hx).symm))
  rw [mem_preimage, ← hy]
  exact hU.mem_iff_of_mk_eq
    (ConnectedComponents.coe_eq_coe'.2 (X.collarStrip_mem_connectedComponent b e w z))

/-- The shape does not depend on the parameter. -/
theorem comap (h : X.HasShape l q) (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).HasShape l q where
  mem_slots := h.mem_slots
  nonempty := h.nonempty
  mk_eq_side ha x hx := (h.mk_eq_side ha x hx).trans (congrFun (X.side_comap θ _) _).symm
  mk_next_eq_side ha x hx := (h.mk_next_eq_side ha x hx).trans (congrFun (X.side_comap θ _) _).symm
  mk_eq_mk := h.mk_eq_mk
  mem_of_mk_eq := h.mem_of_mk_eq
  mem_connectedComponent := h.mem_connectedComponent
  exists_isClopen := h.exists_isClopen

end HasShape

/-- The two sides of an open boundary lie in one component. -/
theorem mem_connectedComponent_of_mk_eq_side {X : SurfaceFamily α β n} (b : ExtendedSimplex n)
    {e : Fin α.numOpen ⊕ Fin β.numOpen} {s : Bool} {x : (𝓡∂ 2).boundary X.carrier}
    (hx : ConnectedComponents.mk x = X.side e s) (z : halfAnnulus) :
    x.1 ∈ connectedComponent ((X.collarStrip b e).toFun z) := by
  obtain ⟨w, y, hy, -, hm⟩ := X.exists_mk_eq_side b e s
  have h := continuous_subtype_val.image_connectedComponent_subset y
    ⟨x, ConnectedComponents.coe_eq_coe'.1 (hx.trans hm.symm), rfl⟩
  rwa [← hy, ← connectedComponent_eq (X.collarStrip_mem_connectedComponent b e z w)] at h

/-- **A union of discs** has the shape of a list of discs with the same order of the open
boundaries. -/
theorem exists_hasShape_of_isDiscs {X : SurfaceFamily α β n} {l : CellList α β} {s : Multiset L}
    (hl : l.IsDiscs X.next.symm s)
    (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)) : ∃ q, X.HasShape l q := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X.carrier
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hj a a' : ¬ l.Joins a a' := fun h => h.elim (hl.edge_notMem a a') (hl.edge_notMem a' a)
  have hn {e a e'} (h : l.HasEnd e a) (h' : l.HasEnd e' (l.next a)) : X.next e' = e := by
    obtain ⟨a', ha'⟩ := hl.isNodal.exists_hasEnd (X.next.symm e)
    rw [hl.next_eq e a a' h ha'] at h'
    rw [← ha'.eq h' hl.isNodal, Equiv.apply_symm_apply]
  have hs : ∀ {e a x}, l.HasEnd e a → (∃ e', l.HasEnd e' a ∧ ConnectedComponents.mk x =
      X.side e' e'.isRight) → ConnectedComponents.mk x = X.side e e.isRight := by
    rintro e a x h ⟨e', h', hx⟩
    rwa [h.eq h' hl.isNodal]
  refine ⟨fun a => {x | ∃ e, l.HasEnd e a ∧ .mk x = X.side e e.isRight},
    fun ⟨_, ha, _⟩ => ha.mem_slots hl.isNodal, ?_, fun ha x hx => hs ha hx, ?_,
      fun h => (hj _ _ h).elim, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he⟩ :=
      (hl.isNodal.exists_hasEnd_or_joins X.numClosed_in ha).resolve_right fun ⟨_, h⟩ => hj _ _ h
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (X.side e e.isRight)
    exact ⟨x, e, he, hx⟩
  · rintro e a ha x ⟨e', ha', hx⟩
    rw [hx, ← hn ha ha', side_next]
  · rintro P - a a' x y ⟨e, ha, hx⟩ ⟨e', ha', hy⟩ hxy h
    have : e = e' := X.next.injective (next_eq_iff.2
      (hx.symm.trans (hxy.trans (hy.trans (X.side_next e').symm))))
    subst this
    rwa [hl.hasEnd_inj ha' ha]
  · rintro a x y ⟨e, ha, hx⟩ ⟨e', ha', hy⟩
    rw [← side_next, hn ha ha'] at hy
    have h1 := mem_connectedComponent_of_mk_eq_side b hx (middlePoint 0)
    rw [← connectedComponent_eq h1]
    exact mem_connectedComponent_of_mk_eq_side b hy (middlePoint 0)
  · rintro P hP -
    let T : Set (Fin α.numOpen ⊕ Fin β.numOpen) := {e | ∃ a ∈ P, l.HasEnd e a}
    have hT : ∀ {e e'}, X.next.SameCycle e e' → e ∈ T → e' ∈ T := by
      rintro e _ h he
      obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
      clear h
      induction k with
      | zero => exact he
      | succ k ih =>
        obtain ⟨a, ha, ha'⟩ := ih
        obtain ⟨a', h'⟩ := hl.isNodal.exists_hasEnd ((X.next ^ (k + 1)) e)
        refine ⟨a', (hP a').1 ?_, h'⟩
        rwa [hl.next_eq _ a' a h'
          (by rwa [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply])]
    refine ⟨⋃ e ∈ T, connectedComponent ((X.collarStrip b e).toFun (middlePoint 0)),
      T.toFinite.isClopen_biUnion fun _ _ => isClopen_connectedComponent, ?_, ?_⟩
    · rintro a x ⟨e, ha, hx⟩
      have h1 := mem_connectedComponent_of_mk_eq_side b hx (middlePoint 0)
      rw [mem_iUnion₂]
      refine ⟨fun ⟨e', he', h2⟩ => ?_, fun h => ⟨e, ⟨a, h, ha⟩, h1⟩⟩
      obtain ⟨a', h3, h4⟩ := hT (sameCycle_next_of_mem (hX _)
        (connectedComponent_eq h2 ▸ connectedComponent_eq h1 ▸ mem_connectedComponent)) he'
      rwa [hl.hasEnd_inj ha h4]
    · intro x hx
      obtain ⟨e, he, h1⟩ := mem_iUnion₂.1 hx
      obtain ⟨k, -, hk⟩ :=
        exists_side_eq_mk (hX x.1) (connectedComponent_eq h1 ▸ mem_connectedComponent)
      obtain ⟨a, ha⟩ := hl.isNodal.exists_hasEnd k
      exact ⟨a, x, ⟨k, ha, hk.symm⟩, rfl⟩

section Composite

variable {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}
  {l : CellList α γ} {r : CellList γ β} {q : ℕ → Set ((𝓡∂ 2).boundary B.carrier)}
  {q' : ℕ → Set ((𝓡∂ 2).boundary D.carrier)}

/-- **Gluing two surfaces** glues their lists. -/
theorem IsComposite.exists_hasShape (h : IsComposite B D Z i j) (hB : B.HasShape l q)
    (hD : D.HasShape r q') (hl : l.IsNodal) (hr : r.IsNodal) :
    ∃ q'', Z.HasShape (CellList.openGlue l r) q'' := by
  have hγ := B.numClosed_out
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily
  have hj := h.right.isEmbeddingFamily
  have hs k s : hi.mapParts (B.side (.inr k) s) = hj.mapParts (D.side (.inl k) s) :=
    mapParts_side_eq hi hj (fun b z => (h.eq_iff b _ _).2 ⟨k, z, rfl, rfl⟩) s
  let p : ℕ → Set ((𝓡∂ 2).boundary Z.carrier) := fun u =>
    {z | (∃ a, ∃ x ∈ q a, u = 2 * a ∧ i b x = z) ∨ ∃ a, ∃ x ∈ q' a, u = 2 * a + 1 ∧ j b x = z}
  have hp : ∀ {a z}, z ∈ p (2 * a) → ∃ x ∈ q a, i b x = z := by
    rintro a z (⟨a', x, hx, e, h⟩ | ⟨a', x, hx, e, h⟩)
    · obtain rfl : a = a' := by omega
      exact ⟨x, hx, h⟩
    · omega
  have hp' : ∀ {a z}, z ∈ p (2 * a + 1) → ∃ x ∈ q' a, j b x = z := by
    rintro a z (⟨a', x, hx, e, h⟩ | ⟨a', x, hx, e, h⟩)
    · omega
    · obtain rfl : a = a' := by omega
      exact ⟨x, hx, h⟩
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u z hz
    rw [CellList.slots_openGlue hγ, List.mem_append, List.mem_map, List.mem_map]
    obtain ⟨a, x, hx, rfl, -⟩ | ⟨a, x, hx, rfl, -⟩ := hz
    exacts [.inr ⟨a, hB.mem_slots hx, rfl⟩, .inl ⟨a, hD.mem_slots hx, rfl⟩]
  · intro u hu
    rw [CellList.slots_openGlue hγ, List.mem_append, List.mem_map, List.mem_map] at hu
    obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hu
    · obtain ⟨x, hx⟩ := hD.nonempty a ha
      exact ⟨⟨j b x, (hj.mem_boundary_iff b).2 x.2⟩, .inr ⟨a, x, hx, rfl, rfl⟩⟩
    · obtain ⟨x, hx⟩ := hB.nonempty a ha
      exact ⟨⟨i b x, (hi.mem_boundary_iff b).2 x.2⟩, .inl ⟨a, x, hx, rfl, rfl⟩⟩
  · rintro e u hu z hz
    obtain ⟨o, a, rfl, ha, rfl⟩ | ⟨o, a, rfl, ha, rfl⟩ := hu.of_openGlue
    · obtain ⟨x, hx, e⟩ := hp hz
      rw [← hi.mapParts_mk b e, hB.mk_eq_side ha x hx]
      exact mapParts_side (e := .inl o) (e' := .inl o) hi (h.incoming o) _
    · obtain ⟨x, hx, e⟩ := hp' hz
      rw [← hj.mapParts_mk b e, hD.mk_eq_side ha x hx]
      exact mapParts_side (e := .inr o) (e' := .inr o) hj (h.outgoing o) _
  · rintro e u hu z hz
    obtain ⟨o, a, rfl, ha, rfl⟩ | ⟨o, a, rfl, ha, rfl⟩ := hu.of_openGlue
    · rw [CellList.next_openGlue_even hγ] at hz
      obtain ⟨x, hx, e⟩ := hp hz
      rw [← hi.mapParts_mk b e, hB.mk_next_eq_side ha x hx]
      exact mapParts_side (e := .inl o) (e' := .inl o) hi (h.incoming o) _
    · rw [CellList.next_openGlue_odd hγ] at hz
      obtain ⟨x, hx, e⟩ := hp' hz
      rw [← hj.mapParts_mk b e, hD.mk_next_eq_side ha x hx]
      exact mapParts_side (e := .inr o) (e' := .inr o) hj (h.outgoing o) _
  · intro u v huv z hz w hw
    obtain ⟨a, a', ha, rfl, rfl⟩ | ⟨a, a', ha, rfl, rfl⟩ |
      ⟨k, a, a', ha, ha', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (CellList.joins_openGlue_iff hr).1 huv
    · rw [CellList.next_openGlue_even hγ] at hw
      obtain ⟨x, hx, e⟩ := hp hz
      obtain ⟨y, hy, e'⟩ := hp hw
      rw [← hi.mapParts_mk b e, ← hi.mapParts_mk b e', hB.mk_eq_mk ha x hx y hy]
    · rw [CellList.next_openGlue_odd hγ] at hw
      obtain ⟨x, hx, e⟩ := hp' hz
      obtain ⟨y, hy, e'⟩ := hp' hw
      rw [← hj.mapParts_mk b e, ← hj.mapParts_mk b e', hD.mk_eq_mk ha x hx y hy]
    · rw [CellList.next_openGlue_odd hγ] at hw
      obtain ⟨x, hx, e⟩ := hp hz
      obtain ⟨y, hy, e'⟩ := hp' hw
      rw [← hi.mapParts_mk b e, ← hj.mapParts_mk b e', hB.mk_eq_side ha x hx,
        hD.mk_next_eq_side ha' y hy]
      exact hs k true
    · rw [CellList.next_openGlue_even hγ] at hw
      obtain ⟨x, hx, e⟩ := hp' hz
      obtain ⟨y, hy, e'⟩ := hp hw
      rw [← hj.mapParts_mk b e, ← hi.mapParts_mk b e', hB.mk_next_eq_side ha y hy,
        hD.mk_eq_side ha' x hx]
      exact (hs k false).symm
  · intro P hP u v z w hz hw hzw hu
    have hP1 : ∀ a b, l.Joins a b → (2 * a ∈ P ↔ 2 * l.next b ∈ P) := fun a b hab => by
      rw [← CellList.next_openGlue_even (r := r) hγ]
      exact hP _ _ ((CellList.joins_openGlue_iff hr).2 (.inl ⟨a, b, hab, rfl, rfl⟩))
    have hP2 : ∀ a b, r.Joins a b → (2 * a + 1 ∈ P ↔ 2 * r.next b + 1 ∈ P) := fun a b hab => by
      rw [← CellList.next_openGlue_odd (l := l) hγ]
      exact hP _ _ ((CellList.joins_openGlue_iff hr).2 (.inr (.inl ⟨a, b, hab, rfl, rfl⟩)))
    let P₁ : Set (ConnectedComponents ((𝓡∂ 2).boundary B.carrier)) :=
      {c | ∃ a, ∃ x ∈ q a, 2 * a ∈ P ∧ .mk x = c}
    let P₂ : Set (ConnectedComponents ((𝓡∂ 2).boundary D.carrier)) :=
      {c | ∃ a, ∃ x ∈ q' a, 2 * a + 1 ∈ P ∧ .mk x = c}
    have h1 : ∀ {a x}, x ∈ q a → (.mk x ∈ P₁ ↔ 2 * a ∈ P) := fun {a x} hx =>
      ⟨fun ⟨a', x', hx', h', e⟩ => hB.mem_of_mk_eq (P := {a | 2 * a ∈ P}) hP1 hx' hx e h',
        fun h => ⟨a, x, hx, h, rfl⟩⟩
    have h2 : ∀ {a x}, x ∈ q' a → (.mk x ∈ P₂ ↔ 2 * a + 1 ∈ P) := fun {a x} hx =>
      ⟨fun ⟨a', x', hx', h', e⟩ => hD.mem_of_mk_eq (P := {a | 2 * a + 1 ∈ P}) hP2 hx' hx e h',
        fun h => ⟨a, x, hx, h, rfl⟩⟩
    have key := fun {c c'} => h.mem_of_mapParts_eq (P := P₁) (Q := P₂) (c := c) (c' := c')
      fun k s => by
        obtain ⟨a, ha⟩ := hl.exists_hasEnd (.inr k)
        obtain ⟨a', ha'⟩ := hr.exists_hasEnd (.inl k)
        cases s
        · obtain ⟨x, hx⟩ := hB.nonempty _ (hl.next_mem_slots (ha.mem_slots hl))
          obtain ⟨y, hy⟩ := hD.nonempty _ (ha'.mem_slots hr)
          have e := hB.mk_next_eq_side ha x hx
          have e' := hD.mk_eq_side ha' y hy
          rw [Sum.isLeft_inr] at e
          rw [Sum.isRight_inl] at e'
          rw [← e, ← e', h1 hx, h2 hy, ← CellList.next_openGlue_even (r := r) hγ]
          exact (hP _ _ ((CellList.joins_openGlue_iff hr).2
            (.inr (.inr ⟨k, a, a', ha, ha', .inr ⟨rfl, rfl⟩⟩)))).symm
        · obtain ⟨x, hx⟩ := hB.nonempty _ (ha.mem_slots hl)
          obtain ⟨y, hy⟩ := hD.nonempty _ (hr.next_mem_slots (ha'.mem_slots hr))
          have e := hB.mk_eq_side ha x hx
          have e' := hD.mk_next_eq_side ha' y hy
          rw [Sum.isRight_inr] at e
          rw [Sum.isLeft_inl] at e'
          rw [← e, ← e', h1 hx, h2 hy, ← CellList.next_openGlue_odd (l := l) hγ]
          exact hP _ _ ((CellList.joins_openGlue_iff hr).2
            (.inr (.inr ⟨k, a, a', ha, ha', .inl ⟨rfl, rfl⟩⟩)))
    obtain ⟨a, x, hx, rfl, e⟩ | ⟨a, x, hx, rfl, e⟩ := hz <;>
      obtain ⟨a', y, hy, rfl, e'⟩ | ⟨a', y, hy, rfl, e'⟩ := hw
    · have := key (c := .inl (.mk x)) (c' := .inl (.mk y))
        ((hi.mapParts_mk b e').trans (hzw.symm.trans (hi.mapParts_mk b e).symm))
          (.inl ⟨_, (h1 hx).2 hu, rfl⟩)
      simpa [h1 hy] using this
    · have := key (c := .inl (.mk x)) (c' := .inr (.mk y))
        ((hj.mapParts_mk b e').trans (hzw.symm.trans (hi.mapParts_mk b e).symm))
          (.inl ⟨_, (h1 hx).2 hu, rfl⟩)
      simpa [h2 hy] using this
    · have := key (c := .inr (.mk x)) (c' := .inl (.mk y))
        ((hi.mapParts_mk b e').trans (hzw.symm.trans (hj.mapParts_mk b e).symm))
          (.inr ⟨_, (h2 hx).2 hu, rfl⟩)
      simpa [h1 hy] using this
    · have := key (c := .inr (.mk x)) (c' := .inr (.mk y))
        ((hj.mapParts_mk b e').trans (hzw.symm.trans (hj.mapParts_mk b e).symm))
          (.inr ⟨_, (h2 hx).2 hu, rfl⟩)
      simpa [h2 hy] using this
  · intro u z w hz hw
    obtain ⟨a, x, hx, rfl, e⟩ | ⟨a, x, hx, rfl, e⟩ := hz
    · rw [CellList.next_openGlue_even hγ] at hw
      obtain ⟨y, hy, e'⟩ := hp hw
      rw [← e, ← e']
      exact (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset _
        ⟨_, hB.mem_connectedComponent hx hy, rfl⟩
    · rw [CellList.next_openGlue_odd hγ] at hw
      obtain ⟨y, hy, e'⟩ := hp' hw
      rw [← e, ← e']
      exact (hj.isOpenEmbedding b).continuous.image_connectedComponent_subset _
        ⟨_, hD.mem_connectedComponent hx hy, rfl⟩
  · intro P hP hP'
    obtain ⟨U₁, hU₁, h1, h1'⟩ := hB.exists_isClopen (P := {a | 2 * a ∈ P})
      (fun a => by
        have := hP (2 * a)
        rwa [CellList.next_openGlue_even hγ] at this)
      fun a b hab => hP' _ _ ((CellList.joins_openGlue_iff hr).2 (.inl ⟨a, b, hab, rfl, rfl⟩))
    obtain ⟨U₂, hU₂, h2, h2'⟩ := hD.exists_isClopen (P := {a | 2 * a + 1 ∈ P})
      (fun a => by
        have := hP (2 * a + 1)
        rwa [CellList.next_openGlue_odd hγ] at this)
      fun a b hab =>
        hP' _ _ ((CellList.joins_openGlue_iff hr).2 (.inr (.inl ⟨a, b, hab, rfl, rfl⟩)))
    obtain ⟨U, hU, hUi, hUj⟩ := exists_isClopen_of_isOpenEmbedding (hi.isOpenEmbedding b)
      (hj.isOpenEmbedding b) (h.mem_range b) hU₁ hU₂ fun x y hxy => by
        obtain ⟨k, z, rfl, rfl⟩ := (h.eq_iff b x y).1 hxy
        obtain ⟨a, ha⟩ := hl.exists_hasEnd (.inr k)
        obtain ⟨a', ha'⟩ := hr.exists_hasEnd (.inl k)
        exact (hB.collarStrip_mem_iff hl hU₁ h1 ha b z).trans
          ((hP' _ _ ((CellList.joins_openGlue_iff hr).2
            (.inr (.inr ⟨k, a, a', ha, ha', .inl ⟨rfl, rfl⟩⟩)))).trans
              (hD.collarStrip_mem_iff hr hU₂ h2 ha' b z).symm)
    refine ⟨U, hU, fun u z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨a, x, hx, rfl, e⟩ | ⟨a, x, hx, rfl, e⟩ := hz
      · rw [← e, ← mem_preimage, hUi]
        exact h1 a x hx
      · rw [← e, ← mem_preimage, hUj]
        exact h2 a x hx
    · obtain ⟨x, e⟩ | ⟨x, e⟩ := h.mem_range b z
      · have hx : x ∈ (𝓡∂ 2).boundary B.carrier := (hi.mem_boundary_iff b).1 (e ▸ z.2)
        rw [← e, ← mem_preimage, hUi] at hz
        obtain ⟨a, y, hy, h3⟩ := h1' ⟨x, hx⟩ hz
        exact ⟨2 * a, ⟨i b y, (hi.mem_boundary_iff b).2 y.2⟩, .inl ⟨a, y, hy, rfl, rfl⟩,
          (hi.mapParts_mk b rfl).symm.trans ((congrArg _ h3).trans (hi.mapParts_mk b e))⟩
      · have hx : x ∈ (𝓡∂ 2).boundary D.carrier := (hj.mem_boundary_iff b).1 (e ▸ z.2)
        rw [← e, ← mem_preimage, hUj] at hz
        obtain ⟨a, y, hy, h3⟩ := h2' ⟨x, hx⟩ hz
        exact ⟨2 * a + 1, ⟨j b y, (hj.mem_boundary_iff b).2 y.2⟩, .inr ⟨a, y, hy, rfl, rfl⟩,
          (hj.mapParts_mk b rfl).symm.trans ((congrArg _ h3).trans (hj.mapParts_mk b e))⟩

end Composite

end SurfaceFamily

end StatementNotions.OpenModuli
