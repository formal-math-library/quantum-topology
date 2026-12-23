import Canon.CombinatorialMap.Basic
import Canon.Combinatorics.VertexOrientedTrivalentVertex
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Combinatorial maps and graphs of edge-ends

The darts of a combinatorial map are the edge-ends of its graph, and its rotation orders the
edge-ends at each vertex cyclically. Nothing else is in a combinatorial map: a graph of edge-ends
and a cyclic order at each of its vertices are the graph and the rotation of a combinatorial map,
which is determined up to the names of its edges and faces. So the finite graphs of edge-ends
without isolated vertices are the graphs of combinatorial maps, and a graph with an orientation at
each vertex, all of degree three, is a trivalent combinatorial map.
-/

universe u v

namespace SharedLemmasB

open Equiv.Perm (SameCycle)

section Map

variable {D V E F : Type*} [Finite D]

/-- The graph of a combinatorial map, presented by its edge-ends: they are the darts of the map,
at the same vertices and in the same pairs. -/
def mapGraph (M : CombinatorialMapB D V E F) : EdgeEndGraph V D where
  vert := M.vert
  flip := M.flip
  flip_flip := M.flip_flip
  flip_ne := M.flip_ne

/-- The rotation of a combinatorial map keeps the vertex of a dart. -/
theorem vert_rot (M : CombinatorialMapB D V E F) (d : D) : M.vert (M.rot d) = M.vert d :=
  ((M.vert_eq_iff d (M.rot d)).2 ⟨1, by simp⟩).symm

/-- A vertex of degree three in the graph of a combinatorial map is oriented by the rotation of
the map: each of the three darts is followed by the next dart of the map. -/
def mapCorner (M : CombinatorialMapB D V E F) (v : V) (hv : Nat.card ((mapGraph M).EndsAt v) = 3) :
    (mapGraph M).VertexOrientedTrivalentVertex where
  vertex := v
  card_endsAt := hv
  next := M.rot.subtypePerm fun d => by
    change M.vert (M.rot d) = v ↔ M.vert d = v
    rw [vert_rot]
  next_ne := by
    rintro ⟨d, hd⟩ h
    have hfix : M.rot d = d := congrArg Subtype.val h
    have hall : ∀ e : (mapGraph M).EndsAt v, e = ⟨d, hd⟩ := by
      rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ := (M.vert_eq_iff d e).1 (hd.trans he.symm)
      refine Subtype.ext (hi.symm.trans ?_)
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix i
    have : Subsingleton ((mapGraph M).EndsAt v) := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have : Finite ((mapGraph M).EndsAt v) := Subtype.finite
    have h1 : Nat.card ((mapGraph M).EndsAt v) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 inferInstance
    omega

/-- Two surjections that identify the same points differ by a bijection of their targets. -/
theorem exists_equiv_of_fibres {D E E' : Type*} {p : D → E} {p' : D → E'}
    (hp : Function.Surjective p) (hp' : Function.Surjective p')
    (h : ∀ d d', p d = p d' ↔ p' d = p' d') : ∃ e : E ≃ E', ∀ d, e (p d) = p' d := by
  have hval : ∀ d, p' (Function.surjInv hp (p d)) = p' d := fun d =>
    (h _ _).1 (Function.surjInv_eq hp (p d))
  refine ⟨Equiv.ofBijective (fun x => p' (Function.surjInv hp x)) ⟨fun x y hxy => ?_, fun y => ?_⟩,
    hval⟩
  · have := (h _ _).2 hxy
    rwa [Function.surjInv_eq hp, Function.surjInv_eq hp] at this
  · obtain ⟨d, rfl⟩ := hp' y
    exact ⟨p d, hval d⟩

/-- Two combinatorial maps with the same graph and the same rotation differ by the names of their
edges and faces. -/
theorem exists_equiv_of_mapGraph_eq {E' F' : Type*} {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D V E' F'} (hG : mapGraph M = mapGraph M') (hr : M.rot = M'.rot) :
    ∃ (e : E ≃ E') (f : F ≃ F'), (∀ d, e (M.edge d) = M'.edge d) ∧
      ∀ d, f (M.face d) = M'.face d := by
  have hflip : M.flip = M'.flip := Equiv.ext fun d =>
    congrFun (congrArg EdgeEndGraph.flip hG) d
  obtain ⟨e, he⟩ := exists_equiv_of_fibres M.edge_surjective M'.edge_surjective fun d d' => by
    rw [M.edge_eq_iff, M'.edge_eq_iff, hflip]
  obtain ⟨f, hf⟩ := exists_equiv_of_fibres M.face_surjective M'.face_surjective fun d d' => by
    rw [M.face_eq_iff, M'.face_eq_iff, hflip, hr]
  exact ⟨e, f, he, hf⟩

end Map

section Graph

variable {V : Type v} {D : Type u} {G : EdgeEndGraph V D}

/-- A permutation of the edge-ends of a graph whose cycles are the sets of edge-ends at the
vertices, none of them empty, is the rotation of a combinatorial map with this graph. -/
theorem exists_mapGraph_eq_of_sameCycle [Finite D] (hG : Function.Surjective G.vert)
    {r : Equiv.Perm D} (hr : ∀ d d', G.vert d = G.vert d' ↔ r.SameCycle d d') :
    ∃ (E F : Type u) (M : CombinatorialMapB D V E F), mapGraph M = G ∧ M.rot = r := by
  let t : Equiv.Perm D := ⟨G.flip, G.flip, G.flip_flip, G.flip_flip⟩
  have hpair : ∀ d d', ({d, G.flip d} : Set D) = {d', G.flip d'} ↔ d' = d ∨ d' = G.flip d := by
    refine fun d d' => ⟨fun h => ?_, ?_⟩
    · have : d' ∈ ({d, G.flip d} : Set D) := h ▸ Set.mem_insert d' _
      simpa using this
    · rintro (rfl | rfl)
      · rfl
      · rw [G.flip_flip, Set.pair_comm]
  exact ⟨Set.range fun d : D => ({d, G.flip d} : Set D), Quotient (SameCycle.setoid (r⁻¹ * t)),
    { rot := r
      flip := t
      vert := G.vert
      edge := fun d => ⟨_, d, rfl⟩
      face := fun d => Quotient.mk _ d
      flip_flip := G.flip_flip
      flip_ne := G.flip_ne
      vert_surjective := hG
      edge_surjective := fun ⟨_, d, hd⟩ => ⟨d, Subtype.ext hd⟩
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := hr
      edge_eq_iff := fun d d' => Subtype.ext_iff.trans (hpair d d')
      face_eq_iff := fun _ _ => Quotient.eq }, rfl, rfl⟩

/-- The permutation of the edge-ends of a graph that turns the edge-ends at each vertex by a given
permutation. -/
def turnEnds (σ : ∀ v, Equiv.Perm (G.EndsAt v)) : Equiv.Perm D :=
  (Equiv.sigmaFiberEquiv G.vert).permCongrHom (Equiv.Perm.sigmaCongrRightHom _ σ)

/-- The powers of the turn of all edge-ends are the powers of the turns at the vertices. -/
theorem turnEnds_zpow (σ : ∀ v, Equiv.Perm (G.EndsAt v)) (i : ℤ) (v : V) (d : G.EndsAt v) :
    (turnEnds σ ^ i) d.1 = ((σ v ^ i) d).1 := by
  obtain ⟨d, rfl⟩ := d
  have h : turnEnds σ ^ i = turnEnds (σ ^ i) :=
    (map_zpow ((Equiv.sigmaFiberEquiv G.vert).permCongrHom.toMonoidHom.comp
      (Equiv.Perm.sigmaCongrRightHom G.EndsAt)) σ i).symm
  rw [h]
  rfl

/-- Where the edge-ends at each vertex form one cycle, the cycles of the turn of all edge-ends are
the sets of edge-ends at the vertices. -/
theorem vert_eq_iff_sameCycle_turnEnds {σ : ∀ v, Equiv.Perm (G.EndsAt v)}
    (hσ : ∀ v x y, (σ v).SameCycle x y) (d d' : D) :
    G.vert d = G.vert d' ↔ (turnEnds σ).SameCycle d d' := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hσ _ ⟨d, rfl⟩ ⟨d', h.symm⟩
    exact ⟨i, (turnEnds_zpow σ i _ ⟨d, rfl⟩).trans (congrArg Subtype.val hi)⟩
  · rintro ⟨i, hi⟩
    rw [← hi, turnEnds_zpow σ i _ ⟨d, rfl⟩]
    exact ((σ (G.vert d) ^ i) ⟨d, rfl⟩).2.symm

/-- **Graphs of combinatorial maps.** A graph with finitely many edge-ends is the graph of a
combinatorial map exactly when it has no isolated vertex. -/
theorem exists_mapGraph_eq_iff [Finite D] :
    (∃ (E F : Type u) (M : CombinatorialMapB D V E F), mapGraph M = G) ↔
      ∀ v, Nonempty (G.EndsAt v) := by
  classical
  constructor
  · rintro ⟨E, F, M, rfl⟩ v
    obtain ⟨d, hd⟩ := M.vert_surjective v
    exact ⟨⟨d, hd⟩⟩
  · intro h
    have hex : ∀ v, ∃ σ : Equiv.Perm (G.EndsAt v), ∀ x y, σ.SameCycle x y := fun v => by
      have : Finite (G.EndsAt v) := Subtype.finite
      have := Fintype.ofFinite (G.EndsAt v)
      obtain ⟨σ, hσ, -⟩ := (Finset.univ : Finset (G.EndsAt v)).exists_cycleOn
      exact ⟨σ, fun x y => hσ.2 (by simp) (by simp)⟩
    choose σ hσ using hex
    obtain ⟨E, F, M, hM, -⟩ := exists_mapGraph_eq_of_sameCycle
      (fun v => (h v).elim fun d => ⟨d.1, d.2⟩) (vert_eq_iff_sameCycle_turnEnds hσ)
    exact ⟨E, F, M, hM⟩

/-- The three edge-ends at an oriented vertex of degree three form one cycle. -/
theorem sameCycle_next (p : G.VertexOrientedTrivalentVertex) (x y : G.EndsAt p.vertex) :
    p.next.SameCycle x y := by
  classical
  have : Finite (G.EndsAt p.vertex) := Nat.finite_of_card_ne_zero (by rw [p.card_endsAt]; simp)
  have := Fintype.ofFinite (G.EndsAt p.vertex)
  by_contra hxy
  have h : ∀ z, p.next z ≠ z := p.next_ne
  -- otherwise the cycles of the two edge-ends have two elements each
  have h1 : x ≠ y := fun h => hxy (h ▸ .refl _ _)
  have h2 : p.next x ≠ y := fun h => hxy ⟨1, by simpa using h⟩
  have h3 : x ≠ p.next y := fun h => hxy (SameCycle.symm ⟨1, by simpa using h.symm⟩)
  have h4 : p.next x ≠ p.next y := fun h => h1 (p.next.injective h)
  have hcard : ({x, p.next x, y, p.next y} : Finset (G.EndsAt p.vertex)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (h y).symm]
    · simp [h2, h4]
    · simp [(h x).symm, h1, h3]
  have hle := Finset.card_le_univ ({x, p.next x, y, p.next y} : Finset (G.EndsAt p.vertex))
  rw [hcard, ← Nat.card_eq_fintype_card, p.card_endsAt] at hle
  omega

/-- **Trivalent combinatorial maps.** A graph with an orientation at each of its vertices, all of
degree three, is the graph of a combinatorial map whose rotation is given by the orientations. -/
theorem exists_mapGraph_eq_of_orientations [Finite D] (o : V → G.VertexOrientedTrivalentVertex)
    (ho : ∀ v, (o v).vertex = v) :
    ∃ (E F : Type u) (M : CombinatorialMapB D V E F), mapGraph M = G ∧
      ∀ v (d : G.EndsAt (o v).vertex), M.rot d.1 = ((o v).next d).1 := by
  have hσ : ∀ v, ∃ σ : Equiv.Perm (G.EndsAt v), (∀ x y, σ.SameCycle x y) ∧
      ∀ (d : G.EndsAt v) (d' : G.EndsAt (o v).vertex), d.1 = d'.1 →
        (σ d).1 = ((o v).next d').1 := by
    intro v
    obtain ⟨p, hp⟩ : ∃ p, p = o v := ⟨_, rfl⟩
    obtain rfl : p.vertex = v := hp ▸ ho v
    rw [← hp]
    exact ⟨p.next, sameCycle_next p, fun d d' h => by rw [Subtype.ext h]⟩
  choose σ hσ hval using hσ
  have hvert : Function.Surjective G.vert := fun v => by
    have : Nonempty (G.EndsAt (o v).vertex) := by
      apply (Nat.card_pos_iff.1 _).1
      rw [(o v).card_endsAt]
      simp
    exact this.elim fun d => ⟨d.1, d.2.trans (ho v)⟩
  obtain ⟨E, F, M, hM, hr⟩ :=
    exists_mapGraph_eq_of_sameCycle hvert (vert_eq_iff_sameCycle_turnEnds hσ)
  refine ⟨E, F, M, hM, fun v d => ?_⟩
  rw [hr, ← hval v ⟨d.1, d.2.trans (ho v)⟩ d rfl]
  exact turnEnds_zpow σ 1 v ⟨d.1, d.2.trans (ho v)⟩

end Graph

end SharedLemmasB
