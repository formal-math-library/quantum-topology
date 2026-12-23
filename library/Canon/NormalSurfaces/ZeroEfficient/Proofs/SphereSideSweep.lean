/-
The sweep over a gluing of the 3-sphere with one vertex.
-/
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideSkeleton
import Canon.NormalSurfaces.ZeroEfficient.Proofs.SphereSideTop
import Canon.Lemmas.NormalSurfaces.Sweep.Events
import Canon.Lemmas.NormalSurfaces.Confluence.TopState
import Canon.Lemmas.NormalSurfaces.Sweep.Growth
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge

/-!
# The sweep over a gluing of the 3-sphere with one vertex

A gluing of the 3-sphere with one vertex has a skeleton of a sweep and a growth from one point to
the part of the subdivision off the vertex.  At that last stage the coloured points are those that
are not corners, and all of them in one face lie in one region.

## Main results

* `NormalSurfaces.exists_sweep`: the skeleton, the growth and the last stage.
* `NormalSurfaces.exists_linked_top`: the state of the last stage is linked to the empty state.
-/

open Set Finset Geometry Canon Relation

noncomputable section

namespace NormalSurfaces

/-- **A sweep of the 3-sphere.**  A gluing with one vertex whose space is the 3-sphere has a
skeleton of a sweep whose stages grow from a point to all simplices off the vertex, where exactly
the points off the corners are coloured and any two of them in one face are in one region. -/
theorem exists_sweep {σ : Type} [Finite σ] (K : TetrahedralGluing σ)
    (hM : TopManifold.IsClosedManifold 3 K.space)
    (e : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hv : ∀ t a t' a', K.vertex t a = K.vertex t' a') :
    ∃ (V : Type) (_ : DecidableEq V) (M : ℕ) (D : SweptSkeleton K (2 * M) V) (F : Set (Finset V))
      (w₀ : V) (Kt : Finset (Finset V)), 0 < M ∧
      (∀ a b, D.graph.Adj a b ↔ a ≠ b ∧ {a, b} ∈ F) ∧
      (∀ a b c, a ≠ b → b ≠ c → a ≠ c → {a, b, c} ∈ F → D.Tri a b c) ∧
      ReflTransGen (GrowthStep F D.Along) {{w₀}} Kt ∧
      (∀ t a, {D.proj t (D.pos t (Point.corner (2 * M) a))} ∉ Kt) ∧
      (∀ x y, x ≠ y → {x} ∈ Kt → {y} ∈ Kt → {x, y} ∈ F → {x, y} ∈ Kt) ∧
      ∀ S : SweepStage D, S.coloured = {x | {x} ∈ Kt} → S.edges = stageGraph Kt →
        (∀ t p, p ∈ S.state.pts t ↔ ∀ c, p.1 c ≠ 2 * M + 1) ∧
        ∀ (f : σ × Fin 4) (p q : Point (2 * M)), p.OnFace f.2 → (∀ c, p.1 c ≠ 2 * M + 1) →
          q.OnFace f.2 → (∀ c, q.1 c ≠ 2 * M + 1) → S.state.rel f p q := by
  classical
  have := Fintype.ofFinite K.secondSubdivision.Vertices
  obtain ⟨t₀⟩ : Nonempty σ := by
    obtain ⟨⟨⟨t, -⟩⟩⟩ : Nonempty K.space :=
      ((NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype).map e.symm
    exact ⟨t⟩
  set v := K.secondSubdivision.cornerVertex (((t₀, (1 : Equiv.Perm (Fin 4))), 1), 0)
  obtain ⟨T, height, hfin, hT, hinj, htopF, htop, hlow, hconn⟩ := exists_sweptSubdivision K hM e v
  set top := SpineModels.corner v with htopdef
  obtain ⟨M, hbound⟩ := exists_liftSet_bound (K := K) (T := T)
  set D := sweptSkeleton K T (K.hasNoReversedEdge_of_isClosedManifold hM) hT hfin M hbound
  have hvert : ∀ t a, K.secondWeights (K.vertex t a) = top := fun t a => by
    rw [hv t a t₀ ((1 : Equiv.Perm (Fin 4)) 0)]
    exact K.secondWeights_vertex t₀ 1 1 rfl
  have hcorner : ∀ t a, D.proj t (D.pos t (Point.corner (2 * M) a)) = top := fun t a => by
    show spot K t (edgePos K T hfin M t (Point.corner (2 * M) a)) = top
    rw [edgePos_corner hT, spot_single, hvert]
  have hoff : ∀ {t} {y : Fin 4 → ℝ}, y ∈ stdSimplex ℝ (Fin 4) → (∀ c, y ≠ Pi.single c 1) →
      spot K t y ≠ top := fun {t y} hy hc h => by
    obtain ⟨b, hb⟩ := eq_single_of_spot_eq_vertex hy (h.trans (hvert t₀ 0).symm)
    exact hc b hb
  have hinner : ∀ {t} {p : Point (2 * M)}, (∀ c, p.1 c ≠ 2 * M + 1) →
      D.proj t (D.pos t p) ≠ top := fun {t p} hp h =>
    spot_edgePos_ne_vertex hT t t₀ hp 0 (h.trans (hvert t₀ 0).symm)
  have hVfin : T.vertices.Finite := hfin.preimage Finset.singleton_injective.injOn
  have hmemV : ∀ {s : Finset (K.secondSubdivision.Vertices → ℝ)} {x}, s ∈ T.faces → x ∈ s →
      x ∈ T.vertices := fun hs hx => T.down_closed hs (Finset.singleton_subset_iff.2 hx)
        (Finset.singleton_nonempty _)
  set B := hVfin.toFinset.filter (· ≠ top)
  have hB : ∀ {x}, x ∈ B ↔ x ∈ T.vertices ∧ x ≠ top := fun {x} => by simp [B]
  have hne : B.Nonempty := ⟨_, hB.2
    ⟨(middle_mem_liftSet hT t₀ (show (0 : Fin 4) ≠ 1 by decide)).2.2,
      hoff (middle_mem_liftSet hT t₀ (show (0 : Fin 4) ≠ 1 by decide)).1 fun c h => by
        have := congrFun h c
        rw [Pi.single_eq_same] at this
        split_ifs at this <;> norm_num at this⟩⟩
  obtain ⟨w₀, -, -, hgrow⟩ := exists_growth (F := T.faces) (height := height) D.Along hfin
    ⟨fun s hs => T.nonempty_of_mem_faces hs, fun s hs t ht hne => T.down_closed hs ht hne⟩ B hne
    (fun w hw => (hB.1 hw).1) (hinj.mono fun w hw => (hB.1 hw).1)
    (fun w hw x hx hlt => hB.2 ⟨hx, fun h => by
      subst h
      exact lt_asymm hlt (htop w (hB.1 hw).1 (hB.1 hw).2)⟩)
    (fun w hw ⟨x, hx, hlt⟩ => hlow w (hB.1 hw).1 (hB.1 hw).2 ⟨x, (hB.1 hx).1, hlt⟩)
    (fun w hw a b sa sb hsa hwa ha hla hsb hwb hb hlb =>
      hconn w (hB.1 hw).1 (hB.1 hw).2 a b sa sb hsa hwa ha hla hsb hwb hb hlb)
  have hKt : ∀ {x}, ({x} : Finset _) ∈ lowerStage hfin B ↔ x ∈ T.vertices ∧ x ≠ top := fun {x} => by
    rw [mem_lowerStage, Finset.singleton_subset_iff, hB]
    exact ⟨fun h => h.2.2, fun h => ⟨h.1, by simp, h⟩⟩
  have hM₀ : 0 < M := by
    have := (coordValues_ends (hfin := hfin) hT t₀ (show (0 : Fin 4) ≠ 1 by decide)).1
    have := card_coordValues_le (hfin := hfin) hbound t₀ {0, 1} 0
    omega
  refine ⟨_, inferInstance, M, D, T.faces, w₀, lowerStage hfin B, hM₀, fun a b => Iff.rfl,
    fun a b c hab hbc hac h => ⟨hab, hbc, hac, h⟩, hgrow,
    fun t a h => (hKt.1 h).2 (hcorner t a),
    fun x y _ hx hy h => mem_lowerStage.2 ⟨h, Finset.card_le_two.trans (by omega),
      Finset.insert_subset (hB.2 (hKt.1 hx)) (Finset.singleton_subset_iff.2 (hB.2 (hKt.1 hy)))⟩,
    fun S hSc hSe => ?_⟩
  have hpts : ∀ t p, p ∈ S.state.pts t ↔ ∀ c, p.1 c ≠ 2 * M + 1 := fun t p => by
    rw [SweepStage.mem_state_pts, hSc, mem_ofPred_eq, hKt]
    refine ⟨fun h c hc => h.2 ?_, fun h => ⟨(edgePos_mem hT t p).1.2.2, hinner h⟩⟩
    rw [Point.eq_corner hc, hcorner]
  refine ⟨hpts, fun f p q hp hpin hq hqin => ⟨hp, hq, (hpts f.1 p).2 hpin, (hpts f.1 q).2 hqin, ?_⟩⟩
  refine (reachable_edgePos hT hfin hp hpin hq hqin).mono ?_
  rintro y z ⟨hyz, hface, hy, hz⟩
  refine ⟨⟨hyz, ?_⟩, hface⟩
  show S.edges.Adj (spot K f.1 y) (spot K f.1 z)
  rw [hSe]
  exact ⟨hyz.spot_ne, mem_lowerStage.2 ⟨hyz.pair_mem, Finset.card_le_two.trans (by omega),
    Finset.insert_subset (hB.2 ⟨hyz.spot_mem_vertices, hoff hyz.mem_stdSimplex hy⟩)
      (Finset.singleton_subset_iff.2
        (hB.2 ⟨hyz.symm.spot_mem_vertices, hoff hyz.symm.mem_stdSimplex hz⟩))⟩⟩

/-- **The top of a sweep is linked to the bottom.**  A gluing with one vertex whose space is the
3-sphere has, for some order, a closed open spherical state linked to the empty one with two
switches on every edge. -/
theorem exists_linked_top {σ : Type} [Finite σ] (K : TetrahedralGluing σ)
    (hM : TopManifold.IsClosedManifold 3 K.space)
    (e : K.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hv : ∀ t a t' a', K.vertex t a = K.vertex t' a') :
    ∃ (N : ℕ) (Q : State K N), Q.IsSpherical ∧ State.IsMoveLinked ⊥ Q ∧ Q.IsClosed ∧ Q.IsOpen ∧
      ∀ t p q, p ≠ q → Q.switchCount t p q = 2 := by
  obtain ⟨V, _, M, D, F, w₀, Kt, hM₀, hgraph, hTri, hgrow, hcor, hfull, htop⟩ :=
    exists_sweep K hM e hv
  obtain ⟨S, hC, hE, hs, hl⟩ := D.exists_stage_isMoveLinked
    (K.hasNoReversedEdge_of_isClosedManifold hM) hgraph hTri hgrow hcor hfull
  obtain ⟨hpts, hrel⟩ := htop S hC hE
  exact ⟨2 * M, S.state, hs, hl, State.isClosed_of_pts_offCorners hpts,
    State.isOpen_of_pts_offCorners hpts hrel (by omega),
    fun t p q hpq => State.switchCount_of_pts_offCorners hpts (by omega) hpq⟩

end NormalSurfaces
