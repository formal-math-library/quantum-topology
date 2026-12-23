/-
The sides of a state in the glued space.
-/
import Canon.Lemmas.NormalSurfaces.Shrink.Full
import Canon.NormalSurfaces.BallJoins.Proofs.BandStep
import Canon.NormalSurfaces.BallJoins.Proofs.TwoBallSides
import Canon.NormalSurfaces.Filling.Proofs.Skeleton

/-!
# The sides of a state in the glued space

The fillings over a state join exactly the points that are linked: points of one connected part of
a glued side are linked, and a connected state gives a connected side.  So a state with connected
sides whose two sides are unions of balls makes the 3-sphere.

## Main results

* `NormalSurfaces.State.linked_of_isConnected`: connected parts join linked points only.
* `NormalSurfaces.State.isConnected_gluedSolid`: a connected state has a connected side.
* `NormalSurfaces.State.nonempty_homeomorph_sphere`: the 3-sphere.
-/

open Set Topology NormalSurface BallCut

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A relabelling carries the place of a point to the place of the relabelled point. -/
theorem Point.permPoint_centre (σ : Equiv.Perm (Fin 4)) (p : Point N) :
    permPoint σ p.centre = (p.map σ).centre := by
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨c, rfl⟩ := σ.surjective i
  rw [permPoint_apply]
  show (p.1 c : ℝ) / _ = ((p.map σ).1 (σ c) : ℝ) / _
  rw [Point.map_apply]

namespace State

/-- The state or its other side. -/
private abbrev sideState (Q : State g N) (b : Bool) : State g N := bif b then Q else Q.dual

variable (Q : State g N)

/-- The sides of a state divide the boundaries alike on glued faces. -/
theorem isDivision_faceSides : IsDivision g Q.faceSides where
  union_eq := Q.faceSides_union
  mem_iff t a b x hx := by
    have h := Q.image_permPoint_faceSides (t, a) b
    have hx' : permPoint (g.vertexMap (t, a)) x ∈ faceSet (g.partner (t, a)).2 := by
      rw [← g.vertexMap_self (t, a), permPoint_mem_faceSet_iff]
      exact hx
    constructor
    · intro hm
      obtain ⟨y, hy, e⟩ := h.superset ⟨hm, hx'⟩
      exact (permPoint _).injective e ▸ hy.1
    · exact fun hm => (h.subset ⟨x, ⟨hm, hx⟩, rfl⟩).1

/-- The fillings of a state exist. -/
theorem exists_fillings : Nonempty (∀ t, BallFilling simplexBoundary (Q.faceSides t)) :=
  ⟨fun t => (Q.exists_ballFilling_faceSides t).choose⟩

variable {Q}

/-- In every filling the parts are those of the components. -/
theorem exists_part_eq_boundaryPart {t : τ} (F : BallFilling simplexBoundary (Q.faceSides t))
    (i : F.index) :
    ∃ p ∈ (sideState Q (F.colour i)).pts t,
      F.part i = (sideState Q (F.colour i)).boundaryPart t p := by
  obtain ⟨G, hG, -⟩ := Q.exists_ballFilling_faceSides t
  obtain ⟨j, hj, hc⟩ := F.exists_part_eq G i
  exact hj ▸ hc ▸ hG j

/-- In every filling each component has its part. -/
theorem exists_index_boundaryPart {t : τ} (F : BallFilling simplexBoundary (Q.faceSides t))
    {b : Bool} {p : Point N} (hp : p ∈ (sideState Q b).pts t) :
    ∃ i, F.colour i = b ∧ F.part i = (sideState Q b).boundaryPart t p := by
  obtain ⟨G, -, hG⟩ := Q.exists_ballFilling_faceSides t
  obtain ⟨j, rfl, hj⟩ := hG b p hp
  obtain ⟨i, hi, hc⟩ := G.exists_part_eq F j
  exact ⟨i, hc, hi.trans hj⟩

/-- The place of a coloured point is in the part of its component. -/
theorem centre_mem_boundaryPart {t : τ} {p : Point N} (hp : p ∈ Q.pts t) :
    p.centre ∈ Q.boundaryPart t p := by
  obtain ⟨u, v, h⟩ := p.2.2
  obtain ⟨c, hu, hv⟩ := (by decide : ∀ u v : Fin 4, ∃ c, c ≠ u ∧ c ≠ v) u v
  refine mem_biUnion (show p ∈ {q | Q.Conn t p q} from Q.conn_refl hp) (mem_iUnion.2 ⟨c, ?_⟩)
  exact faceSet_inter_arc_subset_faceRegion (f := (t, c)) (h c hu hv) hp
    ⟨p.centre_mem_faceSet (h c hu hv), p.centre_mem_arc⟩

/-- Parts that meet through a face belong to linked points. -/
theorem linked_of_mem_boundaryPart {t : τ} {a : Fin 4} {x : (stdSimplex ℝ (Fin 4))}
    (hx : (x : Fin 4 → ℝ) a = 0)
    {p q : Point N} (hp : x ∈ Q.boundaryPart t p)
    (hq : permPoint (g.vertexMap (t, a)) x ∈ Q.boundaryPart (g.partner (t, a)).1 q) :
    Q.Linked (t, p) ((g.partner (t, a)).1, q) := by
  simp only [boundaryPart, mem_iUnion] at hp
  obtain ⟨p₁, hp₁, a₁, hx₁⟩ := hp
  obtain ⟨p₂, hrel, hx₂⟩ := exists_mem_faceRegion_of_mem hx₁ hx
  have hc : Q.Conn t p p₂ := hp₁.trans (Q.conn_of_rel hrel)
  have hp₂ : p₂.OnFace a := (Q.rel_mem' (rel_self_of_mem_faceRegion hx₂)).1
  have himg := (Q.image_permPoint_faceRegion (t, a) p₂).subset ⟨x, hx₂, rfl⟩
  have hmap : Q.Conn (g.partner (t, a)).1 (p₂.map (g.vertexMap (t, a))) q := by
    by_contra hne
    refine disjoint_left.1 (disjoint_boundaryPart hne) ?_ hq
    exact mem_biUnion (show p₂.map (g.vertexMap (t, a)) ∈ {r | Q.Conn _ _ r} from
      Q.conn_refl (Q.rel_mem' (rel_self_of_mem_faceRegion himg)).2.2.1)
      (mem_iUnion.2 ⟨(g.partner (t, a)).2, himg⟩)
  exact .trans _ (t, p₂) _ (.rel _ _ (.inl ⟨rfl, hc⟩))
    (.trans _ ((g.partner (t, a)).1, p₂.map (g.vertexMap (t, a))) _
      (.rel _ _ (.inr ⟨a, hp₂, rfl⟩)) (.rel _ _ (.inl ⟨rfl, hmap⟩)))

/-- **Points in one connected part of a glued side are linked.** -/
theorem linked_of_isConnected [Finite τ]
    (F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)) {b : Bool} {K : Set g.space}
    (hK : _root_.IsConnected K) (hKS : K ⊆ gluedSolid g F b) {t u : τ} {p q : Point N}
        {x y : (stdSimplex ℝ (Fin 4))}
    (hx : x ∈ (sideState Q b).boundaryPart t p) (hy : y ∈ (sideState Q b).boundaryPart u q)
    (hxK : Quot.mk _ ⟨t, x⟩ ∈ K) (hyK : Quot.mk _ ⟨u, y⟩ ∈ K) :
    (sideState Q b).Linked (t, p) (u, q) := by
  classical
  have hex : ∀ s i, (F s).colour i = b →
      ∃ r, (F s).part i = (sideState Q b).boundaryPart s r := fun s i hi => by
    obtain ⟨r, -, hr⟩ := exists_part_eq_boundaryPart (F s) i
    exact ⟨r, hi ▸ hr⟩
  let S := sideState Q b
  let L := Quot S.Linked
  let ℓ : ∀ s, (F s).index → L := fun s i =>
    if h : (F s).colour i = b then Quot.mk _ (s, (hex s i h).choose) else Quot.mk _ (t, p)
  have hlinked : ∀ {z w}, Quot.mk S.Linked z = Quot.mk S.Linked w → S.Linked z w := fun h =>
    (Equivalence.mk (fun _ => Relation.EqvGen.refl _) (fun h => .symm _ _ h)
      fun h h' => .trans _ _ _ h h').eqvGen_iff.1 (Quot.eqvGen_exact h)
  have hindex : ∀ {s : τ} {r : Point N} {z : (stdSimplex ℝ (Fin 4))}, z ∈ S.boundaryPart s r →
      ∃ i, (F s).colour i = b ∧ z ∈ (F s).block i ∧ ℓ s i = Quot.mk _ (s, r) := by
    intro s r z hz
    obtain ⟨r', hr', -⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, hi, hpart⟩ := exists_index_boundaryPart (F s) (b := b) (show r ∈ S.pts s from hr'.1)
    refine ⟨i, hi, (F s).part_subset_block i (hpart ▸ hz), ?_⟩
    rw [show ℓ s i = _ from dif_pos hi]
    refine Quot.sound (.rel _ _ (.inl ⟨rfl, ?_⟩))
    by_contra hne
    exact disjoint_left.1 (disjoint_boundaryPart hne)
      ((hex s i hi).choose_spec.subset (hpart.superset hz)) hz
  obtain ⟨i, hi, hxi, hli⟩ := hindex hx
  obtain ⟨j, hj, hyj, hlj⟩ := hindex hy
  refine hlinked (hli.symm.trans (Eq.trans ?_ hlj))
  refine gluedSolid_label_eq Q.isDivision_faceSides F ℓ ?_ hK hKS hi hj hxi hyj hxK hyK
  intro s a z k l hz hk hl hzk hzl
  rw [show ℓ s k = _ from dif_pos hk, show ℓ _ l = _ from dif_pos hl]
  exact Quot.sound (linked_of_mem_boundaryPart hz ((hex _ k hk).choose_spec.subset hzk)
    ((hex _ l hl).choose_spec.subset hzl))

/-- **A connected state has a connected side.** -/
theorem isConnected_gluedSolid (F : ∀ t, BallFilling simplexBoundary (Q.faceSides t))
    {b : Bool} (hconn : (sideState Q b).IsConnected) {t₀ : τ} {p₀ : Point N}
    (h₀ : p₀ ∈ (sideState Q b).pts t₀) : _root_.IsConnected (gluedSolid g F b) := by
  set S := gluedSolid g F b
  set z₀ : g.space := Quot.mk _ ⟨t₀, p₀.centre⟩
  have hblock : ∀ {t : τ} {i : (F t).index}, (F t).colour i = b →
      IsPreconnected ((fun y => Quot.mk g.Glued ⟨t, y⟩) '' (F t).block i) ∧
        (fun y => Quot.mk g.Glued ⟨t, y⟩) '' (F t).block i ⊆ S := fun {t i} hi =>
    ⟨((F t).isBallPair_block i).isConnected.isPreconnected.image _
      (show Continuous fun y : (stdSimplex ℝ (Fin 4)) => (Quot.mk g.Glued ⟨t, y⟩ : g.space) from
        continuous_quot_mk.comp continuous_sigmaMk).continuousOn,
      subset_iUnion_of_subset t (image_mono (subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl))⟩
  have hcentre : ∀ {t : τ} {p : Point N}, p ∈ (sideState Q b).pts t →
      ∃ i, (F t).colour i = b ∧ (F t).part i = (sideState Q b).boundaryPart t p ∧
        p.centre ∈ (F t).block i := fun {t p} hp => by
    obtain ⟨i, hi, hpart⟩ := exists_index_boundaryPart (F t) hp
    exact ⟨i, hi, hpart, (F t).part_subset_block i (hpart ▸ centre_mem_boundaryPart hp)⟩
  have hz₀ : z₀ ∈ S := by
    obtain ⟨i, hi, -, hm⟩ := hcentre h₀
    exact (hblock hi).2 ⟨_, hm, rfl⟩
  let P : τ × Point N → Prop := fun u => u.2 ∈ (sideState Q b).pts u.1 ∧
    Quot.mk g.Glued ⟨u.1, u.2.centre⟩ ∈ connectedComponentIn S z₀
  have step : ∀ u w, (sideState Q b).Linked u w → (P u ↔ P w) := by
    intro u w h
    induction h with
    | rel u w h =>
      rcases h with ⟨he, hc⟩ | ⟨a, ha, rfl⟩
      · obtain ⟨t, p⟩ := u
        obtain ⟨t', q⟩ := w
        obtain rfl : t = t' := he
        obtain ⟨i, hi, hpart, hp⟩ := hcentre hc.1
        have hq : q.centre ∈ (F t).block i := (F t).part_subset_block i
          (hpart ▸ boundaryPart_congr hc ▸ centre_mem_boundaryPart hc.2.1)
        have hsame : connectedComponentIn S (Quot.mk g.Glued ⟨t, p.centre⟩) =
            connectedComponentIn S (Quot.mk g.Glued ⟨t, q.centre⟩) :=
          connectedComponentIn_eq ((hblock hi).1.subset_connectedComponentIn ⟨_, hp, rfl⟩
            (hblock hi).2 ⟨_, hq, rfl⟩)
        exact ⟨fun h => ⟨hc.2.1, connectedComponentIn_eq h.2 ▸ hsame ▸
            mem_connectedComponentIn ((hblock hi).2 ⟨_, hq, rfl⟩)⟩,
          fun h => ⟨hc.1, connectedComponentIn_eq h.2 ▸ hsame ▸
            mem_connectedComponentIn ((hblock hi).2 ⟨_, hp, rfl⟩)⟩⟩
      · have he : Quot.mk g.Glued ⟨u.1, u.2.centre⟩ = Quot.mk g.Glued
            ⟨(g.partner (u.1, a)).1, (u.2.map (g.vertexMap (u.1, a))).centre⟩ :=
          Quot.sound ((g.glued_iff _ _).2 ⟨a, Point.centre_mem_faceSet ha, rfl,
            (Point.permPoint_centre _ _).symm⟩)
        exact and_congr ((sideState Q b).mem_map (u.1, a) u.2 ha) (by rw [he])
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨⟨z₀, hz₀⟩, ?_⟩
  rw [show S = connectedComponentIn S z₀ from
    (subset_antisymm (connectedComponentIn_subset S z₀) fun z hz => ?_).symm]
  · exact isPreconnected_connectedComponentIn
  obtain ⟨t, y, hy, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hy
  obtain ⟨p, hp, hpart⟩ := exists_part_eq_boundaryPart (F t) i
  rw [hi] at hp hpart
  have hP := ((step _ _ (hconn (t₀, p₀) (t, p) h₀ hp)).1
    ⟨h₀, mem_connectedComponentIn hz₀⟩).2
  rw [connectedComponentIn_eq hP]
  exact (hblock hi).1.subset_connectedComponentIn
    ⟨_, (F t).part_subset_block i (hpart ▸ centre_mem_boundaryPart hp), rfl⟩ (hblock hi).2
    ⟨y, hyi, rfl⟩

/-- **A state with two connected ball sides makes the 3-sphere.** -/
theorem nonempty_homeomorph_sphere [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (hc : Q.IsConnected) (hc' : Q.dual.IsConnected)
    (hne : ∃ t p, p ∈ Q.pts t) (hne' : ∃ t p, p ∉ Q.pts t)
    (hX : HasBallSide g Q.faceSides false) (hY : HasBallSide g Q.dual.faceSides false) :
    Nonempty (g.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨F⟩ := Q.exists_fillings
  obtain ⟨t, p, hp⟩ := hne
  obtain ⟨t', p', hp'⟩ := hne'
  have hY' : HasBallSide g Q.faceSides true :=
    hY.swap fun t c => by rw [faceSides_dual, Bool.not_not]
  refine nonempty_homeomorph_sphere_of_ballSides hM F (fun b => ?_) fun b => ?_
  · cases b
    exacts [hX F, hY' F]
  · cases b
    exacts [isConnected_gluedSolid (b := false) F hc' (p₀ := p') (t₀ := t') hp',
      isConnected_gluedSolid (b := true) F hc (p₀ := p) (t₀ := t) hp]

end State

end NormalSurfaces
