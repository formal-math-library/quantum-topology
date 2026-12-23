/-
Crossing the edges of the tetrahedra in the boundary of the first stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Vertex
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path

/-!
# Crossing an edge of the first stage

A cochain of the first stage gives, for each edge of a tetrahedron, a potential that changes from
one tetrahedron to the next by the value of the face between them, when each edge in the boundary
has its ends in the boundary regions. From one boundary face at such an edge to the other one runs
a path in the lakes, over the strips, with the quotient of the two potentials as its value.

## Main definitions

* `IsStageData.oldDart`: a dart of the truncated tetrahedra in the first stage.
* `IsStageData.IsLong`: the dart runs along an edge of its tetrahedron.
* `IsStageData.HasOpenEdges`: the darts at edges in the boundary reach a region without gluing.

## Main results

* `IsStageData.exists_edgePotential`, `IsStageData.exists_edgePath`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles TruncatedTetrahedron PatternedComplex Stage

/-- Along the orbits that meet the set where nothing is asked, and elsewhere as given, there is a
potential changing by prescribed values. -/
theorem exists_orbit_potential {X H : Type*} [Group H] (f : X → X) (stop : X → Prop)
    (g c : X → H) (hc : ∀ x, (∀ k, ¬ stop (f^[k] x)) → c x = g x * c (f x)) :
    ∃ φ : X → H, ∀ x, ¬ stop x → φ x = g x * φ (f x) := by
  classical
  let φ : X → H := fun x => if h : ∃ k, stop (f^[k] x) then
    ((List.range (Nat.find h)).map fun i => g (f^[i] x)).prod else c x
  refine ⟨φ, fun x hx => ?_⟩
  by_cases h : ∃ k, stop (f^[k] (f x))
  · have h' : ∃ k, stop (f^[k] x) := ⟨Nat.find h + 1, Nat.find_spec h⟩
    have hk : Nat.find h' = Nat.find h + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨Nat.find_spec h, fun m hm hs => ?_⟩
      cases m with
      | zero => exact hx hs
      | succ m => exact Nat.find_min h (by omega) hs
    simp only [φ, dif_pos h, dif_pos h', hk, List.range_succ_eq_map, List.map_cons, List.prod_cons,
      List.map_map, Function.iterate_zero, id_eq]
    rfl
  · have h' : ¬ ∃ k, stop (f^[k] x) := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => exact hx hk
      | succ k => exact h ⟨k, hk⟩
    simp only [φ, dif_neg h, dif_neg h']
    exact hc x fun k hk => h' ⟨k, hk⟩

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

variable (n) in
/-- A dart along an edge of its tetrahedron, from one end to the other. -/
def IsLong (d : Fin (n * 36)) : Prop :=
  (dartEquiv n d).2.2.1 = (dartEquiv n d).2.2.2

variable (v) in
/-- The vertex at the tail of a dart of the truncated tetrahedra. -/
abbrev tailVertex (d : Fin (n * 36)) : V :=
  (oldVertex v d).2

variable (v) in
/-- The vertex at the far end of the edge of a dart of the truncated tetrahedra. -/
def farVertex (d : Fin (n * 36)) : V :=
  v (dartEquiv n d).1 (farEnd (dartEquiv n d).2)

/-- Each dart on a glued hexagon at an edge in the boundary reaches a region without gluing round
the edge. -/
def HasOpenEdges : Prop :=
  ∀ d : Fin (n * 36), IsLong n d → OnBoundaryEdge v (dartEquiv n d) →
    ∃ k, kindOf v (dartEquiv n ((fun e => reverse n (gluePerm h e))^[k] d)) ≠ .glued

/-- A dart of the truncated tetrahedra in the first stage. -/
def oldDart (d : Fin (n * 36)) : Fin h.start.size :=
  truncEquiv (C := stage v h) (boundaryBridge v) (.old d)

/-- The kind of an old dart. -/
theorem kind_oldDart (d : Fin (n * 36)) :
    h.start.kind (h.oldDart d) = kindOf v (dartEquiv n d) :=
  truncate_kind _ _

/-- The gluing of old darts. -/
theorem glue_oldDart (d : Fin (n * 36)) :
    h.start.glue (h.oldDart d) = h.oldDart (gluePerm h d) :=
  truncate_glue _ _

/-- The flip of an old dart that is no bridge. -/
theorem flip_oldDart {d : Fin (n * 36)} (hd : boundaryBridge v d = false) :
    h.start.flip (h.oldDart d) = h.oldDart (reverse n d) := by
  refine (truncate_flip _ _).trans (congrArg _ ?_)
  show truncFlip _ = _
  simp only [truncFlip, hd, Bool.false_eq_true, dite_false]
  rfl

/-- The flip of a bridge is the side of its strip. -/
theorem flip_oldDart_bridge {d : Fin (n * 36)} (hd : boundaryBridge v d = true) :
    h.start.flip (h.oldDart d) =
      truncEquiv (C := stage v h) (boundaryBridge v) (.side ⟨d, hd⟩) := by
  refine (truncate_flip _ _).trans (congrArg _ ?_)
  show truncFlip _ = _
  simp only [truncFlip, hd, dite_true]

/-- The flip of a long dart is long. -/
theorem isLong_reverse {d : Fin (n * 36)} (hd : IsLong n d) : IsLong n (reverse n d) := by
  simp only [IsLong, dartEquiv_lift]
  exact (flip_of_long _ hd).2.2

include h in
/-- The glue of a long dart is long. -/
theorem isLong_gluePerm {d : Fin (n * 36)} (hk : kindOf v (dartEquiv n d) = .glued)
    (hd : IsLong n d) : IsLong n (gluePerm h d) := by
  simp only [IsLong, dartEquiv_gluePerm]
  exact (long_glueFun h hk).1.2 hd

omit [DecidableEq V] in
/-- Flipping interchanges the ends of an edge. -/
theorem ends_reverse {d : Fin (n * 36)} (hd : IsLong n d) :
    tailVertex v (reverse n d) = farVertex v d ∧ farVertex v (reverse n d) = tailVertex v d := by
  simp only [tailVertex, oldVertex, farVertex, dartEquiv_lift]
  exact ⟨congrArg (v _) (flip_of_long _ hd).1, congrArg (v _) (flip_of_long _ hd).2.1⟩

include h in
/-- Gluing interchanges the ends of an edge. -/
theorem ends_gluePerm {d : Fin (n * 36)} (hk : kindOf v (dartEquiv n d) = .glued)
    (hd : IsLong n d) :
    tailVertex v (gluePerm h d) = farVertex v d ∧ farVertex v (gluePerm h d) = tailVertex v d := by
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hk
  obtain ⟨hx, hy, -⟩ := ne_of_region_eq_hexagon _ _ hr
  obtain ⟨-, h₂, -⟩ := glueFun_of_matched h hr e
  obtain ⟨f₁, f₂, -⟩ := flip_of_long _ hd
  obtain ⟨g₁, g₂, -⟩ := ends_mapDart (matchPerm h e)
    (TruncatedTetrahedron.flip (dartEquiv n d).2)
  simp only [tailVertex, oldVertex, farVertex, dartEquiv_gluePerm, h₂, g₁, g₂, f₁, f₂]
  exact ⟨(matchFun_spec h e hy).2, (matchFun_spec h e hx).2⟩

/-- The corner vertices at an old long dart and at its flip. -/
theorem cornerVertex_oldDart {d : Fin (n * 36)} (hd : IsLong n d) :
    h.cornerVertex (h.oldDart d) = tailVertex v d ∧
      h.cornerVertex (h.start.flip (h.oldDart d)) = farVertex v d := by
  constructor
  · simp only [cornerVertex, oldDart, symm_apply_apply]
    rfl
  · by_cases hb : boundaryBridge v d = true
    · rw [h.flip_oldDart_bridge hb]
      simp only [cornerVertex, symm_apply_apply]
      rfl
    · rw [h.flip_oldDart (by simpa using hb)]
      simp only [cornerVertex, oldDart, symm_apply_apply]
      exact (ends_reverse hd).1

include h in
/-- Edges in the boundary stay so under flip and gluing. -/
theorem onBoundaryEdge_reverse {d : Fin (n * 36)} (hd : IsLong n d) :
    (OnBoundaryEdge v (dartEquiv n (reverse n d)) ↔ OnBoundaryEdge v (dartEquiv n d)) ∧
      (kindOf v (dartEquiv n d) = .glued →
        (OnBoundaryEdge v (dartEquiv n (gluePerm h d)) ↔ OnBoundaryEdge v (dartEquiv n d))) := by
  refine ⟨?_, fun hk => ?_⟩
  · rw [dartEquiv_lift]
    exact onBoundaryEdge_flip hd
  · rw [dartEquiv_gluePerm]
    exact onBoundaryEdge_glueFun h hk hd

/-- The hexagon of a long dart. -/
theorem exists_hexagon {d : Fin (n * 36)} (hd : IsLong n d) :
    ∃ a, region (dartEquiv n d).2 = .hexagon a :=
  ⟨_, by simp [TruncatedTetrahedron.region, show _ = _ from hd]; rfl⟩

/-- A long dart is glued or in a lake. -/
theorem kindOf_long {d : Fin (n * 36)} (hd : IsLong n d) :
    kindOf v (dartEquiv n d) = .glued ∨
      kindOf v (dartEquiv n d) = .lake ∧ OnBoundaryEdge v (dartEquiv n d) := by
  obtain ⟨a, ha⟩ := exists_hexagon hd
  rcases hp : partner v ((dartEquiv n d).1, a) with _ | q
  · exact Or.inr ⟨by simp [kindOf, ha, hp], onBoundaryEdge_of_lake ha hp⟩
  · exact Or.inl (by simp [kindOf, ha, hp])

/-- Across the edge of a glued dart at an edge in the boundary is a lake. -/
theorem kind_flip_oldDart {d : Fin (n * 36)} (hd : IsLong n d)
    (hb : OnBoundaryEdge v (dartEquiv n d)) (hk : kindOf v (dartEquiv n d) = .glued) :
    h.start.kind (h.start.flip (h.oldDart d)) = .lake := by
  rcases kindOf_long (v := v) (isLong_reverse hd) with hr | ⟨hr, -⟩
  · rw [h.flip_oldDart_bridge (by simp only [boundaryBridge, hk, hr, hb, and_self, decide_true])]
    exact truncate_kind _ _
  · rw [h.flip_oldDart (by simp [boundaryBridge, hr]), kind_oldDart, hr]

/-- The two sides of a strip are in one region. -/
theorem sameRegion_flip_bridges {d : Fin (n * 36)} (hd : boundaryBridge v d = true) :
    h.start.SameRegion (h.start.flip (h.oldDart d)) (h.start.flip (h.oldDart (reverse n d))) := by
  have hd' : boundaryBridge v (reverse n d) = true :=
    ((isTruncatable_boundaryBridge h).flip d).trans hd
  rw [h.flip_oldDart_bridge hd, h.flip_oldDart_bridge hd']
  have e : ∀ u, h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) u) =
      (truncEquiv (C := stage v h) (boundaryBridge v)
        (truncNext (isTruncatable_boundaryBridge h) u) : Fin h.start.size) :=
    truncate_next _
  have hnn : h.start.next (h.start.next (truncEquiv (C := stage v h) (boundaryBridge v)
      (.side ⟨d, hd⟩))) = truncEquiv (C := stage v h) (boundaryBridge v)
      (.side ⟨reverse n d, hd'⟩) := by
    rw [e, e]
    rfl
  rw [← hnn]
  exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))

/-- Crossing into the next tetrahedron at an edge in the boundary takes one step. -/
theorem boundaryMate_flip_oldDart {d : Fin (n * 36)} (hd : IsLong n d)
    (hb : OnBoundaryEdge v (dartEquiv n d)) (hk : kindOf v (dartEquiv n d) = .glued) :
    h.start.boundaryMate (h.start.flip (h.oldDart d)) =
      h.start.flip (h.oldDart (gluePerm h d)) := by
  have hg : kindOf v (dartEquiv n (gluePerm h d)) = .glued := ((stage v h).kind_glue d).trans hk
  have h₁ := h.kind_flip_oldDart hd hb hk
  have h₂ := h.kind_flip_oldDart (h.isLong_gluePerm hk hd)
    (((h.onBoundaryEdge_reverse hd).2 hk).2 hb) hg
  have hne : h.start.glue (h.oldDart d) ≠ h.oldDart d :=
    (h.start.glue_ne_iff _).2 ((h.kind_oldDart d).trans hk)
  rcases eq_or_eq_boundaryMate (e := h.start.flip (h.oldDart (gluePerm h d)))
    (show h.start.kind (h.start.flip (h.oldDart d)) ≠ .glued by rw [h₁]; simp)
    (by rw [h₂]; simp)
    (Setoid.trans' _ (Setoid.symm' _ (circleSetoid_left _ _ _))
      (Setoid.trans' _ (circleSetoid_right h.start.flip h.start.glue _)
        (by rw [glue_oldDart]; exact circleSetoid_left _ _ _))) with e | e
  · exact absurd ((glue_oldDart h d).trans (h.start.flip.injective e)) hne
  · exact e.symm

/-- The value of that step is the value of the face crossed. -/
theorem crossing_flip_oldDart {H : Type*} [Group H] (c : h.start.Cochain H) {d : Fin (n * 36)}
    (hd : IsLong n d) (hb : OnBoundaryEdge v (dartEquiv n d))
    (hk : kindOf v (dartEquiv n d) = .glued) :
    h.start.crossing c.corner (h.start.flip (h.oldDart d)) = c.cross (h.oldDart d) := by
  have h₁ := h.kind_flip_oldDart hd hb hk
  rw [← c.edge_corner _ (by rw [h₁]; simp), h.start.flip_flip,
    h.boundaryMate_flip_oldDart hd hb hk, ← h.glue_oldDart,
    c.edge_step _ ((h.kind_oldDart d).trans hk), mul_inv_cancel_right]

end IsStageData

namespace IsStageData

variable {V : Type*} [LinearOrder V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- **The potentials along the edges of the tetrahedra**: one for each long dart and its flip,
changing across a glued face by its value. -/
theorem exists_edgePotential {H : Type*} [Group H] (c : h.start.Cochain H)
    (hopen : h.HasOpenEdges) :
    ∃ ψ : Fin (n * 36) → H, (∀ d, IsLong n d → ψ (reverse n d) = ψ d) ∧
      ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
        ψ d = c.cross (h.oldDart d) * ψ (gluePerm h d) := by
  have hgg : ∀ d, gluePerm h (gluePerm h d) = d := fun d => (stage v h).glue_glue d
  obtain ⟨φ, hφ⟩ := exists_orbit_potential (fun d => reverse n (gluePerm h d))
    (fun d => kindOf v (dartEquiv n d) ≠ .glued) (fun d => c.cross (h.oldDart d))
    (fun d => c.edge (h.oldDart d)) (fun x hx => by
      have hk : kindOf v (dartEquiv n x) = .glued := not_not.1 (hx 0)
      have hk₁ : kindOf v (dartEquiv n (reverse n (gluePerm h x))) = .glued := not_not.1 (hx 1)
      have hg : kindOf v (dartEquiv n (gluePerm h x)) = .glued :=
        ((stage v h).kind_glue x).trans hk
      have hl : IsLong n (gluePerm h x) := (long_of_glued_glued h hg
        (by rwa [dartEquiv_lift] at hk₁)).1
      have hl' : IsLong n x := hgg x ▸ h.isLong_gluePerm hg hl
      have hno : boundaryBridge v (gluePerm h x) = false := by
        simp only [boundaryBridge, decide_eq_false_iff_not]
        rintro ⟨-, -, hb⟩
        obtain ⟨k, hk'⟩ := hopen x hl' (((h.onBoundaryEdge_reverse hl').2 hk).1 hb)
        exact hx k hk'
      rw [c.edge_step _ ((h.kind_oldDart x).trans hk), glue_oldDart, h.flip_oldDart hno])
  have hne : ∀ {d : Fin (n * 36)}, farVertex v d ≠ tailVertex v d := fun {d} e =>
    Fin.succAbove_ne _ _ (h.injective _ e)
  refine ⟨fun d => if tailVertex v d < farVertex v d then φ d else φ (reverse n d),
    fun d hd => ?_, fun d hd hk => ?_⟩
  · obtain ⟨e₁, e₂⟩ := ends_reverse (v := v) hd
    simp only [e₁, e₂, show reverse n (reverse n d) = d from (stage v h).flip_flip d]
    by_cases ht : tailVertex v d < farVertex v d
    · simp [ht, not_lt_of_gt ht]
    · simp [ht, lt_of_le_of_ne (not_lt.1 ht) hne]
  · obtain ⟨e₁, e₂⟩ := h.ends_gluePerm hk hd
    have hg : kindOf v (dartEquiv n (gluePerm h d)) = .glued :=
      ((stage v h).kind_glue d).trans hk
    simp only [e₁, e₂]
    by_cases ht : tailVertex v d < farVertex v d
    · simp only [ht, not_lt_of_gt ht, if_true, if_false]
      exact hφ d (not_not.2 hk)
    · simp only [ht, lt_of_le_of_ne (not_lt.1 ht) hne, if_true, if_false]
      have hc := c.cross_glue _ ((h.kind_oldDart d).trans hk)
      rw [glue_oldDart] at hc
      rw [hφ _ (not_not.2 hg), hgg, ← mul_assoc, mul_eq_one_comm.1 hc, one_mul]

/-- Where a path over the strips has arrived, seen from the dart on its way out. -/
def arrival (y : Fin (n * 36)) : Fin h.start.size :=
  if kindOf v (dartEquiv n y) = .glued then h.start.flip (h.oldDart y) else h.oldDart y

/-- A dart along the edge of `x` is reached from `x` by a path in the lakes whose value is the
quotient of the potentials. -/
def ReachesFrom {H : Type*} [Group H] (c : h.start.Cochain H) (ψ : Fin (n * 36) → H)
    (x y : Fin (n * 36)) : Prop :=
  IsLong n y ∧ OnBoundaryEdge v (dartEquiv n y) ∧ tailVertex v y = tailVertex v x ∧
  farVertex v y = farVertex v x ∧ (kindOf v (dartEquiv n y) ≠ .glued → y = x) ∧
  ∃ l, (∀ e ∈ l, h.start.kind e = .lake) ∧ h.start.IsPath (h.oldDart x) l (h.arrival y) ∧
    h.start.walkValue c.corner l = ψ x * (ψ y)⁻¹ ∧
    ∀ {G : Type} [Group G] (q : Fin h.start.size → G),
      (∀ a b, h.start.SameRegion a b → h.cornerVertex a = h.cornerVertex b → q a = q b) →
      ∀ z, h.start.SameRegion (h.arrival y) z → h.cornerVertex z = tailVertex v x →
        h.start.walkValue q l = q (h.oldDart x) * (q z)⁻¹

/-- The paths over the strips go on by one strip. -/
theorem ReachesFrom.step {h : IsStageData v} {H : Type*} [Group H] {c : h.start.Cochain H}
    {ψ : Fin (n * 36) → H} (hψflip : ∀ d, IsLong n d → ψ (reverse n d) = ψ d)
    (hψglue : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      ψ d = c.cross (h.oldDart d) * ψ (gluePerm h d))
    {x y : Fin (n * 36)} (hP : h.ReachesFrom c ψ x y)
    (hne : gluePerm h (reverse n y) ≠ reverse n y) :
    h.ReachesFrom c ψ x (gluePerm h (reverse n y)) := by
  obtain ⟨hl, hb, ht, hf, -, l, hlk, hp, hv, hq'⟩ := hP
  set d := reverse n y with hd
  have hdl : IsLong n d := isLong_reverse hl
  have hdk : kindOf v (dartEquiv n d) = .glued := ((stage v h).glue_ne_iff d).1 hne
  have hdb : OnBoundaryEdge v (dartEquiv n d) := (h.onBoundaryEdge_reverse hl).1.2 hb
  have hgk : kindOf v (dartEquiv n (gluePerm h d)) = .glued :=
    ((stage v h).kind_glue d).trans hdk
  obtain ⟨e₁, e₂⟩ := h.ends_gluePerm hdk hdl
  obtain ⟨r₁, r₂⟩ := ends_reverse (v := v) hl
  have hreg : h.start.SameRegion (h.arrival y) (h.start.flip (h.oldDart d)) := by
    by_cases hy : kindOf v (dartEquiv n y) = .glued
    · simp only [arrival, if_pos hy]
      exact h.sameRegion_flip_bridges (by
        simp only [boundaryBridge, hy, hb, and_self, decide_true, hd ▸ hdk])
    · simp only [arrival, if_neg hy]
      rw [h.flip_oldDart (by simp [boundaryBridge, hd, show reverse n (reverse n y) = y from
        (stage v h).flip_flip y, hy]), show reverse n d = y from (stage v h).flip_flip y]
      exact Perm.SameCycle.refl _ _
  have hm := h.boundaryMate_flip_oldDart hdl hdb hdk
  have hk := h.kind_flip_oldDart hdl hdb hdk
  refine ⟨h.isLong_gluePerm hdk hdl, ((h.onBoundaryEdge_reverse hdl).2 hdk).2 hdb,
    e₁.trans (r₂.trans ht), e₂.trans (r₁.trans hf), fun hn => absurd hgk hn,
    l ++ [h.start.flip (h.oldDart d)], ?_, ?_, ?_, fun q hq z hz hzv => ?_⟩
  · simpa [or_imp, forall_and, hk] using hlk
  · refine hp.append ⟨hreg, ?_⟩
    simp only [arrival, if_pos hgk, hm, isPath_nil]
    exact Perm.SameCycle.refl _ _
  · rw [walkValue_append, walkValue_cons, walkValue_nil, mul_one, hv,
      h.crossing_flip_oldDart c hdl hdb hdk, ← hψflip y hl, hψglue d hdl hdk]
    group
  · simp only [arrival, if_pos hgk, ← hm] at hz
    have hc : h.cornerVertex (h.start.flip (h.oldDart d)) = tailVertex v x :=
      (h.cornerVertex_oldDart hdl).2.trans (r₂.trans ht)
    have hturn : q (h.start.turn (h.start.flip (h.oldDart d))) = q z := by
      refine hq _ _ (Perm.SameCycle.trans ?_ hz) ?_
      · rw [turn_apply]
        exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)
      · rw [turn_apply, h.cornerVertex_eq_of_vertexSetoid
          (vertexSetoid_next_boundaryMate (by rw [hk]; simp)), hc, hzv]
    rw [walkValue_append, walkValue_cons, walkValue_nil, mul_one, hq' q hq _ hreg hc,
      crossing, hturn]
    group

/-- **The path over the strips from a boundary face at an edge to the other one**: its value is
the quotient of the potentials, and for values at the corners that depend only on region and
vertex it telescopes. -/
theorem exists_edgePath {H : Type*} [Group H] (c : h.start.Cochain H) {ψ : Fin (n * 36) → H}
    (hψflip : ∀ d, IsLong n d → ψ (reverse n d) = ψ d)
    (hψglue : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      ψ d = c.cross (h.oldDart d) * ψ (gluePerm h d))
    {x : Fin (n * 36)} (hx : IsLong n x) (hxk : kindOf v (dartEquiv n x) ≠ .glued) :
    ∃ m, m ≠ x ∧ IsLong n m ∧ kindOf v (dartEquiv n m) ≠ .glued ∧
      (stage v h).boundaryMate x = m ∧ farVertex v m = tailVertex v x ∧
      tailVertex v m = farVertex v x ∧
      ∃ l, (∀ e ∈ l, h.start.kind e = .lake) ∧
        h.start.IsPath (h.oldDart x) l (h.oldDart m) ∧
        h.start.walkValue c.corner l = ψ x * (ψ m)⁻¹ ∧
        ∀ {G : Type} [Group G] (q : Fin h.start.size → G),
          (∀ a b, h.start.SameRegion a b → h.cornerVertex a = h.cornerVertex b → q a = q b) →
          h.start.walkValue q l =
            q (h.oldDart x) * (q (h.start.next (h.oldDart m)))⁻¹ := by
  obtain ⟨hxl, hxb⟩ := (kindOf_long (v := v) hx).resolve_left hxk
  let P : Fin (n * 36) → Prop := h.ReachesFrom c ψ x
  have h0 : P x := ⟨hx, hxb, rfl, rfl, fun _ => rfl, [], by simp,
    by simp only [arrival, if_neg hxk, isPath_nil]; exact Perm.SameCycle.refl _ _,
    by simp, fun q hq z hz hzv => by
      simp only [arrival, if_neg hxk] at hz
      rw [walkValue_nil, hq _ z hz ((h.cornerVertex_oldDart hx).1.trans hzv.symm),
        mul_inv_cancel]⟩
  have hstep : ∀ y, P y → gluePerm h (reverse n y) ≠ reverse n y →
      P (gluePerm h (reverse n y)) := fun y hP hne => hP.step hψflip hψglue hne
  obtain ⟨y, hPy, hym⟩ :=
    exists_apply_eq_chainEnd (f := (stage v h).flip) (g := (stage v h).glue) (stage v h).flip_flip
      (stage v h).flip_ne (stage v h).glue_glue (glue_eq_self_iff.2 hxk) (P := P) h0 hstep
  revert y
  show ∀ y : Fin (n * 36), P y → reverse n y = (stage v h).boundaryMate x → _
  rintro y ⟨hl, hb, ht, hf, hy, l, hlk, hp, hv, hq'⟩ hym
  set m : Fin (n * 36) := reverse n y with hmdef
  have hm : (stage v h).boundaryMate x = m := hym.symm
  obtain ⟨r₁, r₂⟩ := ends_reverse (v := v) hl
  have hmk : kindOf v (dartEquiv n m) ≠ .glued := by
    have := kind_boundaryMate_ne (C := stage v h) (d := x) hxk
    rwa [hm] at this
  have hym' : reverse n m = y := (stage v h).flip_flip y
  have hmflip : h.start.flip (h.oldDart m) = h.oldDart y := by
    rw [h.flip_oldDart (by simp [boundaryBridge, hmk]), hym']
  have hmk' : h.start.kind (h.oldDart m) = .lake := by
    rw [kind_oldDart]
    exact ((kindOf_long (v := v) (isLong_reverse hl)).resolve_left hmk).1
  refine ⟨m, hm ▸ boundaryMate_ne hxk, isLong_reverse hl, hmk, hm, r₂.trans ht, r₁.trans hf, ?_⟩
  have hnext : h.cornerVertex (h.start.next (h.oldDart m)) = tailVertex v x := by
    rw [next_apply, h.cornerVertex_rot, (h.cornerVertex_oldDart (isLong_reverse hl)).2]
    exact r₂.trans ht
  have hψm : ψ m = ψ y := hψflip y hl
  by_cases hyk : kindOf v (dartEquiv n y) = .glued
  · refine ⟨l, hlk, ?_, by rw [hψm]; exact hv, fun q hq => ?_⟩
    · simp only [arrival, if_pos hyk] at hp
      rwa [h.flip_oldDart (by simp [boundaryBridge, ← hmdef, hmk])] at hp
    · refine hq' q hq _ ?_ hnext
      simp only [arrival, if_pos hyk, h.flip_oldDart (show boundaryBridge v y = false by
        simp [boundaryBridge, ← hmdef, hmk])]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  · obtain rfl := hy hyk
    have hyl : h.start.kind (h.oldDart y) = .lake := (h.kind_oldDart y).trans hxl
    have hmate : h.start.boundaryMate (h.oldDart y) = h.oldDart m := by
      rcases eq_or_eq_boundaryMate (e := h.oldDart m) (show h.start.kind (h.oldDart y) ≠ .glued
        by rw [hyl]; simp) (by rw [hmk']; simp)
        (by rw [← hmflip]; exact Setoid.symm' _ (circleSetoid_left _ _ _)) with e | e
      · exact absurd (TruncDart.old.inj ((truncEquiv _).injective e))
          ((stage v h).flip_ne y)
      · exact e.symm
    refine ⟨l ++ [h.oldDart y], by simpa [or_imp, forall_and, hyl] using hlk, ?_, ?_,
      fun q hq => ?_⟩
    · simp only [arrival, if_neg hyk] at hp
      exact hp.append ⟨Perm.SameCycle.refl _ _, by
        rw [isPath_nil, hmate]; exact Perm.SameCycle.refl _ _⟩
    · rw [walkValue_append, walkValue_cons, walkValue_nil, mul_one, hv,
        ← c.edge_corner _ (by rw [hyl]; simp), hmate,
        h.flip_oldDart (by simp [boundaryBridge, hyk]), hψm, mul_inv_cancel, one_mul,
        show reverse n y = m from rfl, mul_inv_cancel]
    · rw [walkValue_append, walkValue_cons, walkValue_nil, mul_one,
        hq' q hq (h.oldDart y) (by simp only [arrival, if_neg hyk]; exact Perm.SameCycle.refl _ _)
          (h.cornerVertex_oldDart hl).1, crossing, turn_apply, hmate]
      group

end IsStageData

end NormalSurfaces.Knottedness
