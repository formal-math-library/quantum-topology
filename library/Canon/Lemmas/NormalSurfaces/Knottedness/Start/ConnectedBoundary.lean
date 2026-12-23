/-
The first stage of an exterior has a connected boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.BoundaryJoins
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.EdgeCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ExteriorData
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Invariants

/-!
# The boundary of the first stage

The lakes of the first stage are the triangles at the vertices in the boundary, the hexagons over
the faces without partner and the strips along edges in the boundary.  Each is joined along the
boundary to a triangle, the triangles at one vertex to each other across the faces at it, and
those of two vertices of one face without partner through its hexagon.

## Main definitions

* `IsStageData.tetraDart`: a dart of a truncated tetrahedron as one of the first stage.

## Main results

* `IsStageData.hasConnectedBoundary_start`.
-/

namespace NormalSurfaces.Knottedness

open Equiv PatternedComplex TruncatedTetrahedron Stage

namespace TruncatedTetrahedron

/-- At every vertex of a face a short edge separates its hexagon from the triangle. -/
theorem exists_short_in_hexagon : ∀ a b : Fin 4, a ≠ b → ∃ x, region x = .hexagon b ∧ x.1 = a ∧
    region (flip x) = .triangle a ∧ x.2.1 ≠ x.2.2 := by
  decide +kernel

/-- The flip of a short edge is short. -/
theorem short_flip : ∀ x : Dart, x.2.1 ≠ x.2.2 → (flip x).2.1 ≠ (flip x).2.2 := by
  decide +kernel

end TruncatedTetrahedron

namespace PatternedComplex

variable {C : PatternedComplex}

/-- A cell lies in one component. -/
theorem componentSetoid_of_cellSetoid {d e : Fin C.size} (h : C.cellSetoid d e) :
    C.componentSetoid d e :=
  StateCircles.circleSetoid_le (r := C.componentSetoid)
    (fun _ => Relation.EqvGen.rel _ _ (Or.inl rfl))
    (fun _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) h

end PatternedComplex

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- A dart of a truncated tetrahedron as a dart of the first stage, by tetrahedron and dart. -/
def tetraDart (i : Fin n) (x : Dart) : Fin h.start.size :=
  h.oldDart ((dartEquiv n).symm (i, x))

/-- Every old dart is such a dart. -/
theorem tetraDart_dartEquiv (d : Fin (n * 36)) :
    h.tetraDart (dartEquiv n d).1 (dartEquiv n d).2 =
      truncEquiv (C := stage v h) (boundaryBridge v) (.old d) :=
  congrArg h.oldDart ((dartEquiv n).symm_apply_apply d)

/-- The kind of such a dart. -/
theorem kind_tetraDart (i : Fin n) (x : Dart) :
    h.start.kind (h.tetraDart i x) = kindOf v (i, x) :=
  (h.kind_oldDart _).trans (congrArg (kindOf v) ((dartEquiv n).apply_symm_apply _))

/-- The flip of such a dart, off the truncated edges. -/
theorem flip_tetraDart {i : Fin n} {x : Dart} (hx : x.2.1 ≠ x.2.2) :
    h.start.flip (h.tetraDart i x) = h.tetraDart i (TruncatedTetrahedron.flip x) := by
  have hb : boundaryBridge v ((dartEquiv n).symm (i, x)) = false := by
    by_contra hb
    simp only [Bool.not_eq_false, boundaryBridge, decide_eq_true_eq, apply_symm_apply,
      dartEquiv_lift] at hb
    exact hx (long_of_glued_glued h hb.1 hb.2.1).1
  exact (h.flip_oldDart hb).trans (congrArg h.oldDart ((dartEquiv n).injective
    ((dartEquiv_lift _ _).trans (by simp))))

/-- The gluing of such a dart. -/
theorem glue_tetraDart (i : Fin n) (x : Dart) :
    h.start.glue (h.tetraDart i x) = h.tetraDart (glueFun v (i, x)).1 (glueFun v (i, x)).2 :=
  (h.glue_oldDart _).trans (congrArg h.oldDart ((dartEquiv n).injective
    ((dartEquiv_gluePerm h _).trans (by simp))))

/-- Darts of one region of a truncated tetrahedron are of one region. -/
theorem sameRegion_tetraDart (i : Fin n) {x y : Dart} (hxy : region x = region y) :
    h.start.SameRegion (h.tetraDart i x) (h.tetraDart i y) := by
  obtain ⟨k, hk⟩ := exists_next_pow_eq x y hxy
  refine sameRegion_old (isTruncatable_boundaryBridge h) ?_
  rw [← hk]
  clear hk
  generalize (k : ℕ) = m
  induction m with
  | zero => exact Perm.SameCycle.refl _ _
  | succ m ih =>
    refine ih.trans ⟨1, ?_⟩
    rw [zpow_one, Function.iterate_succ_apply']
    show turn n (reverse n _) = _
    exact (dartEquiv n).injective (by simp [dartEquiv_lift, -Perm.coe_mul, Perm.mul_apply])

/-- The darts of one truncated tetrahedron are of one cell. -/
theorem cellSetoid_tetraDart (i : Fin n) (x : Dart) :
    h.start.cellSetoid (h.tetraDart i (0, 0, 0)) (h.tetraDart i x) := by
  refine cellSetoid_old (isTruncatable_boundaryBridge h) ?_
  let D : Dart → Fin (n * 36) := fun y => (dartEquiv n).symm (i, y)
  show (stage v h).cellSetoid (D (0, 0, 0)) (D x)
  have hr : ∀ y, (stage v h).cellSetoid (D y) (D (TruncatedTetrahedron.rot y)) := fun y =>
    Relation.EqvGen.rel _ _ (Or.inl ((dartEquiv n).injective
      (by show _ = dartEquiv n (turn n (D y)); simp [D, dartEquiv_lift])))
  have hf : ∀ y, (stage v h).cellSetoid (D y) (D (TruncatedTetrahedron.flip y)) := fun y =>
    Relation.EqvGen.rel _ _ (Or.inr ((dartEquiv n).injective
      (by show _ = dartEquiv n (reverse n (D y)); simp [D, dartEquiv_lift])))
  have hp : ∀ y (k : ℕ), (stage v h).cellSetoid (D y)
      (D ((⇑TruncatedTetrahedron.rot)^[k] y)) := fun y k => by
    induction k with
    | zero => exact Setoid.refl' _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Setoid.trans' _ ih (hr _)
  obtain ⟨p, q, r, s, rfl | rfl⟩ := exists_word x
  · exact Setoid.trans' _ (hp _ s.1) <| Setoid.trans' _ (hf _) <| Setoid.trans' _ (hp _ r.1) <|
      Setoid.trans' _ (hf _) <| Setoid.trans' _ (hp _ q.1) <| Setoid.trans' _ (hf _) (hp _ p.1)
  · exact Setoid.trans' _ (hp _ r.1) <| Setoid.trans' _ (hf _) <| Setoid.trans' _ (hp _ q.1) <|
      Setoid.trans' _ (hf _) (hp _ p.1)

/-- Every dart is in the cell of its tetrahedron. -/
theorem exists_cellSetoid_tetraDart (u : Fin h.start.size) :
    ∃ i, h.start.cellSetoid (h.tetraDart i (0, 0, 0)) u := by
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  refine ⟨(dartEquiv n (truncOrigin w)).1, Setoid.trans' _
    (h.cellSetoid_tetraDart _ (dartEquiv n (truncOrigin w)).2) ?_⟩
  erw [h.tetraDart_dartEquiv]
  exact Setoid.symm' _ (cellSetoid_truncOrigin (isTruncatable_boundaryBridge h) w)

/-- The kind of a triangle at a vertex in the boundary. -/
theorem kind_tetraDart_triangle {i : Fin n} {x : Dart} {a : Fin 4} (hx : region x = .triangle a)
    (hb : OnBoundary v (v i a)) : h.start.kind (h.tetraDart i x) = .lake := by
  rw [h.kind_tetraDart]
  simp [kindOf, hx, hb]

/-- The triangles at a vertex in the boundary are joined along it across a common face. -/
theorem boundarySetoid_triangle_matched {p q : Fin n × Fin 4} (e : Matched v p q) {a : Fin 4}
    (ha : a ≠ p.2) (hb : OnBoundary v (v p.1 a)) : ∃ x y, region x = .triangle a ∧
      region y = .triangle (matchPerm h e a) ∧
        h.start.boundarySetoid (h.tetraDart p.1 x) (h.tetraDart q.1 y) := by
  obtain ⟨s, hs, rfl, hfs, hshort⟩ := exists_short_in_hexagon a p.2 ha
  obtain ⟨hk, hgl, -⟩ := glueFun_of_matched h (d := (p.1, s)) (a := p.2) hs e
  have hb' : OnBoundary v (v q.1 (matchPerm h e s.1)) := by
    show OnBoundary v (v q.1 (matchFun v p q s.1))
    rwa [(matchFun_spec h e ha).2]
  have hreg : region (mapDart (matchPerm h e) s) = .triangle (matchPerm h e s.1) := by
    have := region_mapDart (matchPerm h e) (sign_matchPerm h e) (TruncatedTetrahedron.flip s)
    rwa [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip s) = s from flipFun_flipFun s,
      hfs] at this
  refine ⟨_, _, hfs, hreg, Relation.EqvGen.rel _ _
    ⟨h.kind_tetraDart_triangle hfs hb, h.kind_tetraDart_triangle hreg hb', Or.inr ?_⟩⟩
  have hflip : h.start.flip (h.tetraDart p.1 (TruncatedTetrahedron.flip s)) =
      h.tetraDart p.1 s := by
    rw [h.flip_tetraDart (short_flip s hshort),
      show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip s) = s from flipFun_flipFun s]
  have hd : h.start.kind (h.tetraDart p.1 (TruncatedTetrahedron.flip s)) ≠ .glued := by
    simp [h.kind_tetraDart_triangle hfs hb]
  rw [h.hasSteadyBridges_start.boundaryMate_eq_flip_glue_flip hd
      (by rw [hflip, h.kind_tetraDart]; exact hk), hflip, h.glue_tetraDart, hgl]
  have hlong : ((mapDart (matchPerm h e) (TruncatedTetrahedron.flip s))).2.1 ≠
      ((mapDart (matchPerm h e) (TruncatedTetrahedron.flip s))).2.2 := by
    intro hc
    obtain ⟨g₁, g₂, g₃⟩ := ends_mapDart (matchPerm h e) (TruncatedTetrahedron.flip s)
    refine short_flip s hshort ((Fin.succAbove_right_inj
      (p := (TruncatedTetrahedron.flip s).1)).1 ((matchPerm h e).injective ?_))
    rw [show (TruncatedTetrahedron.flip s).1.succAbove (TruncatedTetrahedron.flip s).2.1 =
      farEnd (TruncatedTetrahedron.flip s) from rfl, ← g₂,
      show (TruncatedTetrahedron.flip s).1.succAbove (TruncatedTetrahedron.flip s).2.2 =
      heading (TruncatedTetrahedron.flip s) from rfl, ← g₃]
    exact congrArg _ hc
  rw [h.flip_tetraDart hlong, ← mapDart_flip, show TruncatedTetrahedron.flip
    (TruncatedTetrahedron.flip s) = s from flipFun_flipFun s]

/-- The triangle at a vertex of a face without partner is joined to its hexagon. -/
theorem boundarySetoid_triangle_hexagon {p : Fin n × Fin 4} (hp : partner v p = none) {a : Fin 4}
    (ha : a ≠ p.2) {x z : Dart} (hx : region x = .triangle a) (hz : region z = .hexagon p.2) :
    h.start.boundarySetoid (h.tetraDart p.1 x) (h.tetraDart p.1 z) := by
  obtain ⟨s, hs, rfl, hfs, hshort⟩ := exists_short_in_hexagon a p.2 ha
  have hb : OnBoundary v (v p.1 s.1) :=
    ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩)⟩
  have hhex : h.start.kind (h.tetraDart p.1 s) = .lake := by
    rw [h.kind_tetraDart]
    simp [kindOf, hs, hp]
  have hflip := h.flip_tetraDart (i := p.1) hshort
  refine Setoid.trans' _ (boundarySetoid_of_sameRegion (h.kind_tetraDart_triangle hx hb)
    (h.sameRegion_tetraDart p.1 (hx.trans hfs.symm))) (Setoid.trans' _ ?_
      (boundarySetoid_of_sameRegion hhex (h.sameRegion_tetraDart p.1 (hs.trans hz.symm))))
  have := boundarySetoid_flip (d := h.tetraDart p.1 s) hhex
    (by rw [hflip]; exact h.kind_tetraDart_triangle hfs hb)
  rw [hflip] at this
  exact Setoid.symm' _ this

/-- Every lake is joined to a triangle at a vertex in the boundary. -/
theorem exists_triangle_of_lake {u : Fin h.start.size} (hu : h.start.kind u = .lake) :
    ∃ i x a, region x = .triangle a ∧ OnBoundary v (v i a) ∧
      h.start.boundarySetoid u (h.tetraDart i x) := by
  have hE := isTruncatable_boundaryBridge h
  have hold : ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) = .lake → ∃ i x a,
      region x = .triangle a ∧ OnBoundary v (v i a) ∧
        h.start.boundarySetoid (h.tetraDart (dartEquiv n d).1 (dartEquiv n d).2)
          (h.tetraDart i x) := by
    intro d hd
    cases hr : region (dartEquiv n d).2 with
    | triangle a =>
      refine ⟨_, _, a, hr, ?_, Setoid.refl' _ _⟩
      by_contra hn
      simp [kindOf, hr, hn] at hd
    | hexagon a =>
      have hp : partner v ((dartEquiv n d).1, a) = none := by
        simp only [kindOf, hr] at hd
        split at hd
        · simp at hd
        next hp => simpa using hp
      obtain ⟨b, hb⟩ := exists_ne a
      obtain ⟨x, hx⟩ := (exists_region_eq b).1
      exact ⟨_, x, b, hx,
        ⟨_, hp, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)⟩,
        Setoid.symm' _ (h.boundarySetoid_triangle_hexagon hp hb hx hr)⟩
  have hback : ∀ e : {d // boundaryBridge v d = true}, h.start.boundarySetoid
      (truncEquiv (C := stage v h) (boundaryBridge v) (.across e))
      (h.tetraDart (dartEquiv n (turn n (turn n e.1))).1
        (dartEquiv n (turn n (turn n e.1))).2) := by
    rintro ⟨e, he⟩
    let A := truncEquiv (C := stage v h) (boundaryBridge v) (.across ⟨e, he⟩)
    have hA : h.start.kind A = .lake := truncate_kind hE _
    have hf : h.start.flip A = truncEquiv (C := stage v h) (boundaryBridge v) (.back ⟨e, he⟩) :=
      truncate_flip hE _
    have hk : h.start.kind (h.start.flip A) = .lake := by
      rw [hf]
      exact (truncate_kind hE _).trans (kindOf_third_of_boundaryBridge h he)
    refine Setoid.trans' _ (boundarySetoid_flip hA hk)
      (boundarySetoid_of_sameRegion hk ?_)
    refine hf.symm ▸ ?_
    rw [h.tetraDart_dartEquiv]
    exact sameRegion_truncNext hE (.back ⟨e, he⟩)
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ w) = _ from truncate_kind hE w] at hu
  rcases w with d | e | e | e
  · obtain ⟨i, x, a, hx, hb, hbd⟩ := hold d hu
    refine ⟨i, x, a, hx, hb, ?_⟩
    erw [h.tetraDart_dartEquiv] at hbd
    exact hbd
  · obtain ⟨i, x, a, hx, hb, hbd⟩ := hold _ (kindOf_third_of_boundaryBridge h e.2)
    refine ⟨i, x, a, hx, hb, Setoid.trans' _ ?_ (Setoid.trans' _ (hback e) hbd)⟩
    exact boundarySetoid_of_sameRegion (truncate_kind hE _) (sameRegion_truncNext hE (.side e))
  · obtain ⟨i, x, a, hx, hb, hbd⟩ := hold _ (kindOf_third_of_boundaryBridge h e.2)
    exact ⟨i, x, a, hx, hb, Setoid.trans' _ (hback e) hbd⟩
  · obtain ⟨i, x, a, hx, hb, hbd⟩ := hold _ (kindOf_third_of_boundaryBridge h e.2)
    refine ⟨i, x, a, hx, hb, Setoid.trans' _ ?_ hbd⟩
    refine boundarySetoid_of_sameRegion
      ((truncate_kind hE _).trans (kindOf_third_of_boundaryBridge h e.2)) ?_
    rw [h.tetraDart_dartEquiv]
    exact sameRegion_truncNext hE (.back e)

/-- **The boundary of the first stage of an exterior is connected and meets every component.** -/
theorem hasConnectedBoundary_start (hX : IsExteriorData v) : h.start.HasConnectedBoundary := by
  constructor
  · intro d
    obtain ⟨i, hi⟩ := h.exists_cellSetoid_tetraDart d
    have hclosed : ∀ p q, Matched v p q →
        h.start.componentSetoid d (h.tetraDart p.1 (0, 0, 0)) →
        h.start.componentSetoid d (h.tetraDart q.1 (0, 0, 0)) := by
      intro p q e hr
      obtain ⟨x, hx⟩ := (exists_region_eq p.2).2
      obtain ⟨-, hgl, -⟩ := glueFun_of_matched h (d := (p.1, x)) (a := p.2) hx e
      refine Setoid.trans' _ hr (Setoid.trans' _
        (componentSetoid_of_cellSetoid (h.cellSetoid_tetraDart p.1 x))
        (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) ?_))
      rw [h.glue_tetraDart, hgl]
      exact componentSetoid_of_cellSetoid (Setoid.symm' _ (h.cellSetoid_tetraDart _ _))
    obtain ⟨p, hp, hr⟩ := hX.exists_boundary
      (fun j => h.start.componentSetoid d (h.tetraDart j (0, 0, 0))) hclosed i
      (componentSetoid_of_cellSetoid (Setoid.symm' _ hi))
    obtain ⟨x, hx⟩ := (exists_region_eq p.2).2
    refine ⟨h.tetraDart p.1 x, Setoid.trans' _ hr
      (componentSetoid_of_cellSetoid (h.cellSetoid_tetraDart _ _)), ?_⟩
    rw [h.kind_tetraDart]
    simp [kindOf, hx, hp]
  · intro d d' hd hd' _
    obtain ⟨i, x, a, hx, hb, hbd⟩ := h.exists_triangle_of_lake hd
    obtain ⟨j, y, c, hy, hc, hbd'⟩ := h.exists_triangle_of_lake hd'
    -- all triangles at one vertex are joined
    have hvert : ∀ (i : Fin n) x a (j : Fin n) y c, region x = .triangle a →
        region y = .triangle c → v i a = v j c → OnBoundary v (v i a) →
          h.start.boundarySetoid (h.tetraDart i x) (h.tetraDart j y) := by
      intro i x a j y c hx hy hac hb
      refine (hX.vertex_star (fun k => ∀ b z, region z = .triangle b → v k b = v i a →
        h.start.boundarySetoid (h.tetraDart i x) (h.tetraDart k z)) (v i a) (fun p q e hv => ?_)
        i a j c rfl hac.symm).1 (fun b z hz hvb => ?_) c y hy hac.symm
      · obtain ⟨a₁, ha₁, hxa⟩ := Finset.mem_image.1 hv
        obtain ⟨a₁', -⟩ := Finset.mem_erase.1 ha₁
        obtain ⟨z₁, z₂, hz₁, hz₂, hstep⟩ :=
          h.boundarySetoid_triangle_matched e a₁' (hxa.symm ▸ hb)
        have hv₂ : v q.1 (matchPerm h e a₁) = v i a := (matchFun_spec h e a₁').2.trans hxa
        constructor
        · intro hr b z hz hvb
          obtain rfl := h.injective _ (hvb.trans hv₂.symm)
          exact Setoid.trans' _ (hr a₁ z₁ hz₁ hxa) (Setoid.trans' _ hstep
            (boundarySetoid_of_sameRegion (h.kind_tetraDart_triangle hz₂ (hv₂.symm ▸ hb))
              (h.sameRegion_tetraDart _ (hz₂.trans hz.symm))))
        · intro hr b z hz hvb
          obtain rfl := h.injective _ (hvb.trans hxa.symm)
          exact Setoid.trans' _ (hr _ z₂ hz₂ hv₂) (Setoid.trans' _ (Setoid.symm' _ hstep)
            (boundarySetoid_of_sameRegion (h.kind_tetraDart_triangle hz₁ (hxa.symm ▸ hb))
              (h.sameRegion_tetraDart _ (hz₁.trans hz.symm))))
      · obtain rfl := h.injective _ hvb
        exact boundarySetoid_of_sameRegion (h.kind_tetraDart_triangle hx hb)
          (h.sameRegion_tetraDart _ (hx.trans hz.symm))
    refine Setoid.trans' _ hbd (Setoid.trans' _ ?_ (Setoid.symm' _ hbd'))
    refine hX.boundary_connected (fun w => ∀ k b z, region z = .triangle b → v k b = w →
      h.start.boundarySetoid (h.tetraDart i x) (h.tetraDart k z)) (fun p hp w hw w' hw' hr => ?_)
      (v i a) (v j c) hb hc (fun k b z hz hvb => hvert i x a k z b hx hz hvb.symm hb) j c y hy rfl
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨b', hb'', rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨hne, -⟩ := Finset.mem_erase.1 hb'
    obtain ⟨hne', -⟩ := Finset.mem_erase.1 hb''
    obtain ⟨z, hz⟩ := (exists_region_eq b).1
    obtain ⟨z', hz'⟩ := (exists_region_eq b').1
    obtain ⟨t, ht⟩ := (exists_region_eq p.2).2
    intro k c' z'' hz'' hvc
    exact Setoid.trans' _ (hr p.1 b z hz rfl) <| Setoid.trans' _
      (h.boundarySetoid_triangle_hexagon hp hne hz ht) <| Setoid.trans' _
        (Setoid.symm' _ (h.boundarySetoid_triangle_hexagon hp hne' hz' ht))
        (hvert p.1 z' b' k z'' c' hz' hz'' hvc.symm ⟨p, hp, hw'⟩)

end IsStageData

end NormalSurfaces.Knottedness
