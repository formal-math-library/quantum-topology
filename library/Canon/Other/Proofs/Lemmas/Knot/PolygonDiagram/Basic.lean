import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Codes drawn by polygonal paths

A path drawing of an oriented code has a polygonal path in space from each visit of a crossing to
the next visit. In the vertical projection the steps of the paths meet only at common ends, the
vertices only at the two visits of one crossing, and the paths run straight on through the
crossings. The paths close up to a family of polygons, one for each component; these are
embedded and disjoint.

## Main definitions

* `Canon.LinkDiagram.PathDrawing`, `Canon.LinkDiagram.PathDrawing.polygon`.

## Main results

* `Canon.LinkDiagram.PathDrawing.isEmbedded_polygon`,
  `Canon.LinkDiagram.PathDrawing.disjoint_pointSet`,
  `Canon.LinkDiagram.PathDrawing.iUnion_pointSet`.
-/

noncomputable section

open Set Function

namespace Canon.LinkDiagram

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vertical projection, to the Euclidean plane. -/
def planar : Space →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- The coordinates of the projection. -/
theorem planar_apply (v : Space) : planar v 0 = v 0 ∧ planar v 1 = v 1 := by
  simp [planar]

/-- A drawing of a code: from each visit a path of steps to the next visit, seen from above with
double points only at the crossings, straight through them, higher for the upper strand and
turning as the sign says. -/
structure PathDrawing (D : LinkDiagram) where
  /-- The number of steps of the path from a visit to the next. -/
  length : Fin D.numCrossings × Bool → ℕ
  /-- The vertices of the paths. -/
  vertex : Fin D.numCrossings × Bool → ℕ → Space
  two_le_length : ∀ w, 2 ≤ length w
  vertex_length : ∀ w, vertex w (length w) = vertex (D.visitPerm w) 0
  shadow_vertex : ∀ w w' a b, a < length w → b < length w' →
    planar (vertex w a) = planar (vertex w' b) → (w = w' ∧ a = b) ∨ (a = 0 ∧ b = 0 ∧ w.1 = w'.1)
  shadow_meets : ∀ c, planar (vertex (c, false) 0) = planar (vertex (c, true) 0)
  shadow_step : ∀ w w' a b, a < length w → b < length w' →
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      planar (vertex w a) + s • (planar (vertex w (a + 1)) - planar (vertex w a)) =
        planar (vertex w' b) + t • (planar (vertex w' (b + 1)) - planar (vertex w' b)) →
      w = w' ∧ a = b ∧ s = t
  straight : ∀ w, planar (vertex w (length w)) - planar (vertex w (length w - 1)) =
    planar (vertex (D.visitPerm w) 1) - planar (vertex (D.visitPerm w) 0)
  higher : ∀ c, vertex (c, xor false (D.isPositive c)) 0 2 <
    vertex (c, xor true (D.isPositive c)) 0 2
  turn : ∀ c,
    let u := fun b => planar (vertex (c, xor b (D.isPositive c)) 1) -
      planar (vertex (c, xor b (D.isPositive c)) 0)
    Link.planeCross (u true 0, u true 1) (u false 0, u false 1) ≠ 0 ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (u true 0, u true 1) (u false 0, u false 1))

namespace PathDrawing

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- A vertex of a path other than its last. -/
abbrev Place : Type := Σ w : Fin D.numCrossings × Bool, Fin (P.length w)

/-- The place of a visit. -/
def atVisit (w : Fin D.numCrossings × Bool) : P.Place :=
  ⟨w, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (P.two_le_length w)⟩⟩

/-- The following place along the component. -/
def nextFun (x : P.Place) : P.Place :=
  if h : (x.2 : ℕ) + 1 < P.length x.1 then ⟨x.1, ⟨x.2 + 1, h⟩⟩ else P.atVisit (D.visitPerm x.1)

/-- Different places have different followers. -/
theorem nextFun_injective : Injective P.nextFun := by
  rintro ⟨w, a⟩ ⟨w', b⟩ h
  simp only [nextFun, atVisit] at h
  split_ifs at h with ha hb hb
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have := Fin.mk.inj (eq_of_heq h)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only at ha hb ⊢; omega)))
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    simpa using Fin.mk.inj (eq_of_heq h)
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    simpa using Fin.mk.inj (eq_of_heq h)
  · obtain ⟨h, -⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := D.visitPerm.injective h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp only at ha hb ⊢; omega)))

/-- The following place, as a permutation. -/
def next : Equiv.Perm P.Place :=
  Equiv.ofBijective P.nextFun (Finite.injective_iff_bijective.1 P.nextFun_injective)

/-- The point at a place. -/
def point (x : P.Place) : Space := P.vertex x.1 x.2

/-- The step that leaves a place ends at the following vertex of its path. -/
theorem point_next (x : P.Place) : P.point (P.next x) = P.vertex x.1 (x.2 + 1) := by
  show P.point (P.nextFun x) = _
  simp only [nextFun]
  split_ifs with h
  · rfl
  · rw [show (x.2 : ℕ) + 1 = P.length x.1 by omega, P.vertex_length]
    rfl

/-- The step at a place, seen from above. -/
def step (x : P.Place) : Plane := planar (P.point (P.next x)) - planar (P.point x)

/-- Seen from above, steps meet only at their ends. -/
theorem shadow_step_place {x y : P.Place} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1)
    (h : planar (P.point x) + s • P.step x = planar (P.point y) + t • P.step y) :
    x = y ∧ s = t := by
  obtain ⟨w, a⟩ := x
  obtain ⟨w', b⟩ := y
  simp only [step, point_next] at h
  obtain ⟨rfl, hab, hst⟩ := P.shadow_step w w' a b a.2 b.2 s hs t ht h
  exact ⟨Sigma.ext rfl (heq_of_eq (Fin.ext hab)), hst⟩

/-- Seen from above, only the two visits of one crossing coincide. -/
theorem shadow_point {x y : P.Place} (h : planar (P.point x) = planar (P.point y)) :
    x = y ∨ ∃ w w', x = P.atVisit w ∧ y = P.atVisit w' ∧ w.1 = w'.1 ∧ w ≠ w' := by
  obtain ⟨w, a⟩ := x
  obtain ⟨w', b⟩ := y
  rcases P.shadow_vertex w w' a b a.2 b.2 h with ⟨rfl, e⟩ | ⟨e₁, e₂, e₃⟩
  · exact .inl (Sigma.ext rfl (heq_of_eq (Fin.ext e)))
  · by_cases hw : w = w'
    · subst hw
      exact .inl (Sigma.ext rfl (heq_of_eq (Fin.ext (e₁.trans e₂.symm))))
    · exact .inr ⟨w, w', Sigma.ext rfl (heq_of_eq (Fin.ext e₁)),
        Sigma.ext rfl (heq_of_eq (Fin.ext e₂)), e₃, hw⟩

/-- The two visits of a crossing are at different heights. -/
theorem height_atVisit_ne {w w' : Fin D.numCrossings × Bool} (hc : w.1 = w'.1) (hne : w ≠ w') :
    P.point (P.atVisit w) 2 ≠ P.point (P.atVisit w') 2 := by
  obtain ⟨c, a⟩ := w
  obtain ⟨c', b⟩ := w'
  obtain rfl : c = c' := hc
  have h := P.higher c
  intro e
  simp only [point, atVisit] at e
  cases a <;> cases b <;> cases hd : D.isPositive c <;> simp_all

/-- Steps are non-zero, also seen from above. -/
theorem step_ne_zero (x : P.Place) : P.step x ≠ 0 := fun h => by
  have := (P.shadow_step_place (x := x) (y := x) (s := 1 / 2) (t := 1 / 4)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by simp [h])).2
  norm_num at this

/-- Nowhere does the drawing turn straight back. -/
theorem step_next_ne (x : P.Place) {c : ℝ} (hc : 0 < c) : P.step (P.next x) ≠ -c • P.step x :=
  fun e => by
  set t := min 1 (1 / c) / 2 with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by have := min_le_left 1 (1 / c); linarith
  have htc : c * t < 1 := by
    calc c * t < c * (1 / c) := mul_lt_mul_of_pos_left (by
          have := min_le_right 1 (1 / c); linarith) hc
      _ = 1 := mul_one_div_cancel hc.ne'
  have key := P.shadow_step_place (x := x) (y := P.next x) (s := 1 - c * t) (t := t)
    ⟨by linarith, by nlinarith⟩ ⟨ht0.le, ht1⟩ (by
      rw [e]
      simp only [step]
      module)
  exact P.step_ne_zero x (by simp [step, ← key.1])

/-- A path arrives at a visit straight. -/
theorem step_pred_atVisit (w : Fin D.numCrossings × Bool) :
    P.step (P.next.symm (P.atVisit w)) = P.step (P.atVisit w) := by
  have h := P.two_le_length (D.visitPerm.symm w)
  set x : P.Place := ⟨D.visitPerm.symm w, ⟨P.length (D.visitPerm.symm w) - 1, by omega⟩⟩
  have hx : P.next x = P.atVisit w := by
    show P.nextFun x = _
    rw [nextFun, dif_neg (by simp only [x]; omega), Equiv.apply_symm_apply]
  have e : P.next.symm (P.atVisit w) = x := by rw [← hx, Equiv.symm_apply_apply]
  rw [e, step, step, point_next, point_next]
  have := P.straight (D.visitPerm.symm w)
  rw [Equiv.apply_symm_apply] at this
  simp only [x, point, atVisit, show P.length (D.visitPerm.symm w) - 1 + 1 =
    P.length (D.visitPerm.symm w) by omega]
  simpa using this

/-! ### The components -/

/-- A component: a cycle of places. -/
abbrev Cycle : Type := Quotient (Equiv.Perm.SameCycle.setoid P.next)

/-- The number of components. -/
def numPolygons : ℕ := Nat.card P.Cycle

/-- The numbering of the components. -/
def cycle : Fin P.numPolygons ≃ P.Cycle := (Finite.equivFin _).symm

/-- The places of a component, in turn. -/
def place (i : Fin P.numPolygons) (k : ℕ) : P.Place := P.next^[k] (P.cycle i).out

/-- The number of vertices of a component. -/
def size (i : Fin P.numPolygons) : ℕ := minimalPeriod P.next (P.cycle i).out

/-- A component has vertices. -/
theorem size_pos (i : Fin P.numPolygons) : 0 < P.size i :=
  minimalPeriod_pos_of_mem_periodicPts (P.next.injective.mem_periodicPts _)

/-- The places of a component repeat after its size. -/
theorem place_add_size (i : Fin P.numPolygons) (k : ℕ) :
    P.place i (k + P.size i) = P.place i k := by
  rw [place, iterate_add_apply, size, iterate_minimalPeriod]
  rfl

/-- The number of a place only matters modulo the size. -/
theorem place_mod (i : Fin P.numPolygons) (k : ℕ) : P.place i (k % P.size i) = P.place i k :=
  iterate_mod_minimalPeriod_eq

/-- The places follow one another. -/
theorem place_succ (i : Fin P.numPolygons) (k : ℕ) :
    P.place i (k + 1) = P.next (P.place i k) := iterate_succ_apply' ..

/-- The places of a component belong to it. -/
theorem mk_place (i : Fin P.numPolygons) (k : ℕ) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid P.next) (P.place i k) = P.cycle i := by
  conv_rhs => rw [← Quotient.out_eq (P.cycle i)]
  refine Quotient.sound (Equiv.Perm.SameCycle.symm ⟨(k : ℤ), ?_⟩)
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rfl

/-- One place is passed once. -/
theorem place_inj {i j : Fin P.numPolygons} {k l : ℕ} (hk : k < P.size i) (hl : l < P.size j)
    (h : P.place i k = P.place j l) : i = j ∧ k = l := by
  obtain rfl : i = j := P.cycle.injective (by rw [← P.mk_place i k, h, P.mk_place])
  exact ⟨rfl, iterate_injOn_Iio_minimalPeriod hk hl h⟩

/-- Every place is passed. -/
theorem exists_place (x : P.Place) : ∃ i, ∃ k < P.size i, P.place i k = x := by
  obtain ⟨i, hi⟩ := P.cycle.surjective (Quotient.mk _ x)
  have hrel : Equiv.Perm.SameCycle P.next (P.cycle i).out x :=
    Quotient.exact ((Quotient.out_eq _).trans hi)
  obtain ⟨k, -, hk⟩ := hrel.exists_pow_eq'
  refine ⟨i, k % P.size i, Nat.mod_lt _ (P.size_pos i), ?_⟩
  rw [place_mod, place, Equiv.Perm.iterate_eq_pow]
  exact hk

/-- The polygon of a component. -/
def polygon (i : Fin P.numPolygons) (k : ℕ) : Space := P.point (P.place i k)

/-- The polygons are closed. -/
theorem polygon_size (i : Fin P.numPolygons) : P.polygon i (P.size i) = P.polygon i 0 := by
  rw [polygon, polygon, ← P.place_add_size i 0, Nat.zero_add]

/-- Points of steps agree only trivially. -/
theorem step_point_inj {x y : P.Place} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hb : b ∈ Ico (0 : ℝ) 1)
    (h : P.point x + a • (P.point (P.next x) - P.point x) =
      P.point y + b • (P.point (P.next y) - P.point y)) : x = y ∧ a = b := by
  have h' : planar (P.point x) + a • P.step x = planar (P.point y) + b • P.step y := by
    simpa [step] using congrArg planar h
  rcases ha.1.eq_or_lt with rfl | ha0
  · rcases hb.1.eq_or_lt with rfl | hb0
    · simp only [zero_smul, add_zero] at h h'
      refine ⟨(P.shadow_point h').resolve_right ?_, rfl⟩
      rintro ⟨w, w', rfl, rfl, hc, hne⟩
      exact P.height_atVisit_ne hc hne (by rw [h])
    · exact (P.shadow_step_place ⟨hb0, hb.2⟩ ha h'.symm).imp Eq.symm Eq.symm
  · exact P.shadow_step_place ⟨ha0, ha.2⟩ hb h'

/-- The polygons are embedded. -/
theorem isEmbedded_polygon (i : Fin P.numPolygons) :
    Polygon.IsEmbedded (P.size i) (P.polygon i) where
  pos := P.size_pos i
  closed := P.polygon_size i
  injective k hk l hl a ha b hb h := by
    simp only [polygon, place_succ] at h
    obtain ⟨e, hab⟩ := P.step_point_inj ha hb h
    exact ⟨(P.place_inj hk hl e).2, hab⟩

/-- A point of a polygon is a point of the step at one of its places, short of its end. -/
theorem exists_step_of_mem_pointSet {i : Fin P.numPolygons} {v : Space}
    (h : v ∈ Polygon.pointSet (P.size i) (P.polygon i)) :
    ∃ x : P.Place, ∃ a ∈ Ico (0 : ℝ) 1, Quotient.mk _ x = P.cycle i ∧
      v = P.point x + a • (P.point (P.next x) - P.point x) := by
  simp only [Polygon.pointSet, mem_iUnion, segment_eq_image'] at h
  obtain ⟨k, hk, a, ha, rfl⟩ := h
  rcases ha.2.eq_or_lt with rfl | ha1
  · exact ⟨P.place i (k + 1), 0, ⟨le_rfl, one_pos⟩, P.mk_place _ _, by simp [polygon]⟩
  · exact ⟨P.place i k, a, ⟨ha.1, ha1⟩, P.mk_place _ _, by simp [polygon, place_succ]⟩

/-- Different components are disjoint. -/
theorem disjoint_pointSet {i j : Fin P.numPolygons} (hij : i ≠ j) :
    Disjoint (Polygon.pointSet (P.size i) (P.polygon i))
      (Polygon.pointSet (P.size j) (P.polygon j)) := by
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨x, a, ha, hx, rfl⟩ := P.exists_step_of_mem_pointSet hv
  obtain ⟨y, b, hb, hy, e⟩ := P.exists_step_of_mem_pointSet hv'
  obtain ⟨rfl, -⟩ := P.step_point_inj ha hb e
  exact hij (P.cycle.injective (hx.symm.trans hy))

/-- Together the polygons cover the paths. -/
theorem iUnion_pointSet : ⋃ i, Polygon.pointSet (P.size i) (P.polygon i) =
    ⋃ w, ⋃ a ∈ Iio (P.length w), segment ℝ (P.vertex w a) (P.vertex w (a + 1)) := by
  ext v
  simp only [Polygon.pointSet, mem_iUnion, polygon, place_succ, point_next]
  constructor
  · rintro ⟨i, k, -, hv⟩
    exact ⟨(P.place i k).1, (P.place i k).2, (P.place i k).2.2, hv⟩
  · rintro ⟨w, a, ha, hv⟩
    obtain ⟨i, k, hk, e⟩ := P.exists_place ⟨w, ⟨a, ha⟩⟩
    exact ⟨i, k, hk, by rw [e]; exact hv⟩

end PathDrawing

end Canon.LinkDiagram
