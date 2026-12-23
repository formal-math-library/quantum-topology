/-
The displacement of peripheral cycles before and after a 2–3 move.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeHomeomorph
import Canon.Lemmas.SpineCalculus.Peripheral.Angles
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Invariance
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies

/-!
# Peripheral cycles before and after a 2–3 move

At each of its five vertices the bipyramid of a 2–3 move is cut off along a polygon, which the old
and the new truncation triangles divide in two ways.  A map of the boundary to the circle has angles
on the whole polygon before and after the move, and they differ by a constant along its boundary.
So two cycles that agree outside the polygons have the same displacement.

## Main results

* `SpineCalculus.TwoThree.sum_bipyramid_eq`: the bipyramid contributes equally to both.
* `SpineCalculus.TwoThree.displacementOn_eq`: the comparison of displacements.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Finset
open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid (IsOldPoint IsNewPoint)

universe u

namespace SpineCalculus.TwoThree

/-- The names of the vertices of the bipyramid are the poles and those on the equator. -/
theorem sum_names (f : Fin 5 → ℝ) :
    ∑ v, f v = ∑ j, f (missedOld j) + ∑ k, f (missedNew k) := by
  simp [Fin.sum_univ_succ, missedOld, missedNew, Fin.succ]
  ring

/-- The midpoint of a side of a truncation triangle at `v`, with weight zero at `w` and `u`. -/
def namedDot (v w u : Fin 5) : Fin 5 → ℝ :=
  fun i => if i = v then 2 / 3 else if i = w ∨ i = u then 0 else 1 / 6

/-- The two vertices with weight zero may be exchanged. -/
theorem namedDot_comm (v w u : Fin 5) : namedDot v w u = namedDot v u w :=
  funext fun i => by simp only [namedDot, or_comm]

/-- A sum of products over pairs vanishes if one factor is symmetric and the other alternating. -/
theorem sum_eq_zero_of_alternating {ι : Type*} [Fintype ι] {p A : ι → ι → ℝ}
    (hp : ∀ i j, p i j = -p j i) (hA : ∀ i j, A i j = A j i) : ∑ i, ∑ j, p i j * A i j = 0 := by
  have h : ∑ i, ∑ j, p i j * A i j = -∑ i, ∑ j, p i j * A i j := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hp, hA, neg_mul]
  linarith

/-- **The bipyramid contributes equally before and after a 2–3 move**: `p` and `q` are the fluxes
of the sides of the old and the new truncation triangles, and `A` and `B` are angles on the
truncation polygons. -/
theorem sum_bipyramid_eq {p : Fin 2 → Fin 5 → Fin 5 → ℝ} {q : Fin 3 → Fin 5 → Fin 5 → ℝ}
    (hp : ∀ i j v, p i v (missedOld j) = -p j v (missedOld i))
    (hq : ∀ k l v, q k v (missedNew l) = -q l v (missedNew k))
    (hpq : ∀ j k v, q k v (missedOld j) = p j v (missedNew k))
    (hp0 : ∀ j k v, v = missedOld j ∨ v = missedNew k → p j v (missedNew k) = 0)
    (hsum : ∀ j v, ∑ w, p j v w = 0) {A B : Fin 5 → (Fin 5 → ℝ) → ℝ}
    (hAB : ∀ v, ∃ d, ∀ j k, v ≠ missedOld j → v ≠ missedNew k →
      A v (namedDot v (missedOld j) (missedNew k)) -
        B v (namedDot v (missedOld j) (missedNew k)) = d) :
    ∑ j, ∑ v, ∑ w, p j v w * A v (namedDot v w (missedOld j)) =
      ∑ k, ∑ v, ∑ w, q k v w * B v (namedDot v w (missedNew k)) := by
  rw [sum_comm, sum_comm (s := univ (α := Fin 3))]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨d, hd⟩ := hAB v
  have h1 : ∑ j, ∑ i, p j v (missedOld i) * A v (namedDot v (missedOld i) (missedOld j)) = 0 :=
    sum_eq_zero_of_alternating (hp · · v) fun i j => by rw [namedDot_comm]
  have h2 : ∑ k, ∑ l, q k v (missedNew l) * B v (namedDot v (missedNew l) (missedNew k)) = 0 :=
    sum_eq_zero_of_alternating (hq · · v) fun i j => by rw [namedDot_comm]
  have h3 : ∑ j, ∑ i, p j v (missedOld i) * d = 0 :=
    sum_eq_zero_of_alternating (hp · · v) fun _ _ => rfl
  have h4 : ∑ j, ∑ k, p j v (missedNew k) * d = 0 := by
    have h5 : ∑ j, (∑ w, p j v w) * d = 0 := by simp [hsum]
    simp only [sum_names, add_mul, sum_mul, sum_add_distrib, h3, zero_add] at h5
    exact h5
  simp only [sum_names, sum_add_distrib, h1, h2, zero_add, add_zero]
  rw [sum_comm (s := univ (α := Fin 3)), ← sub_eq_zero, ← h4, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hpq]
  by_cases h : v = missedOld j ∨ v = missedNew k
  · simp [hp0 j k v h]
  · push Not at h
    rw [← hd j k h.1 h.2, namedDot_comm v (missedNew k)]
    ring

/-- The weights of the points with property `Q` on the truncation polygon at the vertex `v`. -/
def polygon (Q : (Fin 5 → ℝ) → Prop) (v : Fin 5) : Set (Fin 5 → ℝ) :=
  {y | Q y ∧ y v = 2 / 3}

/-- The corner of the truncation polygon at `v` on the edge to `u`. -/
def namedCorner (v u : Fin 5) : Fin 5 → ℝ :=
  fun i => if i = v then 2 / 3 else if i = u then 1 / 3 else 0

/-- The points of a truncation polygon with weight zero at `w` and `u`. -/
def polygonSide (v w u : Fin 5) : Set (Fin 5 → ℝ) :=
  {y | ∑ i, y i = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 2 / 3) ∧ y v = 2 / 3 ∧ y w = 0 ∧ y u = 0}

/-- A side of a truncation polygon is convex. -/
theorem convex_polygonSide (v w u : Fin 5) : Convex ℝ (polygonSide v w u) := by
  rintro x ⟨x1, x2, x3, x4, x5⟩ y ⟨y1, y2, y3, y4, y5⟩ a b ha hb hab
  refine ⟨?_, fun i => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [sum_add_distrib, ← mul_sum, x1, y1, hab]
  · exact add_nonneg (mul_nonneg ha (x2 i).1) (mul_nonneg hb (y2 i).1)
  · show a * x i + b * y i ≤ 2 / 3
    nlinarith [(x2 i).2, (y2 i).2]
  · show a * x v + b * y v = 2 / 3
    rw [x3, y3, ← add_mul, hab, one_mul]
  · simp [x4, y4]
  · simp [x5, y5]

/-- The weights of a midpoint add up to one. -/
theorem sum_namedDot {v w u : Fin 5} (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u) :
    ∑ i, namedDot v w u i = 1 := by
  have h (i : Fin 5) : namedDot v w u i = 1 / 6 + (if i = v then 1 / 2 else 0) -
      (if i = w then 1 / 6 else 0) - if i = u then 1 / 6 else 0 := by
    unfold namedDot
    split_ifs <;> simp_all
    norm_num
  simp [h, sum_add_distrib, sum_sub_distrib]
  norm_num

/-- The weights of a corner add up to one. -/
theorem sum_namedCorner {v u : Fin 5} (hvu : v ≠ u) : ∑ i, namedCorner v u i = 1 := by
  have h (i : Fin 5) : namedCorner v u i =
      (if i = v then 2 / 3 else 0) + if i = u then 1 / 3 else 0 := by
    unfold namedCorner
    split_ifs <;> simp_all
  simp [h, sum_add_distrib]
  norm_num

/-- The midpoint of a side lies on the side. -/
theorem namedDot_mem {v w u : Fin 5} (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u) :
    namedDot v w u ∈ polygonSide v w u := by
  refine ⟨sum_namedDot hvw hvu hwu, fun i => ?_, ?_, ?_, ?_⟩
  · unfold namedDot; split_ifs <;> norm_num
  · simp [namedDot]
  · simp [namedDot, hvw.symm]
  · simp [namedDot, hvu.symm]

/-- A corner lies on the sides at its edge. -/
theorem namedCorner_mem {v w u x : Fin 5} (hvw : v ≠ w) (hvu : v ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hxu : x ≠ u) : namedCorner v x ∈ polygonSide v w u := by
  refine ⟨sum_namedCorner hxv.symm, fun i => ?_, ?_, ?_, ?_⟩
  · unfold namedCorner; split_ifs <;> norm_num
  · simp [namedCorner]
  · simp [namedCorner, hvw.symm, hxw.symm]
  · simp [namedCorner, hvu.symm, hxu.symm]

/-- A side of the truncation polygon consists of old points and of new points. -/
theorem mem_polygon_of_mem_side {v : Fin 5} {j : Fin 2} {k : Fin 3} {y : Fin 5 → ℝ}
    (h : y ∈ polygonSide v (missedOld j) (missedNew k)) :
    y ∈ polygon IsOldPoint v ∧ y ∈ polygon IsNewPoint v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨⟨h1, h2, ?_⟩, h3⟩, ⟨h1, h2, ?_⟩, h3⟩
  · fin_cases j
    exacts [.inr h4, .inl h4]
  · fin_cases k
    exacts [.inl h5, .inr (.inl h5), .inr (.inr h5)]

/-- **Angles before and after the move differ by a constant** along the boundary of a truncation
polygon. -/
theorem exists_sub_eq {v : Fin 5} (A : C(polygon IsOldPoint v, ℝ)) (B : C(polygon IsNewPoint v, ℝ))
    (h : ∀ y h1 h2, Circle.exp (A ⟨y, h1⟩) = Circle.exp (B ⟨y, h2⟩)) :
    ∃ d, ∀ j k, v ≠ missedOld j → v ≠ missedNew k →
      Function.extend Subtype.val A 0 (namedDot v (missedOld j) (missedNew k)) -
        Function.extend Subtype.val B 0 (namedDot v (missedOld j) (missedNew k)) = d := by
  set D : (Fin 5 → ℝ) → ℝ := fun y =>
    Function.extend Subtype.val A 0 y - Function.extend Subtype.val B 0 y with hD
  have hside {j : Fin 2} {k : Fin 3} {x y : Fin 5 → ℝ}
      (hx : x ∈ polygonSide v (missedOld j) (missedNew k))
      (hy : y ∈ polygonSide v (missedOld j) (missedNew k)) : D x = D y := by
    have : PreconnectedSpace (polygonSide v (missedOld j) (missedNew k)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_polygonSide _ _ _).isPreconnected
    have e := sub_eq_sub_of_lifts
      (A.comp ⟨fun z : polygonSide v (missedOld j) (missedNew k) =>
        ⟨z.1, (mem_polygon_of_mem_side z.2).1⟩, continuous_subtype_val.subtype_mk _⟩)
      (B.comp ⟨fun z => ⟨z.1, (mem_polygon_of_mem_side z.2).2⟩,
        continuous_subtype_val.subtype_mk _⟩) (fun z => h z.1 _ _) ⟨x, hx⟩ ⟨y, hy⟩
    have ex (z) (hz : z ∈ polygonSide v (missedOld j) (missedNew k)) :
        D z = A ⟨z, (mem_polygon_of_mem_side hz).1⟩ - B ⟨z, (mem_polygon_of_mem_side hz).2⟩ :=
      congrArg₂ (· - ·) (Subtype.val_injective.extend_apply A 0 ⟨z, (mem_polygon_of_mem_side hz).1⟩)
        (Subtype.val_injective.extend_apply B 0 ⟨z, (mem_polygon_of_mem_side hz).2⟩)
    rw [ex x hx, ex y hy]
    simp only [ContinuousMap.comp_apply] at e
    change A ⟨y, _⟩ - A ⟨x, _⟩ = B ⟨y, _⟩ - B ⟨x, _⟩ at e
    linarith
  have hcorner {j : Fin 2} {k : Fin 3} (x : Fin 5) (hj : v ≠ missedOld j) (hk : v ≠ missedNew k)
      (hx : x ≠ v ∧ x ≠ missedOld j ∧ x ≠ missedNew k) :
      D (namedDot v (missedOld j) (missedNew k)) = D (namedCorner v x) :=
    hside (namedDot_mem hj hk (missedOld_ne_missedNew j k))
      (namedCorner_mem hj hk hx.1 hx.2.1 hx.2.2)
  have hex : ∀ a b c e : Fin 5, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ e := by decide
  obtain ⟨j₀, k₀, hj₀, hk₀⟩ :=
    (by decide : ∀ v : Fin 5, ∃ j k, v ≠ missedOld j ∧ v ≠ missedNew k) v
  refine ⟨D (namedDot v (missedOld j₀) (missedNew k₀)), fun j k hj hk => ?_⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := hex v (missedOld j) (missedNew k) (missedNew k₀)
  obtain ⟨y, h5, h6, h7, h8⟩ := hex v (missedOld j) (missedOld j₀) (missedNew k₀)
  calc D (namedDot v (missedOld j) (missedNew k))
      = D (namedCorner v x) := hcorner x hj hk ⟨h1, h2, h3⟩
    _ = D (namedDot v (missedOld j) (missedNew k₀)) := (hcorner x hj hk₀ ⟨h1, h2, h4⟩).symm
    _ = D (namedCorner v y) := hcorner y hj hk₀ ⟨h5, h6, h8⟩
    _ = D (namedDot v (missedOld j₀) (missedNew k₀)) := (hcorner y hj₀ hk₀ ⟨h5, h7, h8⟩).symm

/-- The truncation polygon at a vertex is starlike from the corner at a vertex that lies in all
tetrahedra around it. -/
theorem starConvex_polygon {Q : (Fin 5 → ℝ) → Prop} {Z : Finset (Fin 5)} (hQ : ∀ y, Q y ↔
      ∑ i, y i = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 2 / 3) ∧ ∃ i ∈ Z, y i = 0) {v w : Fin 5} (hwv : w ≠ v)
    (hw : w ∉ Z) (hZ : ∃ i ∈ Z, i ≠ v) : namedCorner v w ∈ polygon Q v ∧
      StarConvex ℝ (namedCorner v w) (polygon Q v) := by
  have hsub {i : Fin 5} (hi : i ∈ Z) : polygonSide v i i ⊆ polygon Q v := fun y hy =>
    ⟨(hQ y).2 ⟨hy.1, hy.2.1, i, hi, hy.2.2.2.1⟩, hy.2.2.1⟩
  have hmem {i : Fin 5} (hi : i ∈ Z) (hiv : i ≠ v) : namedCorner v w ∈ polygonSide v i i :=
    have hwi : w ≠ i := by rintro rfl; exact hw hi
    namedCorner_mem hiv.symm hiv.symm hwv hwi hwi
  obtain ⟨i, hi, hiv⟩ := hZ
  refine ⟨hsub hi (hmem hi hiv), fun y hy a b ha hb hab => ?_⟩
  obtain ⟨h1, h2, j, hj, h3⟩ := (hQ y).1 hy.1
  have hjv : j ≠ v := by rintro rfl; norm_num [hy.2] at h3
  exact hsub hj (convex_polygonSide v j j (hmem hj hjv) ⟨h1, h2, hy.2, h3, h3⟩ ha hb hab)

/-- Angles on a truncation polygon before the move. -/
theorem exists_lift_old (v : Fin 5) (g : C(polygon IsOldPoint v, Circle)) :
    ∃ θ : C(polygon IsOldPoint v, ℝ), ∀ x, Circle.exp (θ x) = g x := by
  obtain ⟨w, hwv, hw, hZ⟩ := (by decide : ∀ v : Fin 5, ∃ w, w ≠ v ∧ w ∉ ({0, 4} : Finset (Fin 5)) ∧
    ∃ i ∈ ({0, 4} : Finset (Fin 5)), i ≠ v) v
  obtain ⟨h1, h2⟩ := starConvex_polygon (Q := IsOldPoint) (by simp [IsOldPoint]) hwv hw hZ
  exact exists_lift_of_starConvex h2 h1 g

/-- Angles on a truncation polygon after the move. -/
theorem exists_lift_new (v : Fin 5) (g : C(polygon IsNewPoint v, Circle)) :
    ∃ θ : C(polygon IsNewPoint v, ℝ), ∀ x, Circle.exp (θ x) = g x := by
  obtain ⟨w, hwv, hw, hZ⟩ := (by decide : ∀ v : Fin 5, ∃ w, w ≠ v ∧
    w ∉ ({1, 2, 3} : Finset (Fin 5)) ∧ ∃ i ∈ ({1, 2, 3} : Finset (Fin 5)), i ≠ v) v
  obtain ⟨h1, h2⟩ := starConvex_polygon (Q := IsNewPoint) (by simp [IsNewPoint]) hwv hw hZ
  exact exists_lift_of_starConvex h2 h1 g

section

variable {M : Type u} [TopologicalSpace M] {T T' : GluedTetrahedra M} (m : TwoThreeMove T T')
  {S : Set M}

/-- The flux through a side of an old truncation triangle, by the names of the vertices. -/
def oldFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (j : Fin 2) (v w : Fin 5) : ℝ :=
  if v = missedOld j ∨ w = missedOld j then 0
  else φ (m.oldTet j) (m.oldVertex j v) (m.oldVertex j w)

/-- The flux through a side of a new truncation triangle, by the names of the vertices. -/
def newFlux (φ : T'.Tet → Fin 4 → Fin 4 → ℤ) (k : Fin 3) (v w : Fin 5) : ℝ :=
  if v = missedNew k ∨ w = missedNew k then 0
  else φ (m.newTet k) (m.newVertex k v) (m.newVertex k w)

/-- The point of the truncation polygon with given coordinates in an old tetrahedron. -/
def oldIn (j : Fin 2) (a : Fin 4) : C(trianglePoints a, polygon IsOldPoint (m.oldLabel j a)) where
  toFun x := ⟨oldWeight m j ⟨x.1, trianglePoints_subset_truncated _ a x.2⟩,
    isOldPoint_oldWeight m j _, (oldWeight_oldLabel m j _ a).trans x.2.2⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_oldWeight m j).comp
    (continuous_subtype_val.subtype_mk _)) _

/-- The point of the truncation polygon with given coordinates in a new tetrahedron. -/
def newIn (k : Fin 3) (a : Fin 4) : C(trianglePoints a, polygon IsNewPoint (m.newLabel k a)) where
  toFun x := ⟨newWeight m k ⟨x.1, trianglePoints_subset_truncated _ a x.2⟩,
    isNewPoint_newWeight m k _, (newWeight_newLabel m k _ a).trans x.2.2⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_newWeight m k).comp
    (continuous_subtype_val.subtype_mk _)) _

/-- The midpoint of a side of an old truncation triangle. -/
theorem oldIn_midDot (j : Fin 2) {a b : Fin 4} (h : b ≠ a) :
    (oldIn m j a (midDot a b)).1 = namedDot (m.oldLabel j a) (m.oldLabel j b) (missedOld j) := by
  funext i
  obtain rfl | ⟨c, rfl⟩ := eq_missedOld_or_exists_oldLabel m j i
  · simp [oldIn, namedDot, (m.oldLabel_ne j a).symm]
  · simp [oldIn, namedDot, midDot, h, (m.oldLabel_injective j).eq_iff, m.oldLabel_ne]

/-- The midpoint of a side of a new truncation triangle. -/
theorem newIn_midDot (k : Fin 3) {a b : Fin 4} (h : b ≠ a) :
    (newIn m k a (midDot a b)).1 = namedDot (m.newLabel k a) (m.newLabel k b) (missedNew k) := by
  funext i
  obtain rfl | ⟨c, rfl⟩ := eq_missedNew_or_exists_newLabel m k i
  · simp [newIn, namedDot, (m.newLabel_ne k a).symm]
  · simp [newIn, namedDot, midDot, h, (m.newLabel_injective k).eq_iff, m.newLabel_ne]

/-- The points of an old truncation triangle, by weights in the bipyramid. -/
theorem surfaceMap_oldTet (j : Fin 2) (a : Fin 4) (x : trianglePoints a) :
    surfaceMap T ⟨(m.oldTet j, a), x⟩ =
      T.homeo (landOld m ⟨oldIn m j a x, (oldIn m j a x).2.1⟩) := by
  rw [landOld_eq m _ j (oldWeight_missed m j _)]
  exact congrArg (fun z => T.homeo (Quot.mk _ (Sigma.mk (m.oldTet j) z)))
    (Subtype.ext (funext fun c => (oldWeight_oldLabel m j
      ⟨x.1, trianglePoints_subset_truncated _ a x.2⟩ c).symm))

/-- The points of a new truncation triangle, by weights in the bipyramid. -/
theorem surfaceMap_newTet (k : Fin 3) (a : Fin 4) (x : trianglePoints a) :
    surfaceMap T' ⟨(m.newTet k, a), x⟩ =
      T'.homeo (landNew m ⟨newIn m k a x, (newIn m k a x).2.1⟩) := by
  rw [landNew_eq m _ k (newWeight_missed m k _)]
  exact congrArg (fun z => T'.homeo (Quot.mk _ (Sigma.mk (m.newTet k) z)))
    (Subtype.ext (funext fun c => (newWeight_newLabel m k
      ⟨x.1, trianglePoints_subset_truncated _ a x.2⟩ c).symm))

/-- A sum over the vertices of an old tetrahedron, by names. -/
theorem sum_oldFlux {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (j : Fin 2) (F : Fin 5 → Fin 5 → ℝ) :
    ∑ a, ∑ b, (φ (m.oldTet j) a b : ℝ) * F (m.oldLabel j a) (m.oldLabel j b) =
      ∑ v, ∑ w, oldFlux m φ j v w * F v w := by
  rw [← sum_oldLabel m j (by simp [oldFlux])]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_oldLabel m j (by simp [oldFlux])]
  refine sum_congr rfl fun b _ => ?_
  simp [oldFlux, m.oldLabel_ne, m.oldVertex_oldLabel]

/-- A sum over the vertices of a new tetrahedron, by names. -/
theorem sum_newFlux {φ : T'.Tet → Fin 4 → Fin 4 → ℤ} (k : Fin 3) (F : Fin 5 → Fin 5 → ℝ) :
    ∑ a, ∑ b, (φ (m.newTet k) a b : ℝ) * F (m.newLabel k a) (m.newLabel k b) =
      ∑ v, ∑ w, newFlux m φ k v w * F v w := by
  rw [← sum_newLabel m k (by simp [newFlux])]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_newLabel m k (by simp [newFlux])]
  refine sum_congr rfl fun b _ => ?_
  simp [newFlux, m.newLabel_ne, m.newVertex_newLabel]

/-- The fluxes through the common triangle of the two old tetrahedra are opposite. -/
theorem oldFlux_inner {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles) (i j : Fin 2)
    (v : Fin 5) : oldFlux m φ i v (missedOld j) = -oldFlux m φ j v (missedOld i) := by
  have key (v : Fin 5) : oldFlux m φ 0 v (missedOld 1) = -oldFlux m φ 1 v (missedOld 0) := by
    unfold oldFlux
    by_cases h0 : v = missedOld 0
    · simp [h0, hφ.1]
    by_cases h1 : v = missedOld 1
    · simp [h1, hφ.1]
    have hv := m.oldLabel_oldVertex h0
    have hp := m.oldLabel_oldVertex (show missedOld 1 ≠ missedOld 0 by decide)
    obtain ⟨n1, n2⟩ := m.neighbourSide_inner hp
    have hne : m.oldVertex 0 v ≠ m.oldVertex 0 (missedOld 1) := fun e => h1 (by
      rw [← hv, e, hp])
    have := flux_neighbourSide hφ (m.oldTet 0) hne
    rw [n1] at this
    have e : T.gluingPerm (m.oldTet 0) (m.oldVertex 0 (missedOld 1)) (m.oldVertex 0 v) =
        m.oldVertex 1 v := m.oldLabel_injective 1 (by
      rw [n2 _ hne, hv, m.oldLabel_oldVertex h1])
    rw [e] at this
    rw [if_neg (by simp [h0]; decide), if_neg (by simp [h1]; decide)]
    exact (neg_eq_iff_eq_neg.2 (by exact_mod_cast this)).symm
  fin_cases i <;> fin_cases j
  · simp [oldFlux]
  · exact key v
  · exact (neg_eq_iff_eq_neg.2 (key v)).symm
  · simp [oldFlux]

/-- The fluxes through a common triangle of two new tetrahedra are opposite. -/
theorem newFlux_inner {φ : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T'.peripheralCycles) (k l : Fin 3)
    (v : Fin 5) : newFlux m φ k v (missedNew l) = -newFlux m φ l v (missedNew k) := by
  unfold newFlux
  by_cases hkl : k = l
  · simp [hkl]
  have hn : missedNew l ≠ missedNew k := fun e => hkl (missedNew_injective e).symm
  by_cases h0 : v = missedNew k
  · simp [h0, hφ.1]
  by_cases h1 : v = missedNew l
  · simp [h1, hφ.1]
  have hv := m.newLabel_newVertex h0
  have hp := m.newLabel_newVertex hn
  obtain ⟨n1, n2⟩ := m.neighbourSide_newTet hkl hp
  have hne : m.newVertex k v ≠ m.newVertex k (missedNew l) := fun e => h1 (by
    rw [← hv, e, hp])
  have := flux_neighbourSide hφ (m.newTet k) hne
  rw [n1] at this
  have e : T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l)) (m.newVertex k v) =
      m.newVertex l v := m.newLabel_injective l (by
    rw [n2 _ hne, hv, m.newLabel_newVertex h1])
  have e' : T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l))
      (m.newVertex k (missedNew l)) = m.newVertex l (missedNew k) := m.newLabel_injective l (by
    rw [newLabel_gluingPerm m hkl hp, if_pos rfl, m.newLabel_newVertex hn.symm])
  rw [e, e'] at this
  rw [if_neg (by simp [h0, hn]), if_neg (by simp [h1, hn.symm])]
  exact (neg_eq_iff_eq_neg.2 (by exact_mod_cast this)).symm

/-- The fluxes of an old truncation triangle add up to zero. -/
theorem sum_oldFlux_eq_zero {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (j : Fin 2) (v : Fin 5) : ∑ w, oldFlux m φ j v w = 0 := by
  by_cases h : v = missedOld j
  · simp [oldFlux, h]
  obtain ⟨a, rfl⟩ := (eq_missedOld_or_exists_oldLabel m j v).resolve_left h
  rw [← sum_oldLabel m j (by simp [oldFlux])]
  simp only [oldFlux, m.oldLabel_ne, m.oldVertex_oldLabel, or_self, if_false]
  exact_mod_cast hφ.2.1 (m.oldTet j) a

/-- **Cycles that agree outside the bipyramid of a 2–3 move have the same displacements.** -/
theorem displacementOn_eq (hI : ∀ t a, T.ideal t a) (hI' : ∀ t a, T'.ideal t a)
    (hS : T.truncationSurface = S) (hS' : T'.truncationSurface = S) (ℓ : C(S, Circle))
    (hkeep : ∀ (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a : Fin 4) (x : trianglePoints a),
      surfaceMap T' ⟨((m.keep t).1, a), x⟩ = surfaceMap T ⟨(t.1, a), x⟩)
    (houter : ∀ y h h', T'.homeo (landNew m ⟨y, h'⟩) = T.homeo (landOld m ⟨y, h⟩))
    {φ : T.peripheralCycles} {φ' : T'.peripheralCycles}
    (h : ∀ t a b, φ'.1 (m.keep t).1 a b = φ.1 t.1 a b)
    (h' : ∀ j k v, v ≠ missedOld j → v ≠ missedNew k →
      φ'.1 (m.newTet k) (m.newVertex k v) (m.newVertex k (missedOld j)) =
        φ.1 (m.oldTet j) (m.oldVertex j v) (m.oldVertex j (missedNew k))) :
    displacementOn ℓ (chainClass S (T'.peripheralChain (ContinuousMap.id M) φ'.1)) =
      displacementOn ℓ (chainClass S (T.peripheralChain (ContinuousMap.id M) φ.1)) := by
  classical
  have hm (p) : surfaceMap T p ∈ S := hS ▸ surfaceMap_mem p (hI _ _)
  have hm' (p) : surfaceMap T' p ∈ S := hS' ▸ surfaceMap_mem p (hI' _ _)
  have hold (v) (y : polygon IsOldPoint v) : T.homeo (landOld m ⟨y.1, y.2.1⟩) ∈ S := by
    obtain ⟨j, hj⟩ := exists_missedOld ⟨y.1, y.2.1⟩
    obtain ⟨a, rfl⟩ := (eq_missedOld_or_exists_oldLabel m j v).resolve_left fun e => by
      norm_num [← e, y.2.2] at hj
    rw [← hS, landOld_eq m _ j hj]
    exact ⟨m.oldTet j, a, _, hI _ _, y.2.2, rfl⟩
  have hnew (v) (y : polygon IsNewPoint v) : T'.homeo (landNew m ⟨y.1, y.2.1⟩) ∈ S := by
    obtain ⟨k, hk⟩ := exists_missedNew ⟨y.1, y.2.1⟩
    obtain ⟨a, rfl⟩ := (eq_missedNew_or_exists_newLabel m k v).resolve_left fun e => by
      norm_num [← e, y.2.2] at hk
    rw [← hS', landNew_eq m _ k hk]
    exact ⟨m.newTet k, a, _, hI' _ _, y.2.2, rfl⟩
  choose κ hκ using fun (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (a : Fin 4) =>
    exists_lift_trianglePoints a (ℓ.comp ⟨fun x => ⟨surfaceMap T ⟨(t.1, a), x⟩, hm _⟩,
      (triangleMap T t.1 a).continuous.subtype_mk _⟩)
  choose A hA using fun v => exists_lift_old v (ℓ.comp ⟨fun y => ⟨_, hold v y⟩,
    (T.homeo.continuous.comp ((continuous_landOld m).comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩)
  choose B hB using fun v => exists_lift_new v (ℓ.comp ⟨fun y => ⟨_, hnew v y⟩,
    (T'.homeo.continuous.comp ((continuous_landNew m).comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩)
  let θ (t : T.Tet) (a : Fin 4) : C(trianglePoints a, ℝ) := (m.oldTetEquiv.symm t).elim
    (fun t => κ t a) fun i => (A (m.oldLabel i.rev a)).comp (oldIn m i.rev a)
  let θ' (t : T'.Tet) (a : Fin 4) : C(trianglePoints a, ℝ) := (m.newTetEquiv.symm t).elim
    (fun t => κ t a) fun k => (B (m.newLabel k a)).comp (newIn m k a)
  have hθ (t a x) : Circle.exp (θ t a x) = ℓ ⟨surfaceMap T ⟨(t, a), x⟩, hm _⟩ := by
    obtain ⟨t | i, rfl⟩ := m.oldTetEquiv.surjective t
    · simp only [θ, Equiv.symm_apply_apply, Sum.elim_inl]
      exact hκ t a x
    · simp only [θ, Equiv.symm_apply_apply, Sum.elim_inr]
      exact (hA _ _).trans (congrArg ℓ (Subtype.ext (surfaceMap_oldTet m i.rev a x).symm))
  have hθ' (t a x) : Circle.exp (θ' t a x) = ℓ ⟨surfaceMap T' ⟨(t, a), x⟩, hm' _⟩ := by
    obtain ⟨t | k, rfl⟩ := m.newTetEquiv.surjective t
    · simp only [θ', Equiv.symm_apply_apply, Sum.elim_inl]
      exact (hκ t a x).trans (congrArg ℓ (Subtype.ext (hkeep t a x).symm))
    · simp only [θ', Equiv.symm_apply_apply, Sum.elim_inr]
      exact (hB _ _).trans (congrArg ℓ (Subtype.ext (surfaceMap_newTet m k a x).symm))
  rw [displacementOn_peripheralChain hI' hm' hS' ℓ θ' hθ',
    displacementOn_peripheralChain hI hm hS ℓ θ hθ]
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  rw [← m.newTetEquiv.sum_comp, ← m.oldTetEquiv.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have e1 : ∑ i, ∑ a, ∑ b, (φ.1 (m.oldTetEquiv (.inr i)) a b : ℝ) *
      θ (m.oldTetEquiv (.inr i)) a (midDot a b) = ∑ j, ∑ v, ∑ w, oldFlux m φ.1 j v w *
        Function.extend Subtype.val (A v) 0 (namedDot v w (missedOld j)) := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (Equiv.sum_comp Fin.revPerm fun j => ∑ v, ∑ w,
      oldFlux m φ.1 j v w * Function.extend Subtype.val (A v) 0 (namedDot v w (missedOld j)))
    refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
      (sum_oldFlux m i.rev fun v w =>
        Function.extend Subtype.val (A v) 0 (namedDot v w (missedOld i.rev)))
    by_cases hab : b = a
    · rw [hab, φ.2.1, φ.2.1]
      simp
    · rw [← oldIn_midDot m i.rev hab, Subtype.val_injective.extend_apply]
      simp only [θ, Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
  have e2 : ∑ k, ∑ a, ∑ b, (φ'.1 (m.newTetEquiv (.inr k)) a b : ℝ) *
      θ' (m.newTetEquiv (.inr k)) a (midDot a b) = ∑ k, ∑ v, ∑ w, newFlux m φ'.1 k v w *
        Function.extend Subtype.val (B v) 0 (namedDot v w (missedNew k)) := by
    refine sum_congr rfl fun k _ => Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
      (sum_newFlux m k fun v w =>
        Function.extend Subtype.val (B v) 0 (namedDot v w (missedNew k)))
    by_cases hab : b = a
    · rw [hab, φ'.2.1, φ'.2.1]
      simp
    · rw [← newIn_midDot m k hab, Subtype.val_injective.extend_apply]
      simp only [θ', Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
  rw [e1, e2]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) ?_
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [θ, θ', Equiv.symm_apply_apply, Sum.elim_inl]
    exact congrArg (fun z : ℤ => (z : ℝ) * κ t a (midDot a b)) (h t a b)
  · refine (sum_bipyramid_eq (oldFlux_inner m φ.2) (newFlux_inner m φ'.2) (fun j k v => ?_)
      (fun j k v hv => ?_) (sum_oldFlux_eq_zero m φ.2) fun v => ?_).symm
    · unfold newFlux oldFlux
      by_cases h0 : v = missedOld j
      · simp [h0, φ'.2.1]
      by_cases h1 : v = missedNew k
      · simp [h1, φ.2.1]
      · rw [if_neg (by simp [h1, missedOld_ne_missedNew]),
          if_neg (by simp [h0, (missedOld_ne_missedNew _ _).symm]), h' j k v h0 h1]
    · rcases hv with rfl | rfl <;> simp [oldFlux, φ.2.1]
    · exact exists_sub_eq (A v) (B v) fun y h1 h2 => (hA v ⟨y, h1⟩).trans
        ((congrArg ℓ (Subtype.ext (houter y h1.1 h2.1).symm)).trans (hB v ⟨y, h2⟩).symm)

end

end SpineCalculus.TwoThree

end
