/-
Lifts of itineraries to the universal cover and their cusps.
-/
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.FareySet.SurfaceLift
import Canon.Lemmas.MarkedSurface.ArcCurve.Returns

/-!
# Lifted itineraries

Let an ideal triangulation of the complement of the marked points be lifted to a Farey set.  The
faces of an itinerary lift to a chain of triangles, consecutive ones having the crossed side in
common, and the curve of the itinerary lifts through the chain from a vertex of the first to a
vertex of the last.  Without returning pieces these two cusps are different and no lifted edge
joins them; about a monogon they are equal.

## Main results

* `FareySet.IdealTriangulation.exists_adjacent_liftedFace`: the lifted face across a side.
* `MarkedSurface.Itinerary.exists_liftedFaces`: the chain.
* `MarkedSurface.Itinerary.exists_isLiftedArc`: the lift of the curve.
* `MarkedSurface.Itinerary.label_eq_none_of_forall_not_returns`,
  `MarkedSurface.Itinerary.eq_of_isMonogon`: the cusps at its ends.
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc
open scoped unitInterval

namespace Surface.TriangleDisc

open Classical in
/-- The point of the ideal triangle over a point of the closed disc other than the corners. -/
noncomputable def toTriangle (z : ℂ) : idealTriangle :=
  if h : coord z ∈ idealTriangle then ⟨coord z, h⟩
  else ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩

/-- The coordinates of the point of the triangle. -/
theorem coe_toTriangle {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ range corner) :
    ((toTriangle z : idealTriangle) : Fin 3 → ℝ) = coord z := by
  rw [toTriangle, dif_pos (coord_mem_idealTriangle hz.1 hz.2)]

/-- The point of the triangle depends continuously on that of the disc. -/
theorem continuousOn_toTriangle : ContinuousOn toTriangle (closedBall (0 : ℂ) 1 \ range corner) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuous_coord.continuousOn.congr fun _ hz => coe_toTriangle hz)

/-- A point of an open side goes to the point of the side of the triangle. -/
theorem toTriangle_sideArc (k : Fin 3) (t : Ioo (0 : ℝ) 1) :
    toTriangle (sideArc k t) = FareySet.sideArc k t :=
  Subtype.ext ((coe_toTriangle ⟨sphere_subset_closedBall
    (sideArc_mem_sphere k (Ioo_subset_Icc_self t.2)),
      sideArc_notMem_range_corner k t.2.1 t.2.2⟩).trans (coord_sideArc k t))

/-- Near a corner the points of the triangle run into that vertex. -/
theorem tendsto_toTriangle (i : Fin 3) :
    Tendsto toTriangle (𝓝[closedBall (0 : ℂ) 1 \ range corner] corner i)
      (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1)) := by
  rw [tendsto_comap_iff]
  have h : Tendsto (fun z => coord z i) (𝓝[closedBall (0 : ℂ) 1 \ range corner] corner i)
      (𝓝 1) := by
    have h' := ((continuous_apply i).comp continuous_coord).continuousWithinAt
      (s := closedBall (0 : ℂ) 1 \ range corner) (x := corner i)
    simpa [ContinuousWithinAt, Function.comp_def, coord_corner] using h'
  exact h.congr' (eventually_nhdsWithin_of_forall fun z hz =>
    (congrFun (coe_toTriangle hz) i).symm)

end Surface.TriangleDisc

/-- A map which on each of finitely many closed pieces of a line coordinate agrees with a
continuous map is continuous. -/
theorem continuous_of_forall_mem_Icc_natCast {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] {φ : Y → ℝ} (hφ : Continuous φ) {n : ℕ}
    (hφI : ∀ y, φ y ∈ Icc (0 : ℝ) (n + 1)) {g : Y → X} {h : ℕ → ℝ → X} {D : ℕ → Set ℝ}
    (hh : ∀ j ≤ n, ContinuousOn (h j) (D j))
    (hg : ∀ j ≤ n, ∀ y, φ y ∈ Icc (j : ℝ) (j + 1) → φ y - j ∈ D j ∧ g y = h j (φ y - j)) :
    Continuous g := by
  refine (locallyFinite_of_finite fun j : Fin (n + 1) =>
    φ ⁻¹' Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1)).continuous
    (eq_univ_of_forall fun y => ?_) (fun j => isClosed_Icc.preimage hφ) fun j => ?_
  · obtain ⟨h0, h1⟩ := hφI y
    refine mem_iUnion.2 ⟨⟨min ⌊φ y⌋₊ n, by omega⟩, ?_, ?_⟩
    · exact le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le h0)
    · rcases le_total ⌊φ y⌋₊ n with h | h
      · simp only [min_eq_left h]
        exact (Nat.lt_floor_add_one (φ y)).le
      · simp only [min_eq_right h]
        exact h1
  · exact (((hh j (Nat.le_of_lt_succ j.2)).comp (hφ.sub continuous_const).continuousOn
      fun y hy => (hg j (Nat.le_of_lt_succ j.2) y hy).1).congr fun y hy =>
        (hg j (Nat.le_of_lt_succ j.2) y hy).2)

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} (U : IdealTriangulation G p cusp ι) {m : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin m) ι} {π : C × C × C → Fin m × Fin 3}

/-- The cusps of a lifted face over a face, in the order of its corners. -/
def IsLiftedFace (π : C × C × C → Fin m × Fin 3) (f : Fin m) (c : Fin 3 → C) : Prop :=
  ∀ k, IsCorner U.label (c k) (c (k + 1)) (c (k + 2)) ∧ π (c k, c (k + 1), c (k + 2)) = (f, k)

variable {U}

/-- A corner gives its lifted face. -/
theorem exists_isLiftedFace_of_isCorner (hπ : IsCornerMap G U.label T₀.side π) {v x y : C}
    (h : IsCorner U.label v x y) {f : Fin m} {k : Fin 3} (hk : π (v, x, y) = (f, k)) :
    ∃ c, U.IsLiftedFace π f c ∧ c k = v ∧ c (k + 1) = x ∧ c (k + 2) = y := by
  have hn : ∀ {a b d : C}, IsCorner U.label a b d → IsCorner U.label b d a := fun h' =>
    ⟨h'.1.cyclic_left, h'.2.2.1, h'.2.2.2, h'.2.1⟩
  have e : π (x, y, v) = (f, k + 1) := by rw [hπ.rotate v x y h, hk]
  have e' : π (y, v, x) = (f, k + 2) := by
    rw [hπ.rotate x y v (hn h), e, add_assoc]
    rfl
  refine ⟨fun j => if j = k then v else if j = k + 1 then x else y, fun j => ?_, ?_, ?_, ?_⟩
  · fin_cases k <;> fin_cases j <;>
      first
      | exact ⟨h, hk⟩
      | exact ⟨hn h, e⟩
      | exact ⟨hn (hn h), e'⟩
  all_goals fin_cases k <;> simp

/-- Every face has a lifted face. -/
theorem exists_isLiftedFace (hπ : IsCornerMap G U.label T₀.side π) (f : Fin m) :
    ∃ c, U.IsLiftedFace π f c := by
  obtain ⟨v, x, y, h, hk⟩ := hπ.surj (f, 0)
  obtain ⟨c, hc, -⟩ := exists_isLiftedFace_of_isCorner hπ h hk
  exact ⟨c, hc⟩

/-- Two vertices of a lifted face are different. -/
theorem IsLiftedFace.ne {f : Fin m} {c : Fin 3 → C} (hc : U.IsLiftedFace π f c) (k : Fin 3) :
    c k ≠ c (k + 1) :=
  (hc k).1.ne_fst_snd

/-- **The lifted face across a side.**  Over a side glued to a side of a face, a lifted face has
a neighbour over the other face, which has the two cusps of the side in the opposite order. -/
theorem exists_adjacent_liftedFace (hπ : IsCornerMap G U.label T₀.side π) {f g : Fin m}
    {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (hside : T₀.side f k = T₀.side g l) {c : Fin 3 → C}
    (hc : U.IsLiftedFace π f c) :
    ∃ c', U.IsLiftedFace π g c' ∧ c' l = c (k + 1) ∧ c' (l + 1) = c k := by
  obtain ⟨v, x, y, h, hk⟩ := hπ.surj (g, l)
  have hl : U.label s(v, x) = U.label s(c k, c (k + 1)) := by
    rw [hπ.label_eq v x y h, hπ.label_eq _ _ _ (hc k).1, hk, (hc k).2, hside]
  obtain ⟨h', hh'⟩ := U.exists_smul_eq s(v, x) s(c k, c (k + 1)) _ (hπ.label_eq v x y h)
    (hl.symm.trans (hπ.label_eq v x y h))
  have hcor : IsCorner U.label (h' • v) (h' • x) (h' • y) :=
    ⟨(have := U.isFareyAction; (sbtw_smul_iff h').2 h.1),
      by rw [← Sym2.map_mk (fun z => h' • z), U.label_smul]; exact h.2.1,
      by rw [← Sym2.map_mk (fun z => h' • z), U.label_smul]; exact h.2.2.1,
      by rw [← Sym2.map_mk (fun z => h' • z), U.label_smul]; exact h.2.2.2⟩
  have hk' : π (h' • v, h' • x, h' • y) = (g, l) :=
    ((hπ.eq_iff v x y _ _ _ h hcor).2 ⟨h', rfl⟩).symm.trans hk
  rw [Sym2.map_mk, Sym2.eq_iff] at hh'
  rcases hh' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine absurd ?_ hne
    rw [← hk', ← (hc k).2]
    rw [e1, e2] at hcor ⊢
    rw [hcor.unique U.not_crosses (hc k).1]
  · obtain ⟨c', hc', h0, h1, -⟩ := exists_isLiftedFace_of_isCorner hπ hcor hk'
    exact ⟨c', hc', h0.trans e1, h1.trans e2⟩

/-- A lifted face carries a lift of the face. -/
theorem IsLiftedFace.exists_lift (hL : HasFaceLifts p cusp U.label T₀ π) {f : Fin m}
    {c : Fin 3 → C} (hc : U.IsLiftedFace π f c) :
    ∃ L : idealTriangle → E, Continuous L ∧ (∀ z, p (L z) = T₀.faceMap f z) ∧
      ∀ i, Tendsto L (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1)) (cusp (c i)) := by
  obtain ⟨L, hLc, hp, h0, h1, h2⟩ := hL _ _ _ (hc 0).1
  rw [(hc 0).2] at hp h0 h1 h2
  refine ⟨L, hLc, hp, fun i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2]

/-- The lifts of two adjacent lifted faces agree on their common side. -/
theorem lift_sideArc_eq {f g : Fin m} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hside : T₀.side f k = T₀.side g l) {c c' : Fin 3 → C} (hc : U.IsLiftedFace π f c)
    (hl : c' l = c (k + 1)) (hl' : c' (l + 1) = c k) {L L' : idealTriangle → E}
    (hL : Continuous L) (hL' : Continuous L') (hp : ∀ z, p (L z) = T₀.faceMap f z)
    (hp' : ∀ z, p (L' z) = T₀.faceMap g z)
    (hv : ∀ i, Tendsto L (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1)) (cusp (c i)))
    (hv' : ∀ i, Tendsto L' (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1))
      (cusp (c' i)))
    (t : Ioo (0 : ℝ) 1) :
    L (FareySet.sideArc k t) =
      L' (FareySet.sideArc l ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩) := by
  let rev : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun s =>
    ⟨1 - s, by linarith [s.2.2], by linarith [s.2.1]⟩
  have hrev : Continuous rev := by fun_prop
  have hrev0 : Tendsto rev (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 1)) := by
    rw [tendsto_comap_iff]
    exact ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) 1 (by simp)).comp tendsto_comap
  have hrev1 : Tendsto rev (comap Subtype.val (𝓝 1)) (comap Subtype.val (𝓝 0)) := by
    rw [tendsto_comap_iff]
    exact ((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (by simp)).comp tendsto_comap
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
  obtain ⟨h, hh⟩ := U.exists_smul_eq_lift
    (L := fun s => L (FareySet.sideArc k s)) (L' := fun s => L' (FareySet.sideArc l (rev s)))
    (hL.comp (FareySet.continuous_sideArc k))
    (hL'.comp ((FareySet.continuous_sideArc l).comp hrev)) fun s => by
      rw [hp, hp']
      exact ((T₀.isSidePoint_faceMap_sideAt f k s.2.1 s.2.2).opposite hne hside).eq
        (T₀.isSidePoint_faceMap_sideAt g l (by linarith [s.2.2]) (by linarith [s.2.1]))
  have := neBot_comap_zero
  have := neBot_comap_one
  have := U.isFareyAction
  have h0 : h • c k = c k := (U.eq_of_tendsto_cusp ((U.tendsto_smul_cusp h
    ((hv k).comp (FareySet.tendsto_sideArc_zero k))).congr hh)
      ((hv' (l + 1)).comp ((FareySet.tendsto_sideArc_one l).comp hrev0))).trans hl'
  have h1 : h • c (k + 1) = c (k + 1) := (U.eq_of_tendsto_cusp ((U.tendsto_smul_cusp h
    ((hv (k + 1)).comp (FareySet.tendsto_sideArc_one k))).congr hh)
      ((hv' l).comp ((FareySet.tendsto_sideArc_zero l).comp hrev1))).trans hl
  have h2 := hh t
  rw [IsFareyAction.eq_one_of_smul_eq h _ _ (hc.ne k) h0 h1, one_smul] at h2
  exact h2

end FareySet.IdealTriangulation

namespace MarkedSurface.Itinerary

variable {K : Type*} [TopologicalSpace K] {P : Set K}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}
  {U : FareySet.IdealTriangulation G p cusp ι} {m : ℕ}
  {T₀ : Surface.IdealTriangulation {x : K // x ∉ P} (Fin m) ι}
  {π : C × C × C → Fin m × Fin 3} (Q : Itinerary T₀)

/-- **The chain of lifted faces of an itinerary.** -/
theorem exists_liftedFaces (hπ : FareySet.IdealTriangulation.IsCornerMap G U.label T₀.side π) :
    ∃ c : ℕ → Fin 3 → C, (∀ j ≤ Q.n, U.IsLiftedFace π (Q.face j) (c j)) ∧
      ∀ j < Q.n, ∀ (k l : Fin 3) (t : ℝ), 0 < t → t < 1 → Q.finish j = sideArc k t →
        Q.start (j + 1) = sideArc l (1 - t) →
        c (j + 1) l = c j (k + 1) ∧ c (j + 1) (l + 1) = c j k := by
  suffices key : ∀ i ≤ Q.n, ∃ c : ℕ → Fin 3 → C,
      (∀ j ≤ i, U.IsLiftedFace π (Q.face j) (c j)) ∧
      ∀ j < i, ∀ (k l : Fin 3) (t : ℝ), 0 < t → t < 1 → Q.finish j = sideArc k t →
        Q.start (j + 1) = sideArc l (1 - t) →
        c (j + 1) l = c j (k + 1) ∧ c (j + 1) (l + 1) = c j k from key Q.n le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨c₀, hc₀⟩ := FareySet.IdealTriangulation.exists_isLiftedFace hπ (Q.face 0)
    exact ⟨fun _ => c₀, fun j hj => by rwa [Nat.le_zero.1 hj], fun j hj => absurd hj (by omega)⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc, hlink⟩ := ih (by omega)
    obtain ⟨k, l, t, ht0, ht1, hne, hside, hk, hl⟩ := Q.exists_link i (by omega)
    obtain ⟨c', hc', h0, h1⟩ :=
      FareySet.IdealTriangulation.exists_adjacent_liftedFace hπ hne hside (hc i le_rfl)
    refine ⟨Function.update c (i + 1) c', fun j hj => ?_,
      fun j hj k' l' s hs0 hs1 hk' hl' => ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | h
      · rwa [Function.update_self]
      · rw [Function.update_of_ne h.ne]
        exact hc j (by omega)
    · rw [Function.update_of_ne (by omega : j ≠ i + 1)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
      · obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc hs0 hs1 (hk'.symm.trans hk)
        obtain ⟨rfl, -⟩ :=
          sideArc_eq_sideArc (by linarith) (by linarith) (hl'.symm.trans hl)
        rw [Function.update_self]
        exact ⟨h0, h1⟩
      · rw [Function.update_of_ne (by omega : j + 1 ≠ i + 1)]
        exact hlink j h k' l' s hs0 hs1 hk' hl'

omit [CircularOrder C] in
/-- **The cusps of a monogon are equal.** -/
theorem eq_of_isMonogon (hQ : Q.IsMonogon) {c : ℕ → Fin 3 → C}
    (hlink : ∀ j < Q.n, ∀ (k l : Fin 3) (t : ℝ), 0 < t → t < 1 → Q.finish j = sideArc k t →
      Q.start (j + 1) = sideArc l (1 - t) →
      c (j + 1) l = c j (k + 1) ∧ c (j + 1) (l + 1) = c j k)
    {iₛ iₑ : Fin 3} (hs : Q.start 0 = corner iₛ) (he : Q.finish Q.n = corner iₑ) :
    c 0 iₛ = c Q.n iₑ := by
  obtain ⟨hn, k, l, t, ht0, ht1, -, -, hk, hl, hor⟩ := hQ
  obtain ⟨h1, h2⟩ := hlink 0 (by omega) k l t ht0 ht1 hk hl
  rw [hn] at he ⊢
  have inj : ∀ {i j : Fin 3}, corner i = corner j → i = j := fun {i j} h => by
    by_contra hne
    have h' := congrFun (congrArg coord h) i
    rw [coord_corner, coord_corner, if_pos rfl, if_neg (Ne.symm hne)] at h'
    exact one_ne_zero h'
  rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [inj (hs.symm.trans e1), inj (he.symm.trans e2)]
    exact h2.symm
  · rw [inj (hs.symm.trans e1), inj (he.symm.trans e2)]
    exact h1.symm

/-- **Without returning pieces the cusps are joined by no lifted edge.**  In an itinerary with
crossings and without returning pieces the two cusps are different and their pair has no index,
as it crosses the last crossed side. -/
theorem label_eq_none_of_forall_not_returns (hn : Q.n ≠ 0) (hret : ∀ j ≤ Q.n, ¬ Q.Returns j)
    {c : ℕ → Fin 3 → C} (hc : ∀ j ≤ Q.n, U.IsLiftedFace π (Q.face j) (c j))
    (hlink : ∀ j < Q.n, ∀ (k l : Fin 3) (t : ℝ), 0 < t → t < 1 → Q.finish j = sideArc k t →
      Q.start (j + 1) = sideArc l (1 - t) →
      c (j + 1) l = c j (k + 1) ∧ c (j + 1) (l + 1) = c j k)
    {iₛ iₑ : Fin 3} (hs : Q.start 0 = corner iₛ) (he : Q.finish Q.n = corner iₑ) :
    c 0 iₛ ≠ c Q.n iₑ ∧ U.label s(c 0 iₛ, c Q.n iₑ) = none := by
  have hthree : ∀ i l : Fin 3, i ≠ l → i ≠ l + 1 → i = l + 2 := by decide
  have hmem : ∀ (k : Fin 3), corner k ∈ sideArc k '' Icc (0 : ℝ) 1 ∧
      corner (k + 1) ∈ sideArc k '' Icc (0 : ℝ) 1 := fun k =>
    ⟨⟨0, left_mem_Icc.2 zero_le_one, sideArc_zero k⟩, ⟨1, right_mem_Icc.2 zero_le_one,
      sideArc_one k⟩⟩
  -- the first cusp stays beyond the sides through which the pieces leave
  have key : ∀ j < Q.n, ∃ (k : Fin 3) (t : ℝ), 0 < t ∧ t < 1 ∧ Q.finish j = sideArc k t ∧
      sbtw (c j (k + 1)) (c 0 iₛ) (c j k) := by
    intro j
    induction j with
    | zero =>
      intro h
      obtain ⟨k, l, t, ht0, ht1, -, -, hk, -⟩ := Q.exists_link 0 h
      refine ⟨k, t, ht0, ht1, hk, ?_⟩
      have hik : iₛ = k + 2 := by
        refine hthree iₛ k (fun e => ?_) fun e => ?_ <;>
          refine hret 0 (by omega) ⟨k, ?_, hk ▸ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩⟩ <;> rw [hs, e]
        exacts [(hmem k).1, (hmem k).2]
      rw [hik]
      exact (hc 0 (by omega) k).1.1.cyclic_left
    | succ j ih =>
      intro h
      obtain ⟨k, t, ht0, ht1, hk, hv⟩ := ih (by omega)
      obtain ⟨k₁, l, t₁, -, -, -, -, hk₁, hl⟩ := Q.exists_link j (by omega)
      obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc ht0 ht1 (hk.symm.trans hk₁)
      obtain ⟨h1, h2⟩ := hlink j (by omega) k l t ht0 ht1 hk hl
      obtain ⟨k', l', t', ht0', ht1', -, -, hk', -⟩ := Q.exists_link (j + 1) h
      refine ⟨k', t', ht0', ht1', hk', ?_⟩
      have hcor := (hc (j + 1) (by omega) l).1.1
      rw [← h1, ← h2] at hv
      have hne : k' ≠ l := fun e => hret (j + 1) (by omega)
        ⟨l, hl ▸ ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩,
          hk' ▸ e ▸ ⟨t', ⟨ht0'.le, ht1'.le⟩, rfl⟩⟩
      rcases (show ∀ a b : Fin 3, a ≠ b → a = b + 1 ∨ a = b + 2 by decide) k' l hne with rfl | rfl
      · rw [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]
        exact hcor.cyclic_right.trans_left hv
      · rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
        exact hv.trans_right hcor
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨k, t, ht0, ht1, hk, hv⟩ := key j (by omega)
  obtain ⟨k₁, l, t₁, -, -, -, -, hk₁, hl⟩ := Q.exists_link j (by omega)
  obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc ht0 ht1 (hk.symm.trans hk₁)
  obtain ⟨h1, h2⟩ := hlink j (by omega) k l t ht0 ht1 hk hl
  have hie : iₑ = l + 2 := by
    refine hthree iₑ l (fun e => ?_) fun e => ?_ <;>
      refine hret Q.n le_rfl ⟨l, ?_, ?_⟩
    · rw [hj, hl]
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [he, e]
      exact (hmem l).1
    · rw [hj, hl]
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [he, e]
      exact (hmem l).2
  rw [← h1, ← h2] at hv
  have hcor := hc (j + 1) (by omega) l
  rw [hj, hie]
  refine ⟨fun e => hv.not_sbtw (by rw [e]; exact hcor.1.1.cyclic_left), ?_⟩
  by_contra hsome
  exact U.not_crosses _ _ hcor.1.2.1 (Option.ne_none_iff_isSome.1 hsome)
    ⟨_, _, _, _, rfl, rfl, hv, hcor.1.1.cyclic_left⟩

open Classical in
/-- **The lift of the curve of an itinerary**: it is a path between marked points, simple inside,
whose lift runs from the vertex of the first lifted face at the first corner to the vertex of the
last one at the last corner. -/
theorem exists_isLiftedArc [CompactSpace K] [T2Space K] (hP : P.Finite)
    (hL : FareySet.HasFaceLifts p cusp U.label T₀ π) {c : ℕ → Fin 3 → C}
    (hc : ∀ j ≤ Q.n, U.IsLiftedFace π (Q.face j) (c j))
    (hlink : ∀ j < Q.n, ∀ (k l : Fin 3) (t : ℝ), 0 < t → t < 1 → Q.finish j = sideArc k t →
      Q.start (j + 1) = sideArc l (1 - t) →
      c (j + 1) l = c j (k + 1) ∧ c (j + 1) (l + 1) = c j k)
    {iₛ iₑ : Fin 3} (hs : Q.start 0 = corner iₛ) (he : Q.finish Q.n = corner iₑ) :
    ∃ (γ : I → K) (u : Ioo (0 : ℝ) 1 → E), Continuous γ ∧ range γ = Q.carrier ∧ γ 0 ∈ P ∧
      γ 1 ∈ P ∧
      (∀ s t, γ (FareySet.toUnitInterval s) = γ (FareySet.toUnitInterval t) → s = t) ∧
      FareySet.IsLiftedArc p cusp γ u (c 0 iₛ) (c Q.n iₑ) := by
  -- the parametrised pieces and their lifts
  have hpiece : ∀ j, ∃ β : ℝ → ℂ, j ≤ Q.n → ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧
      β '' Icc 0 1 = Q.arc j ∧ β 0 = Q.start j ∧ β 1 = Q.finish j := by
    intro j
    by_cases hj : j ≤ Q.n
    · obtain ⟨β, h⟩ := Q.isArc j hj
      exact ⟨β, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose β hβ using hpiece
  have hlift : ∀ j, ∃ L : idealTriangle → E, j ≤ Q.n → Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (Q.face j) z) ∧
      ∀ i, Tendsto L (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1))
        (cusp (c j i)) := by
    intro j
    by_cases hj : j ≤ Q.n
    · obtain ⟨L, h⟩ := (hc j hj).exists_lift hL
      exact ⟨L, fun _ => h⟩
    · obtain ⟨L, -⟩ := (hc 0 (Nat.zero_le _)).exists_lift hL
      exact ⟨L, fun h => absurd h hj⟩
  choose L hL' using hlift
  have hball : ∀ j ≤ Q.n, ∀ x ∈ Ioo (0 : ℝ) 1, β j x ∈ ball (0 : ℂ) 1 := by
    intro j hj x hx
    obtain ⟨-, hi, himg, h0, h1⟩ := hβ j hj
    rcases Q.subset_disc j hj (himg ▸ mem_image_of_mem (β j) (Ioo_subset_Icc_self hx))
      with h | h | h
    · exact h
    · exact absurd (hi (Ioo_subset_Icc_self hx) (left_mem_Icc.2 zero_le_one) (h.trans h0.symm))
        hx.1.ne'
    · exact absurd (hi (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) (h.trans h1.symm))
        hx.2.ne
  have hcb : ∀ j ≤ Q.n, ∀ x ∈ Icc (0 : ℝ) 1, β j x ∈ closedBall (0 : ℂ) 1 := fun j hj x hx =>
    Q.arc_subset_closedBall hj ((hβ j hj).2.2.1 ▸ mem_image_of_mem (β j) hx)
  have hnc : ∀ j ≤ Q.n, ∀ x ∈ Icc (0 : ℝ) 1, (j = 0 → 0 < x) → (j = Q.n → x < 1) →
      β j x ∈ closedBall (0 : ℂ) 1 \ range corner := by
    intro j hj x hx h0 h1
    refine ⟨hcb j hj x hx, ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [(hβ j hj).2.2.2.1]
      exact (Q.start_mem_sphere_diff (fun e => (h0 e).false) hj).2
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hβ j hj).2.2.2.2]
      exact (Q.finish_mem_sphere_diff (lt_of_le_of_ne hj fun e => (h1 e).false)).2
    · rintro ⟨i, hi⟩
      have h := mem_ball_zero_iff.1 (hball j hj x ⟨hx0, hx1⟩)
      rw [← hi, norm_corner] at h
      exact h.false
  set N : ℝ := (Q.n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hφI : ∀ t : I, N * (t : ℝ) ∈ Icc (0 : ℝ) (Q.n + 1) := fun t =>
    ⟨mul_nonneg hN0.le t.2.1, mul_le_of_le_one_right hN0.le t.2.2⟩
  let idx : ℝ → ℕ := fun s => min ⌊s⌋₊ Q.n
  have hidx : ∀ j ≤ Q.n, ∀ s ∈ Icc (j : ℝ) (j + 1),
      idx s = j ∨ (j < Q.n ∧ s = j + 1 ∧ idx s = j + 1) := by
    intro j hj s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = j + 1 := by rw [h, ← Nat.cast_succ, Nat.floor_natCast]
      rcases eq_or_lt_of_le hj with rfl | hjn
      · exact Or.inl (by simp [idx, hfl])
      · exact Or.inr ⟨hjn, h, by simp [idx, hfl]; omega⟩
    · have hfl : ⌊s⌋₊ = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hs.1)).2 ⟨hs.1, h⟩
      exact Or.inl (by simp [idx, hfl]; omega)
  have hidx' : ∀ s ∈ Icc (0 : ℝ) (Q.n + 1),
      idx s ≤ Q.n ∧ s ∈ Icc (idx s : ℝ) (idx s + 1) := by
    intro s hs
    refine ⟨min_le_right _ _, le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le hs.1), ?_⟩
    rcases le_total ⌊s⌋₊ Q.n with h | h
    · simp only [idx, min_eq_left h]
      exact (Nat.lt_floor_add_one s).le
    · simp only [idx, min_eq_right h]
      exact hs.2
  -- the curve
  set w : ℝ → K := fun s => discMap T₀ (Q.face (idx s)) (β (idx s) (s - idx s)) with hw
  have hwj : ∀ j ≤ Q.n, ∀ s ∈ Icc (j : ℝ) (j + 1),
      w s = discMap T₀ (Q.face j) (β j (s - j)) := by
    intro j hj s hs
    rcases hidx j hj s hs with h | ⟨hjn, rfl, h⟩
    · simp only [hw, h]
    · simp only [hw, h, Nat.cast_add_one, sub_self, add_sub_cancel_left]
      rw [(hβ (j + 1) hjn).2.2.2.1, (hβ j hj).2.2.2.2, Q.discMap_start_succ hjn]
  set γ : I → K := fun t => w (N * t) with hγdef
  have hγc : Continuous γ :=
    continuous_of_forall_mem_Icc_natCast (D := fun _ => Icc (0 : ℝ) 1)
      (h := fun j x => discMap T₀ (Q.face j) (β j x))
      (continuous_const.mul continuous_subtype_val) hφI
      (fun j hj => (continuousOn_discMap hP (Q.face j)).comp (hβ j hj).1 (hcb j hj))
      fun j hj t ht => ⟨⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩, hwj j hj _ ht⟩
  -- its lift
  set v : ℝ → E := fun s => L (idx s) (toTriangle (β (idx s) (s - idx s))) with hv
  have hvj : ∀ j ≤ Q.n, ∀ s ∈ Icc (j : ℝ) (j + 1),
      v s = L j (toTriangle (β j (s - j))) := by
    intro j hj s hs
    rcases hidx j hj s hs with h | ⟨hjn, rfl, h⟩
    · simp only [hv, h]
    · simp only [hv, h, Nat.cast_add_one, sub_self, add_sub_cancel_left]
      rw [(hβ (j + 1) hjn).2.2.2.1, (hβ j hj).2.2.2.2]
      obtain ⟨k, l, t, ht0, ht1, hne, hside, hk, hl⟩ := Q.exists_link j hjn
      obtain ⟨h1, h2⟩ := hlink j hjn k l t ht0 ht1 hk hl
      rw [hk, hl, toTriangle_sideArc k ⟨t, ht0, ht1⟩,
        toTriangle_sideArc l ⟨1 - t, by linarith, by linarith⟩]
      exact (FareySet.IdealTriangulation.lift_sideArc_eq hne hside (hc j hj) h1 h2 (hL' j hj).1
        (hL' (j + 1) hjn).1 (hL' j hj).2.1 (hL' (j + 1) hjn).2.1 (hL' j hj).2.2
        (hL' (j + 1) hjn).2.2 ⟨t, ht0, ht1⟩).symm
  set D : ℕ → Set ℝ := fun j => {x | x ∈ Icc (0 : ℝ) 1 ∧ (j = 0 → 0 < x) ∧ (j = Q.n → x < 1)}
  have hD : ∀ j ≤ Q.n, ∀ t : Ioo (0 : ℝ) 1, N * (t : ℝ) ∈ Icc (j : ℝ) (j + 1) →
      N * (t : ℝ) - j ∈ D j := by
    intro j hj t ht
    refine ⟨⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩, fun e => ?_, fun e => ?_⟩
    · rw [e, Nat.cast_zero, sub_zero]
      exact mul_pos hN0 t.2.1
    · rw [e]
      linarith [mul_lt_of_lt_one_right hN0 t.2.2]
  set u : Ioo (0 : ℝ) 1 → E := fun t => v (N * t) with hu
  have huc : Continuous u :=
    continuous_of_forall_mem_Icc_natCast (D := D) (h := fun j x => L j (toTriangle (β j x)))
      (continuous_const.mul continuous_subtype_val)
      (fun t => hφI (FareySet.toUnitInterval t))
      (fun j hj => (hL' j hj).1.comp_continuousOn (continuousOn_toTriangle.comp
        ((hβ j hj).1.mono fun x hx => hx.1) fun x hx => hnc j hj x hx.1 hx.2.1 hx.2.2))
      fun j hj t ht => ⟨hD j hj t ht, hvj j hj _ ht⟩
  have hproj : ∀ t, (p (u t)).1 = γ (FareySet.toUnitInterval t) := by
    intro t
    obtain ⟨hjn, hjI⟩ : idx (N * (t : ℝ)) ≤ Q.n ∧
        N * (t : ℝ) ∈ Icc (idx (N * (t : ℝ)) : ℝ) (idx (N * (t : ℝ)) + 1) :=
      hidx' _ (hφI (FareySet.toUnitInterval t))
    have hd := hD _ hjn t hjI
    have hz := hnc _ hjn _ hd.1 hd.2.1 hd.2.2
    show (p (L (idx (N * (t : ℝ))) (toTriangle _))).1 = _
    rw [(hL' _ hjn).2.1, toTriangle, dif_pos (coord_mem_idealTriangle hz.1 hz.2)]
    exact (discMap_eq (coord_mem_idealTriangle hz.1 hz.2)).symm
  -- its ends
  have hstart : γ 0 = discMap T₀ (Q.face 0) (Q.start 0) := by
    show w (N * ((0 : I) : ℝ)) = _
    rw [Icc.coe_zero, mul_zero, hwj 0 (Nat.zero_le _) 0 (by norm_num), Nat.cast_zero, sub_zero,
      (hβ 0 (Nat.zero_le _)).2.2.2.1]
  have hend : γ 1 = discMap T₀ (Q.face Q.n) (Q.finish Q.n) := by
    show w (N * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, hwj Q.n le_rfl N ⟨by linarith, le_rfl⟩, hN, add_sub_cancel_left,
      (hβ Q.n le_rfl).2.2.2.2]
  refine ⟨γ, u, hγc, ?_, ?_, ?_, ?_, huc, hproj, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨hjn, hjI⟩ := hidx' _ (hφI t)
      exact mem_biUnion hjn ⟨_, (hβ _ hjn).2.2.1 ▸ mem_image_of_mem _
        ⟨sub_nonneg.2 hjI.1, by linarith [hjI.2]⟩, rfl⟩
    · simp only [carrier, iUnion_subset_iff]
      rintro j hj _ ⟨z, hz, rfl⟩
      rw [← (hβ j hj).2.2.1] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hjn : ((j : ℝ) + x) / N ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hx.1) hN0.le, (div_le_one hN0).2 ?_⟩
        linarith [hx.2, (Nat.cast_le (α := ℝ)).2 hj]
      refine ⟨⟨_, hjn⟩, ?_⟩
      show w (N * (((j : ℝ) + x) / N)) = _
      rw [mul_div_cancel₀ _ hN0.ne', hwj j hj _ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        add_sub_cancel_left]
  · rw [hstart, hs, discMap_corner]
    exact cornerPoint_mem T₀ hP _ _
  · rw [hend, he, discMap_corner]
    exact cornerPoint_mem T₀ hP _ _
  · -- simple inside
    intro s t hst
    refine Subtype.ext (mul_left_cancel₀ hN0.ne' ?_)
    have main : ∀ s t : Ioo (0 : ℝ) 1, ∀ j ≤ Q.n, N * (s : ℝ) ∈ Ioo (j : ℝ) (j + 1) →
        w (N * s) = w (N * t) → N * (s : ℝ) = N * t := by
      intro s t j hj hsj h
      obtain ⟨i, hin, hiI⟩ : ∃ i ≤ Q.n, N * (t : ℝ) ∈ Icc (i : ℝ) (i + 1) :=
        ⟨_, hidx' _ (hφI (FareySet.toUnitInterval t))⟩
      rw [hwj j hj _ (Ioo_subset_Icc_self hsj), hwj i hin _ hiI] at h
      have hb := hball j hj (N * s - j) ⟨sub_pos.2 hsj.1, by linarith [hsj.2]⟩
      have hx' : N * (t : ℝ) - i ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 hiI.1, by linarith [hiI.2]⟩
      obtain ⟨hf, hz⟩ := eq_of_discMap_eq_of_mem_ball hP hb (hcb i hin _ hx') h
      have hji : j = i := by
        by_contra hne
        have hn := mem_sphere_zero_iff_norm.1 (Q.inter_subset j hj i hin hne hf
          ⟨(hβ j hj).2.2.1 ▸ mem_image_of_mem _ ⟨by linarith [hsj.1], by linarith [hsj.2]⟩,
            hz ▸ (hβ i hin).2.2.1 ▸ mem_image_of_mem _ hx'⟩)
        exact (mem_ball_zero_iff.1 hb).ne hn
      subst hji
      linarith [(hβ j hj).2.1 ⟨by linarith [hsj.1], by linarith [hsj.2]⟩ hx' hz]
    have hinner : ∀ s : Ioo (0 : ℝ) 1, (∃ j ≤ Q.n, N * (s : ℝ) ∈ Ioo (j : ℝ) (j + 1)) ∨
        ∃ j < Q.n, N * (s : ℝ) = (j : ℝ) + 1 := by
      intro s
      obtain ⟨hjn, hjI⟩ : idx (N * (s : ℝ)) ≤ Q.n ∧
          N * (s : ℝ) ∈ Icc (idx (N * (s : ℝ)) : ℝ) (idx (N * (s : ℝ)) + 1) :=
        hidx' _ (hφI (FareySet.toUnitInterval s))
      rcases eq_or_lt_of_le hjI.1 with h | h
      · rcases Nat.eq_zero_or_pos (idx (N * (s : ℝ))) with h0 | h0
        · rw [h0, Nat.cast_zero] at h
          exact absurd h (mul_pos hN0 s.2.1).ne
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          exact Or.inr ⟨j, by omega, by rw [← h, hj, Nat.cast_succ]⟩
      rcases eq_or_lt_of_le hjI.2 with h' | h'
      · refine Or.inr ⟨_, lt_of_le_of_ne hjn fun e => ?_, h'⟩
        rw [e] at h'
        exact (mul_lt_of_lt_one_right hN0 s.2.2).ne h'
      · exact Or.inl ⟨_, hjn, h, h'⟩
    rcases hinner s with ⟨j, hj, hsj⟩ | ⟨j, hj, hsj⟩
    · exact main s t j hj hsj hst
    rcases hinner t with ⟨i, hi, hti⟩ | ⟨i, hi, hti⟩
    · exact (main t s i hi hti hst.symm).symm
    · change w (N * (s : ℝ)) = w (N * (t : ℝ)) at hst
      rw [hsj, hti, hwj j hj.le _ ⟨by linarith, le_rfl⟩, hwj i hi.le _ ⟨by linarith, le_rfl⟩,
        add_sub_cancel_left, add_sub_cancel_left, (hβ j hj.le).2.2.2.2, (hβ i hi.le).2.2.2.2]
        at hst
      rw [hsj, hti, Q.crossing_injective j hj i hi hst]
  · -- into the first cusp
    have hev : ∀ᶠ t : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝 0), N * (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [preimage_mem_comap (Iio_mem_nhds (inv_pos.2 hN0))] with t ht
      exact ⟨mul_pos hN0 t.2.1, (lt_div_iff₀' hN0).1 (by rwa [one_div])⟩
    have h0 : Tendsto (fun t : Ioo (0 : ℝ) 1 => β 0 (N * t)) (comap Subtype.val (𝓝 0))
        (𝓝[closedBall (0 : ℂ) 1 \ range corner] corner iₛ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ht => hnc 0 (Nat.zero_le _) _
        (Ioo_subset_Icc_self ht) (fun _ => ht.1) fun _ => ht.2⟩
      rw [← hs, ← (hβ 0 (Nat.zero_le _)).2.2.2.1]
      exact ((hβ 0 (Nat.zero_le _)).1 0 (left_mem_Icc.2 zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul N).tendsto' 0 0 (mul_zero N)).comp
          tendsto_comap, hev.mono fun t ht => Ioo_subset_Icc_self ht⟩)
    refine (((hL' 0 (Nat.zero_le _)).2.2 iₛ).comp ((tendsto_toTriangle iₛ).comp h0)).congr' ?_
    refine hev.mono fun t ht => ?_
    show L 0 (toTriangle (β 0 (N * (t : ℝ)))) = v (N * t)
    rw [hvj 0 (Nat.zero_le _) _ (by simpa using Ioo_subset_Icc_self ht), Nat.cast_zero, sub_zero]
  · -- into the last cusp
    have hev : ∀ᶠ t : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝 1),
        N * (t : ℝ) ∈ Ioo (Q.n : ℝ) (Q.n + 1) := by
      have h : (Q.n : ℝ) / N < 1 := (div_lt_one hN0).2 (by linarith)
      filter_upwards [preimage_mem_comap (Ioi_mem_nhds h)] with t ht
      exact ⟨(div_lt_iff₀' hN0).1 ht, mul_lt_of_lt_one_right hN0 t.2.2⟩
    have h1 : Tendsto (fun t : Ioo (0 : ℝ) 1 => β Q.n (N * t - Q.n)) (comap Subtype.val (𝓝 1))
        (𝓝[closedBall (0 : ℂ) 1 \ range corner] corner iₑ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ht => hnc Q.n le_rfl _
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun _ => by linarith [ht.1])
          fun _ => by linarith [ht.2]⟩
      rw [← he, ← (hβ Q.n le_rfl).2.2.2.2]
      exact ((hβ Q.n le_rfl).1 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(((continuous_const_mul N).sub continuous_const).tendsto' 1 1
          (by simp [hN])).comp tendsto_comap, hev.mono fun t ht =>
            ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    refine (((hL' Q.n le_rfl).2.2 iₑ).comp ((tendsto_toTriangle iₑ).comp h1)).congr' ?_
    refine hev.mono fun t ht => ?_
    show L Q.n (toTriangle (β Q.n (N * (t : ℝ) - Q.n))) = v (N * t)
    rw [hvj Q.n le_rfl _ (Ioo_subset_Icc_self ht)]

end MarkedSurface.Itinerary
