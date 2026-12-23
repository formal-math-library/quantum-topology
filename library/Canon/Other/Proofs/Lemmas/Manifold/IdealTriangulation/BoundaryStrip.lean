import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HugArc
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscChain

/-!
# Strips along the boundary

A path through the faces that starts on a boundary edge, turns at each step at a corner, or past
a boundary side, with nothing of a given set between it and the boundary, and ends on a boundary
edge, cuts off a disc with the boundary. All marked points lie on the boundary.

## Main results

* `Canon.IdealTriangulation.BoundaryStrip`: such a path.
* `Canon.IdealTriangulation.BoundaryStrip.exists_disc`: the disc.
-/

noncomputable section

open Set Function Metric Topology Fin.CommRing

namespace Canon.IdealTriangulation

open TriangleGluing

variable {S : MarkedSurface}

/-- A path `γ` in a set `Z` that in its `j`-th step crosses the face `f j` along `w j`, from the
place `b j` of the rim to the place `a j`, these lying just after the vertex `B j` and just before
the vertex `A j`, with no point of `Z` between; `B j` is `A j`, or the next vertex past a boundary
side. It starts and ends on boundary sides and turns about one vertex from each step to the
next. -/
structure BoundaryStrip (T : IdealTriangulation S) (Z : Set S.carrier) (γ : ℝ → S.carrier) (m : ℕ)
    (t : ℕ → ℝ) (f : ℕ → Fin T.numFaces) (w : ℕ → ℝ → EuclideanPlane) (a b : ℕ → ℝ)
    (A B : ℕ → ℤ) : Prop where
  pos : 0 < m
  t_zero : t 0 = 0
  t_end : t m = 1
  t_lt : ∀ j < m, t j < t (j + 1)
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  mapsTo : MapsTo γ (Icc 0 1) Z
  isFaceArc : ∀ j < m, IsFaceArc (w j)
  face_eq : ∀ j < m, ∀ x ∈ Icc (0 : ℝ) 1, T.face (f j) (w j x) = γ (t j + x * (t (j + 1) - t j))
  a_mem : ∀ j < m, a j ∈ Ioo (A j - 1 : ℝ) (A j)
  b_mem : ∀ j < m, b j ∈ Ioo (B j : ℝ) (B j + 1)
  turn_or_pass : ∀ j < m, B j = A j ∨
    B j = A j + 1 ∧ T.gluing.IsBoundarySide (f j, (A j : Fin 3))
  w_zero : ∀ j < m, w j 0 = rimPeriodic (b j)
  w_one : ∀ j < m, w j 1 = rimPeriodic (a j)
  free : ∀ j < m, ∀ x ∈ Ioo (a j) (b j), T.face (f j) (rimPeriodic x) ∉ Z
  others : ∀ j < m, ∀ y ∈ stdTriangle, T.face (f j) y ∈ Z → y ∈ w j '' Icc 0 1 ∨
    ∃ v, IsFaceArc v ∧ y ∈ v '' Icc 0 1 ∧ Disjoint (w j '' Icc 0 1) (v '' Icc 0 1) ∧
      MapsTo (fun s => T.face (f j) (v s)) (Icc 0 1) Z
  start : B 0 = A 0 ∧ T.gluing.IsBoundarySide (f 0, (B 0 : Fin 3))
  last : ∀ j, j + 1 = m → T.gluing.IsBoundarySide (f j, ((A j - 1 : ℤ) : Fin 3))
  next : ∀ j, j + 1 < m →
    T.gluing.NextCorner (f j, ((A j - 1 : ℤ) : Fin 3)) (f (j + 1), ((B (j + 1) - 1 : ℤ) : Fin 3))

variable {T : IdealTriangulation S}

/-- The closed side of a boundary edge lies in the boundary when the marked points do. -/
lemma face_rim_mem_boundary (hb : S.BoundaryMarked) {f : Fin T.numFaces} {z : ℤ}
    (hz : T.gluing.IsBoundarySide (f, (z : Fin 3))) {x : ℝ} (hx : x ∈ Icc (z : ℝ) (z + 1)) :
    T.face f (rimPeriodic x) ∈ S.boundary := by
  rcases hx.1.eq_or_lt with rfl | h₀
  · rw [rimPeriodic_intCast]
    exact hb (T.face_vertex_mem_marked _ _)
  rcases hx.2.eq_or_lt with rfl | h₁
  · rw [show (z : ℝ) + 1 = ((z + 1 : ℤ) : ℝ) by push_cast; rfl, rimPeriodic_intCast]
    exact hb (T.face_vertex_mem_marked _ _)
  exact (T.gluing_isBoundaryEdge_iff _).1 hz
    ((T.face_side f _).mapsTo (rimPeriodic_mem_side_intCast h₀ h₁))

/-- A point of a boundary edge has one preimage on the sides. -/
lemma eq_of_face_eq_boundarySide {f g : Fin T.numFaces} {k l : Fin 3} {y y' : EuclideanPlane}
    (hk : T.gluing.IsBoundarySide (f, k)) (hy : y ∈ stdTriangleSide k)
    (hy' : y' ∈ stdTriangleSide l) (e : T.face f y = T.face g y') : f = g ∧ y = y' := by
  have hedge : T.side f k = T.side g l := by_contra fun hne =>
    (T.edge_disjoint hne).notMem_of_mem_left ((T.face_side _ _).mapsTo hy)
      (e ▸ (T.face_side _ _).mapsTo hy')
  have hp : ((f, k) : Fin T.numFaces × Fin 3) = (g, l) := by_contra fun hne =>
    not_isBoundarySide_of_side_eq (G := T.gluing) (a := (f, k)) (b := (g, l)) hedge hne hk
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
  exact ⟨rfl, (T.face_side _ _).injOn hy hy' e⟩

/-- An inner point of an edge lies on two sides at most. -/
lemma eq_or_eq_of_face_eq_side {f g h : Fin T.numFaces} {k l q : Fin 3} {y y' y'' : EuclideanPlane}
    (hy : y ∈ stdTriangleSide k) (hy' : y' ∈ stdTriangleSide l) (hy'' : y'' ∈ stdTriangleSide q)
    (e : T.face f y = T.face g y') (e' : T.face f y = T.face h y'') :
    (f = g ∧ y = y') ∨ (f = h ∧ y = y'') ∨ (g = h ∧ y' = y'') := by
  have hedge : ∀ {f g : Fin T.numFaces} {k l : Fin 3} {y y' : EuclideanPlane},
      y ∈ stdTriangleSide k → y' ∈ stdTriangleSide l → T.face f y = T.face g y' →
      T.side f k = T.side g l := fun hy hy' e => by_contra fun hne =>
    (T.edge_disjoint hne).notMem_of_mem_left ((T.face_side _ _).mapsTo hy)
      (e ▸ (T.face_side _ _).mapsTo hy')
  have key : ∀ {f g : Fin T.numFaces} {k l : Fin 3} {y y' : EuclideanPlane},
      y ∈ stdTriangleSide k → y' ∈ stdTriangleSide l → T.face f y = T.face g y' →
      (f, k) = (g, l) → f = g ∧ y = y' := fun hy hy' e hp => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    exact ⟨rfl, (T.face_side _ _).injOn hy hy' e⟩
  by_contra hne
  simp only [not_or] at hne
  have h3 : ({(f, k), (g, l), (h, q)} : Set (Fin T.numFaces × Fin 3)) ⊆
      T.gluing.incidences (T.side f k) := by
    rintro p (rfl | rfl | rfl)
    exacts [rfl, (hedge hy hy' e).symm, (hedge hy hy'' e').symm]
  have hc : ({(f, k), (g, l), (h, q)} : Set (Fin T.numFaces × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨_, _, _, fun p => hne.1 (key hy hy' e p),
      fun p => hne.2.1 (key hy hy'' e' p), fun p => hne.2.2 (key hy' hy'' (e.symm.trans e') p), rfl⟩
  have := Set.ncard_le_ncard h3 (toFinite _)
  rw [hc] at this
  rcases T.gluing.ncard_incidences (T.side f k) with h | h <;>
    exact absurd (this.trans_eq h) (by norm_num)

namespace BoundaryStrip

variable {Z : Set S.carrier} {γ : ℝ → S.carrier} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → Fin T.numFaces}
  {w : ℕ → ℝ → EuclideanPlane} {a b : ℕ → ℝ} {A B : ℕ → ℤ}
  (h : T.BoundaryStrip Z γ m t f w a b A B)

include h

/-- The times are monotone. -/
lemma t_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact (ih (by omega)).trans (h.t_lt n (by omega)).le

/-- The times lie in the unit interval. -/
lemma t_mem {j : ℕ} (hj : j ≤ m) : t j ∈ Icc (0 : ℝ) 1 :=
  ⟨h.t_zero ▸ h.t_le j.zero_le hj, h.t_end ▸ h.t_le hj le_rfl⟩

/-- The time in a step. -/
lemma time_mem {j : ℕ} (hj : j < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    t j + x * (t (j + 1) - t j) ∈ Icc (t j) (t (j + 1)) ∧
      t j + x * (t (j + 1) - t j) ∈ Icc (0 : ℝ) 1 := by
  have hd := h.t_lt j hj
  have h₀ := (h.t_mem hj.le).1
  have h₁ := (h.t_mem (show j + 1 ≤ m by omega)).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2]

/-- The vertices beside a step are one apart at most. -/
lemma vertices_le {j : ℕ} (hj : j < m) : (A j : ℝ) ≤ B j ∧ (B j : ℝ) ≤ A j + 1 := by
  rcases h.turn_or_pass j hj with e | ⟨e, -⟩ <;> rw [e] <;> push_cast <;> constructor <;> linarith

/-- Two steps crossing one face do so along disjoint arcs. -/
lemma disjoint_arc {i l : ℕ} (hi : i < m) (hl : l < m) (hf : f i = f l) (hil : i < l) :
    Disjoint (w i '' Icc 0 1) (w l '' Icc 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have e' : t i + x * (t (i + 1) - t i) = t l + y * (t (l + 1) - t l) := by
    refine h.injOn (h.time_mem hi hx).2 (h.time_mem hl hy).2 ?_
    rw [← h.face_eq i hi x hx, ← h.face_eq l hl y hy, ← e, hf]
  have h₁ := (h.time_mem hi hx).1.2
  have h₂ := (h.time_mem hl hy).1.1
  have h₃ := h.t_le (show i + 1 ≤ l by omega) hl.le
  obtain rfl : x = 1 := by nlinarith [h.t_lt i hi, hx.2]
  obtain rfl : y = 0 := by nlinarith [h.t_lt l hl, hy.1]
  obtain rfl : l = i + 1 := by
    by_contra hne
    have := h.t_le (show i + 2 ≤ l by omega) hl.le
    linarith [h.t_lt (i + 1) (by omega)]
  rw [h.w_zero _ hl, h.w_one _ hi] at e
  have hA := h.a_mem i hi
  have hB := h.b_mem (i + 1) hl
  have hk : ((A i - 1 : ℤ) : Fin 3) = (B (i + 1) : Fin 3) :=
    eq_of_mem_stdTriangleSide (rimPeriodic_mem_side_intCast (by push_cast; linarith [hA.1])
      (by push_cast; linarith [hA.2])) (e ▸ rimPeriodic_mem_side_intCast hB.1 hB.2)
  refine (h.next i hl).2 (Prod.ext hf.symm ?_)
  show ((B (i + 1) - 1 : ℤ) : Fin 3) + 1 = _
  rw [hk]
  push_cast
  ring

/-- The ends of an arc in the face of a step, disjoint from it, are off its part of the rim. -/
lemma notMem_rim {j : ℕ} (hj : j < m) {v : ℝ → EuclideanPlane}
    (hd : Disjoint (w j '' Icc 0 1) (v '' Icc 0 1))
    (hZ : MapsTo (fun s => T.face (f j) (v s)) (Icc 0 1) Z) :
    ∀ s ∈ ({0, 1} : Set ℝ), v s ∉ rimPeriodic '' Icc (a j) (b j) := by
  rintro s hs ⟨x, hx, e⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx
  · exact hd.notMem_of_mem_left ⟨1, by simp, (h.w_one j hj).trans e⟩ (mem_image_of_mem v hs')
  · exact hd.notMem_of_mem_left ⟨0, by simp, (h.w_zero j hj).trans e⟩ (mem_image_of_mem v hs')
  · exact h.free j hj x hx (e ▸ hZ hs')

/-- The discs cut off by the steps. -/
lemma exists_cutOff {j : ℕ} (hj : j < m) :
    ∃ G : ℂ → EuclideanPlane, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' sphere 0 1 = (fun x => w j (1 - x)) '' Icc 0 1 ∪ rimPeriodic '' Icc (a j) (b j) ∧
      G '' ball 0 1 ⊆ stdTriangleInterior ∧ IsOpen (G '' ball 0 1) := by
  have hA := h.a_mem j hj
  have hB := h.b_mem j hj
  have hv := h.vertices_le hj
  exact (h.isFaceArc j hj).reverse.exists_disc (by linarith [hA.2, hB.1])
    (by linarith [hA.1, hB.2]) (by simpa using h.w_one j hj) (by simpa using h.w_zero j hj)

omit h in
/-- Reversing does not change the trace of a path. -/
lemma image_one_sub {X : Type*} (u : ℝ → X) :
    (fun x => u (1 - x)) '' Icc 0 1 = u '' Icc 0 1 := by
  rw [← image_image u (fun x : ℝ => 1 - x)]
  simp

/-- The vertex before a step is reached turning back from a first corner met at an earlier
step. -/
lemma exists_run_in {j : ℕ} (hj : j < m) :
    ∃ s ≤ j, T.gluing.IsBoundarySide (f s, (A s : Fin 3)) ∧
      T.face (f s) (rimPeriodic (A s)) = T.face (f j) (rimPeriodic (B j)) ∧
      (∀ k, s ≤ k → k < j → T.face (f k) (rimPeriodic (A k)) = T.face (f j) (rimPeriodic (B j))) ∧
      (s = j → B j = A j) := by
  induction j with
  | zero => exact ⟨0, le_rfl, h.start.1 ▸ h.start.2, by rw [h.start.1], fun k _ hk => absurd hk
      k.not_lt_zero, fun _ => h.start.1⟩
  | succ j ih =>
    have hstep : T.face (f j) (rimPeriodic (A j)) =
        T.face (f (j + 1)) (rimPeriodic (B (j + 1))) := by
      have := T.face_vertex_eq_of_nextCorner (h.next j hj)
      simpa [rimPeriodic_intCast] using this
    rcases h.turn_or_pass j (by omega) with e | ⟨-, hp⟩
    · obtain ⟨s, hs, hsf, hsv, hsk, -⟩ := ih (by omega)
      rw [e, hstep] at hsv hsk
      refine ⟨s, by omega, hsf, hsv, fun k hk hk' => ?_, fun e => by omega⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hk') with hk' | rfl
      exacts [hsk k hk hk', hstep]
    · refine ⟨j, by omega, hp, hstep, fun k hk hk' => ?_, fun e => by omega⟩
      obtain rfl : k = j := by omega
      exact hstep

/-- Likewise for both vertices beside a step. -/
lemma exists_run {j : ℕ} (hj : j < m) {z : ℤ} (hz : z = A j ∨ z = B j) :
    ∃ s ≤ j, T.gluing.IsBoundarySide (f s, (A s : Fin 3)) ∧
      T.face (f s) (rimPeriodic (A s)) = T.face (f j) (rimPeriodic z) ∧
      (∀ k, s ≤ k → k < j → T.face (f k) (rimPeriodic (A k)) = T.face (f j) (rimPeriodic z)) ∧
      (s = j → z = A j) ∧ (s < j → z = B j) := by
  obtain ⟨s, hs, hsf, hsv, hsk, hsj⟩ := h.exists_run_in hj
  rcases h.turn_or_pass j hj with e | ⟨e, hp⟩
  · obtain rfl : z = B j := hz.elim (fun h => h.trans e.symm) id
    exact ⟨s, hs, hsf, hsv, hsk, fun _ => e, fun _ => rfl⟩
  · rcases hz with rfl | rfl
    · exact ⟨j, le_rfl, hp, rfl, fun k hk hk' => by omega, fun _ => rfl, fun h => absurd h
        (lt_irrefl _)⟩
    · exact ⟨s, hs, hsf, hsv, hsk, hsj, fun _ => rfl⟩

/-- The glue between a step and the next. -/
def glue (_h : T.BoundaryStrip Z γ m t f w a b A B) (j : ℕ) (x : ℝ) : S.carrier :=
  T.face (f j) (rimPeriodic (a j + x * (A j - a j)))

/-- The glue is the part of the rim up to the vertex. -/
lemma glue_image {j : ℕ} (hj : j < m) :
    h.glue j '' Icc 0 1 = T.face (f j) '' (rimPeriodic '' Icc (a j) (A j)) := by
  have hA := (h.a_mem j hj).2
  have e : (fun x : ℝ => a j + x * (A j - a j)) '' Icc 0 1 = Icc (a j) (A j : ℝ) := by
    rw [← image_image (a j + ·) (fun x : ℝ => x * (A j - a j)),
      image_mul_right_Icc zero_le_one (by linarith), image_const_add_Icc]
    simp
  rw [← e, image_image, image_image]
  rfl

/-- It is also the part of the rim of the next step from its vertex. -/
lemma glue_image_next {j : ℕ} (hj : j + 1 < m) :
    h.glue j '' Icc 0 1 =
      T.face (f (j + 1)) '' (rimPeriodic '' Icc (B (j + 1) : ℝ) (b (j + 1))) := by
  rw [h.glue_image (by omega)]
  refine T.image_face_rim_eq (h.next j hj) rfl (by push_cast; ring) (h.a_mem j (by omega))
    (h.b_mem _ hj) ?_
  rw [← h.w_one j (by omega), ← h.w_zero _ hj, h.face_eq j (by omega) 1 (by simp),
    h.face_eq _ hj 0 (by simp)]
  simp

/-- **The discs of the steps meet only as the glue says.** -/
lemma eq_or_glue {G : ℕ → ℂ → EuclideanPlane}
    (hG : ∀ j < m, ContinuousOn (G j) (closedBall 0 1) ∧ InjOn (G j) (closedBall 0 1) ∧
      G j '' sphere 0 1 = (fun x => w j (1 - x)) '' Icc 0 1 ∪ rimPeriodic '' Icc (a j) (b j) ∧
      G j '' ball 0 1 ⊆ stdTriangleInterior ∧ IsOpen (G j '' ball 0 1))
    {i l : ℕ} (hil : i ≤ l) (hl : l < m) {y y' : EuclideanPlane}
    (hy : y ∈ G i '' closedBall 0 1) (hy' : y' ∈ G l '' closedBall 0 1)
    (e : T.face (f i) y = T.face (f l) y') :
    (i = l ∧ y = y') ∨ i < l ∧ (∀ k, i ≤ k → k < l → T.face (f i) y ∈ h.glue k '' Icc 0 1) ∧
      (T.face (f i) y ∉ S.marked → l = i + 1) := by
  have hi : i < m := by omega
  -- discs of steps in one face are disjoint
  have hsame : ∀ {i l : ℕ}, i < m → l < m → f i = f l → ∀ {y}, y ∈ G i '' closedBall 0 1 →
      y ∈ G l '' closedBall 0 1 → i = l := by
    intro i l hi hl hf y hy hy'
    wlog hil : i < l generalizing i l
    · rcases (not_lt.1 hil).eq_or_lt with h | h
      exacts [h.symm, (this hl hi hf.symm hy' hy h).symm]
    exfalso
    have hd := h.disjoint_arc hi hl hf hil
    obtain ⟨hc, -, hS, hb', ho⟩ := hG i hi
    obtain ⟨hc', -, hS', hb'', ho'⟩ := hG l hl
    have hZ : ∀ {j k}, j < m → f j = f k → k < m →
        MapsTo (fun s => T.face (f j) (w k (1 - s))) (Icc 0 1) Z := fun hj hjk hk s hs => by
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      show T.face _ _ ∈ Z
      rw [hjk, h.face_eq _ hk _ hs']
      exact h.mapsTo (h.time_mem hk hs').2
    refine ((h.isFaceArc i hi).reverse.disjoint_disc (h.isFaceArc l hl).reverse
      (by simpa using h.w_one i hi) (by simpa using h.w_one l hl) hc hS hb' ho hc' hS' hb'' ho'
      (by rwa [image_one_sub, image_one_sub]) ?_ ?_).notMem_of_mem_left hy hy'
    · exact h.notMem_rim hi (by rwa [image_one_sub]) (hZ hi hf hl)
    · exact h.notMem_rim hl (by rwa [image_one_sub, disjoint_comm]) (hZ hl hf.symm hi)
  -- a point over an edge or a marked point is on the rim
  have hclass : ∀ {j}, j < m → ∀ {y}, y ∈ G j '' closedBall 0 1 → y ∉ stdTriangleInterior →
      ∃ x ∈ Icc (a j) (b j), rimPeriodic x = y := by
    intro j hj y hy hyi
    obtain ⟨-, -, hS, hb', -⟩ := hG j hj
    rw [← ball_union_sphere, image_union, hS, image_one_sub] at hy
    rcases hy with hy | ⟨r, hr, rfl⟩ | hy
    · exact absurd (hb' hy) hyi
    · have hA := h.a_mem j hj
      have hB := h.b_mem j hj
      have hv := h.vertices_le hj
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
      exacts [⟨b j, right_mem_Icc.2 (by linarith [hA.2, hB.1]), (h.w_zero j hj).symm⟩,
        ⟨a j, left_mem_Icc.2 (by linarith [hA.2, hB.1]), (h.w_one j hj).symm⟩,
        absurd ((h.isFaceArc j hj).mapsTo hr) hyi]
    · exact hy
  have hrimG : ∀ {j}, j < m → ∀ {x}, x ∈ Icc (a j) (b j) →
      rimPeriodic x ∈ G j '' closedBall 0 1 := fun hj x hx =>
    image_mono sphere_subset_closedBall ((hG _ hj).2.2.1.superset (.inr (mem_image_of_mem _ hx)))
  have htri : ∀ {j}, j < m → ∀ {y}, y ∈ G j '' closedBall 0 1 → y ∈ stdTriangle := by
    intro j hj y hy
    by_cases hyi : y ∈ stdTriangleInterior
    · exact stdTriangleInterior_subset hyi
    · obtain ⟨x, -, rfl⟩ := hclass hj hy hyi
      exact (rimPeriodic_mem_boundary x).1
  by_cases hyi : y ∈ stdTriangleInterior
  · obtain ⟨hf, rfl⟩ := T.eq_of_face_eq_interior (htri hl hy') hyi e.symm
    exact .inl ⟨(hsame hl hi hf hy' hy).symm, rfl⟩
  by_cases hyi' : y' ∈ stdTriangleInterior
  · obtain ⟨hf, rfl⟩ := T.eq_of_face_eq_interior (htri hi hy) hyi' e
    exact .inl ⟨hsame hi hl hf hy hy', rfl⟩
  obtain ⟨x, hx, rfl⟩ := hclass hi hy hyi
  obtain ⟨x', hx', rfl⟩ := hclass hl hy' hyi'
  have hA := h.a_mem i hi
  have hB := h.b_mem i hi
  have hv := h.vertices_le hi
  have hA' := h.a_mem l hl
  have hB' := h.b_mem l hl
  have hv' := h.vertices_le hl
  -- the vertices and the open sides
  have hsplit : ∀ {j}, j < m → ∀ {x}, x ∈ Icc (a j) (b j) →
      ((∃ z : ℤ, (z = A j ∨ z = B j) ∧ x = z) ∧ T.face (f j) (rimPeriodic x) ∈ S.marked) ∨
      (∃ z : ℤ, (z : ℝ) < x ∧ x < z + 1 ∧ (z = A j - 1 ∨ z = B j ∨ z = A j ∧ B j = A j + 1)) ∧
        T.face (f j) (rimPeriodic x) ∉ S.marked := by
    intro j hj x hx
    have hA := h.a_mem j hj
    have hB := h.b_mem j hj
    have hv := h.vertices_le hj
    have hint : ∀ z : ℤ, T.face (f j) (rimPeriodic (z : ℝ)) ∈ S.marked := fun z => by
      rw [rimPeriodic_intCast]
      exact T.face_vertex_mem_marked _ _
    have hside : ∀ z : ℤ, (z : ℝ) < x → x < z + 1 → T.face (f j) (rimPeriodic x) ∉ S.marked :=
      fun z h₀ h₁ hm => by
      obtain ⟨r, hr, e⟩ := (T.face_side (f j) _).mapsTo (rimPeriodic_mem_side_intCast h₀ h₁)
      exact (T.edge _).notMem_marked r hr (e ▸ hm)
    rcases lt_trichotomy x (A j) with h₁ | rfl | h₁
    · exact .inr ⟨⟨A j - 1, by push_cast; linarith [hx.1, hA.1], by push_cast; linarith, .inl rfl⟩,
        hside (A j - 1) (by push_cast; linarith [hx.1, hA.1]) (by push_cast; linarith)⟩
    · exact .inl ⟨⟨A j, .inl rfl, rfl⟩, hint _⟩
    rcases lt_trichotomy x (B j) with h₂ | rfl | h₂
    · have hp : B j = A j + 1 := (h.turn_or_pass j hj).elim
        (fun e => absurd h₂ (not_lt.2 (by rw [e]; linarith))) And.left
      exact .inr ⟨⟨A j, h₁, by linarith, .inr (.inr ⟨rfl, hp⟩)⟩,
        hside (A j) h₁ (by linarith)⟩
    · exact .inl ⟨⟨B j, .inr rfl, rfl⟩, hint _⟩
    · exact .inr ⟨⟨B j, h₂, by linarith [hx.2, hB.2], .inr (.inl rfl)⟩,
        hside (B j) h₂ (by linarith [hx.2, hB.2])⟩
  rcases hsplit hi hx with ⟨⟨z, hz, rfl⟩, hm⟩ | ⟨⟨z, hz₀, hz₁, hz⟩, hm⟩ <;>
    rcases hsplit hl hx' with ⟨⟨z', hz', rfl⟩, hm'⟩ | ⟨⟨z', hz₀', hz₁', -⟩, hm'⟩
  · -- at a marked point
    obtain ⟨s, hs, hsf, hsv, -, hsA, hsB⟩ := h.exists_run hi hz
    obtain ⟨s', hs', hsf', hsv', hsk', hsA', hsB'⟩ := h.exists_run hl hz'
    have hfirst : ∀ {j : ℕ}, T.gluing.IsBoundarySide (f j, (A j : Fin 3)) →
        ∀ c, ¬T.gluing.NextCorner c (f j, ((A j - 1 : ℤ) : Fin 3)) := fun hj c hc =>
      (not_isBoundarySide_of_nextCorner hc).1 (by simpa [nextSide] using hj)
    have hcor : ((f s, ((A s - 1 : ℤ) : Fin 3)) : Fin T.numFaces × Fin 3) =
        (f s', ((A s' - 1 : ℤ) : Fin 3)) := by
      have hv : T.face (f s') (stdTriangleVertex (((A s' - 1 : ℤ) : Fin 3) + 1)) =
          T.face (f s) (stdTriangleVertex (((A s - 1 : ℤ) : Fin 3) + 1)) := by
        simp only [Int.cast_sub, Int.cast_one, sub_add_cancel, ← rimPeriodic_intCast]
        rw [hsv', hsv, e]
      rcases (T.reflTransGen_first (c := (f s, ((A s - 1 : ℤ) : Fin 3))) (hfirst hsf)
        (d := (f s', ((A s' - 1 : ℤ) : Fin 3))) hv).cases_tail with e | ⟨c, -, hc⟩
      exacts [e.symm, absurd hc (hfirst hsf' c)]
    obtain ⟨hf, hA₀⟩ := Prod.ext_iff.1 hcor
    have hrim : rimPeriodic (A s) = rimPeriodic (A s') := by
      dsimp only at hA₀
      rw [rimPeriodic_intCast, rimPeriodic_intCast]
      push_cast at hA₀
      rw [sub_left_inj.1 hA₀]
    have hAmem : ∀ {j}, j < m → rimPeriodic (A j) ∈ G j '' closedBall 0 1 := fun hj => by
      have := h.vertices_le hj
      exact hrimG hj ⟨(h.a_mem _ hj).2.le, by linarith [(h.b_mem _ hj).1]⟩
    obtain rfl := hsame (by omega) (by omega) hf (hAmem (show s < m by omega))
      (hrim ▸ hAmem (show s' < m by omega))
    rcases hil.eq_or_lt with rfl | hlt
    · refine .inl ⟨rfl, ?_⟩
      rcases hs.eq_or_lt with hsi | hsi
      · rw [hsA hsi, hsA' hsi]
      · rw [hsB hsi, hsB' hsi]
    · refine .inr ⟨hlt, fun k hk hk' => ?_, fun hne => absurd hm hne⟩
      rw [e, ← hsk' k (by omega) hk', h.glue_image (by omega)]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨(h.a_mem k (by omega)).2.le, le_rfl⟩)
  · exact absurd (e ▸ hm) hm'
  · exact absurd (e ▸ hm') (fun h => hm (e ▸ h))
  · -- on an edge
    have hy : rimPeriodic x ∈ stdTriangleSide (z : Fin 3) := rimPeriodic_mem_side_intCast hz₀ hz₁
    have hy' : rimPeriodic x' ∈ stdTriangleSide (z' : Fin 3) :=
      rimPeriodic_mem_side_intCast hz₀' hz₁'
    have hx'' := hrimG hl hx'
    have hxG := hrimG hi hx
    -- on a boundary side there is one preimage
    have hbd : T.gluing.IsBoundarySide (f i, (z : Fin 3)) →
        i = l ∧ rimPeriodic x = rimPeriodic x' := fun hb' => by
      obtain ⟨hf, he⟩ := eq_of_face_eq_boundarySide hb' hy hy' e
      exact ⟨hsame hi hl hf hxG (he ▸ hx''), he⟩
    -- otherwise the glue gives the other preimage
    have hcomp : (i = l ∧ rimPeriodic x = rimPeriodic x') ∨ ∃ j x₂, j < m ∧ j ≠ i ∧
        (j = i + 1 ∧ T.face (f i) (rimPeriodic x) ∈ h.glue i '' Icc 0 1 ∨ j + 1 = i) ∧
        x₂ ∈ Icc (a j) (b j) ∧ T.face (f i) (rimPeriodic x) = T.face (f j) (rimPeriodic x₂) ∧
        ∃ q, rimPeriodic x₂ ∈ stdTriangleSide q := by
      rcases hz with rfl | rfl | ⟨rfl, hp⟩
      · push_cast at hz₀ hz₁
        rcases (show i + 1 ≤ m by omega).eq_or_lt with hlast | hlast
        · exact .inl (hbd (h.last i hlast))
        have hmem : T.face (f i) (rimPeriodic x) ∈ h.glue i '' Icc 0 1 := by
          rw [h.glue_image hi]
          exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hx.1, by linarith⟩)
        obtain ⟨_, ⟨x₂, hx₂, rfl⟩, e₂⟩ := (h.glue_image_next hlast).subset hmem
        have hA₂ := h.a_mem _ hlast
        have hB₂ := h.b_mem _ hlast
        have hv₂ := h.vertices_le hlast
        have hne : x₂ ≠ B (i + 1) := fun h' => hm (by
          rw [← e₂, h', rimPeriodic_intCast]
          exact T.face_vertex_mem_marked _ _)
        exact .inr ⟨i + 1, x₂, hlast, by omega, .inl ⟨rfl, hmem⟩,
          ⟨by linarith [hx₂.1, hA₂.2], hx₂.2⟩, e₂.symm, _,
          rimPeriodic_mem_side_intCast (lt_of_le_of_ne hx₂.1 hne.symm) (by linarith [hx₂.2, hB₂.2])⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact .inl (hbd h.start.2)
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hmem : T.face (f (j + 1)) (rimPeriodic x) ∈ h.glue j '' Icc 0 1 := by
          rw [h.glue_image_next hi]
          exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hz₀.le, hx.2⟩)
        obtain ⟨_, ⟨x₂, hx₂, rfl⟩, e₂⟩ := (h.glue_image (show j < m by omega)).subset hmem
        have hA₂ := h.a_mem j (by omega)
        have hB₂ := h.b_mem j (by omega)
        have hv₂ := h.vertices_le (show j < m by omega)
        have hne : x₂ ≠ A j := fun h' => hm (by
          rw [← e₂, h', rimPeriodic_intCast]
          exact T.face_vertex_mem_marked _ _)
        exact .inr ⟨j, x₂, by omega, by omega, .inr rfl, ⟨hx₂.1, by linarith [hx₂.2, hB₂.1]⟩,
          e₂.symm, _, rimPeriodic_mem_side_intCast (z := A j - 1)
            (by push_cast; linarith [hx₂.1, hA₂.1])
            (by push_cast; linarith [lt_of_le_of_ne hx₂.2 hne])⟩
      · obtain ⟨-, hb'⟩ := (h.turn_or_pass i hi).resolve_left fun e => by omega
        exact .inl (hbd hb')
    rcases hcomp with hc | ⟨j, x₂, hj, hji, hside, hx₂, e₂, q, hq⟩
    · exact .inl hc
    rcases eq_or_eq_of_face_eq_side hy hy' hq e e₂ with ⟨hf, h'⟩ | ⟨hf, h'⟩ | ⟨hf, h'⟩
    · exact .inl ⟨hsame hi hl hf hxG (h' ▸ hx''), h'⟩
    · exact absurd (hsame hi hj hf hxG (h' ▸ hrimG hj hx₂)) (Ne.symm hji)
    · have hlj := hsame hl hj hf hx'' (h' ▸ hrimG hj hx₂)
      subst hlj
      rcases hside with ⟨rfl, hmem⟩ | hside
      · exact .inr ⟨by omega, fun k hk hk' => (show k = i by omega) ▸ hmem, fun _ => rfl⟩
      · omega

/-- **The disc between the path and the boundary.** -/
theorem exists_disc (hb : S.BoundaryMarked) :
    ∃ g : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding g ∧
      g '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} = γ '' Icc 0 1 ∧
      g '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ S.boundary ∧
      range g ∩ Z ⊆ γ '' Icc 0 1 := by
  choose! G hG using fun j (hj : j < m) => h.exists_cutOff hj
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by have := h.pos; omega⟩
  set D : ℕ → ℂ → S.carrier := fun j => T.face (f j) ∘ G j
  have hDim : ∀ j (s : Set ℂ), D j '' s = T.face (f j) '' (G j '' s) := fun j s => image_comp _ _ _
  have hGtri : ∀ j < L + 1, MapsTo (G j) (closedBall 0 1) stdTriangle := by
    intro j hj z hz
    obtain ⟨-, -, hS, hb', -⟩ := hG j hj
    rw [← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact stdTriangleInterior_subset (hb' (mem_image_of_mem _ hz))
    rcases hS.subset (mem_image_of_mem _ hz) with ⟨r, hr, e⟩ | ⟨x, -, e⟩
    · rw [← e]
      exact (h.isFaceArc j hj).mapsTo_stdTriangle ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · rw [← e]
      exact (rimPeriodic_mem_boundary x).1
  set t' : ℕ → ℝ := fun j => if j < L + 1 then t j else 1
  have ht' : ∀ j ≤ L + 1, t' j = t j := fun j hj => by
    simp only [t']
    split_ifs with hj'
    · rfl
    · rw [show j = L + 1 by omega, h.t_end]
  have hmono : Monotone t' := monotone_nat_of_le_succ fun n => by
    rcases lt_or_ge n (L + 1) with hn | hn
    · rw [ht' n hn.le, ht' (n + 1) hn]
      exact (h.t_lt n hn).le
    · simp only [t', if_neg (not_lt.2 hn), if_neg (show ¬n + 1 < L + 1 by omega), le_refl]
  have hglue_free : ∀ j < L, ∀ r ∈ Ioo (0 : ℝ) 1,
      h.glue j r ∉ Z ∧ h.glue j r ∉ S.marked := by
    intro j hj r hr
    have hA := h.a_mem j (by omega)
    have hB := h.b_mem j (by omega)
    have hv := h.vertices_le (show j < L + 1 by omega)
    have h₀ : a j < a j + r * (A j - a j) := by nlinarith [hr.1, hA.2]
    have h₁ : a j + r * (A j - a j) < A j := by nlinarith [hr.2, hA.2]
    refine ⟨h.free j (by omega) _ ⟨h₀, by linarith [hB.1]⟩, ?_⟩
    intro hm
    have hs := rimPeriodic_mem_side_intCast (z := A j - 1) (t := a j + r * (A j - a j))
      (by push_cast; linarith [hA.1]) (by push_cast; linarith)
    obtain ⟨q, hq, e⟩ := (T.face_side (f j) _).mapsTo hs
    rw [glue, ← e] at hm
    exact (T.edge _).notMem_marked q hq hm
  have hγb : ∀ j x, (j + 1 = L + 1 ∧ x = a j ∨ j = 0 ∧ x = b j) →
      T.face (f j) (rimPeriodic x) ∈ S.boundary := by
    rintro j x (⟨hj, rfl⟩ | ⟨rfl, rfl⟩)
    · refine face_rim_mem_boundary hb (h.last j hj) ?_
      have hA := h.a_mem j (by omega)
      push_cast
      exact ⟨hA.1.le, by linarith [hA.2]⟩
    · exact face_rim_mem_boundary hb h.start.2 (Ioo_subset_Icc_self (h.b_mem 0 h.pos))
  refine Exists.imp (fun g hg => ⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩) (exists_disc_of_chain (L := L)
    (D := D) (c := h.glue) (γ := γ) (t := t') (B := S.boundary) hmono (by simp [t', h.t_zero])
    (by simp [t']) h.continuousOn h.injOn ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro x ⟨hx, hxZ⟩
    rw [hg.2.2.2] at hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    rw [hDim] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hjm : j < L + 1 := by omega
    obtain ⟨hc, -, hS, hb', ho⟩ := hG j hjm
    obtain ⟨z, hz, rfl⟩ := hy
    rcases h.others j hjm (G j z) (hGtri j hjm hz) hxZ with ⟨r, hr, e⟩ | ⟨v, hv, hyv, hd, hvZ⟩
    · exact ⟨_, (h.time_mem hjm hr).2, by rw [← h.face_eq j hjm r hr, e]⟩
    · exact absurd hyv ((hv.disjoint_disc_image hc hS hb' ho (by rwa [image_one_sub])
        (h.notMem_rim hjm hd hvZ)).notMem_of_mem_left (mem_image_of_mem _ hz))
  · constructor
    · have := hγb 0 _ (.inr ⟨rfl, rfl⟩)
      rwa [← h.w_zero 0 h.pos, h.face_eq 0 h.pos 0 (by simp), zero_mul, add_zero, h.t_zero] at this
    · have := hγb L _ (.inl ⟨rfl, rfl⟩)
      rwa [← h.w_one L (by omega), h.face_eq L (by omega) 1 (by simp), one_mul,
        add_sub_cancel, h.t_end] at this
  · intro j hj
    refine ⟨(T.face_continuousOn _).comp (hG j (by omega)).1 (hGtri j (by omega)),
      fun y hy z hz e => ?_⟩
    rcases h.eq_or_glue hG le_rfl (show j < L + 1 by omega) (mem_image_of_mem _ hy)
      (mem_image_of_mem _ hz) e with ⟨-, he⟩ | ⟨hlt, -⟩
    exacts [(hG j (by omega)).2.1 hy hz he, absurd hlt (lt_irrefl _)]
  · intro j hj
    have hj' : j < L + 1 := by omega
    have hA := h.a_mem j hj'
    have hB := h.b_mem j hj'
    have hv := h.vertices_le hj'
    have hA₁ := h.a_mem (j + 1) (by omega)
    have hB₁ := h.b_mem (j + 1) (by omega)
    have hv₁ := h.vertices_le (show j + 1 < L + 1 by omega)
    have hpar : ∀ r ∈ Icc (0 : ℝ) 1, a j + r * (A j - a j) ∈ Icc (a j) (b j) := fun r hr =>
      ⟨by nlinarith [hr.1, hA.2], by nlinarith [hr.2, hA.2, hB.1]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (T.face_continuousOn _).comp (continuous_rimPeriodic.comp (by fun_prop)).continuousOn
        fun r _ => (rimPeriodic_mem_boundary _).1
    · intro r hr s hs e
      have hmem : ∀ r ∈ Icc (0 : ℝ) 1,
          rimPeriodic (a j + r * (A j - a j)) ∈ G j '' closedBall 0 1 := fun r hr =>
        image_mono sphere_subset_closedBall
          ((hG j hj').2.2.1.superset (.inr (mem_image_of_mem _ (hpar r hr))))
      rcases h.eq_or_glue hG le_rfl hj' (hmem r hr) (hmem s hs) e with ⟨-, he⟩ | ⟨hlt, -⟩
      swap
      · exact absurd hlt (lt_irrefl _)
      have := eq_of_rimPeriodic_eq (by
        rw [abs_lt]
        constructor <;> nlinarith [hr.1, hr.2, hs.1, hs.2, hA.1, hA.2]) he
      nlinarith [hA.2]
    · rw [h.glue_image hj', hDim, (hG j hj').2.2.1]
      exact image_mono (subset_union_of_subset_right (image_mono (Icc_subset_Icc le_rfl
        (by linarith [hB.1]))) _)
    · rw [h.glue_image_next (by omega), hDim, (hG (j + 1) (by omega)).2.2.1]
      exact image_mono (subset_union_of_subset_right (image_mono (Icc_subset_Icc
        (by linarith [hA₁.2]) le_rfl)) _)
    · refine disjoint_left.2 ?_
      rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, e⟩
      exact (hglue_free j hj r hr).1 (e ▸ h.mapsTo hs)
    · rintro x (rfl | rfl)
      · refine .inl ⟨t (j + 1), h.t_mem (by omega), ?_⟩
        simp [glue, ← h.w_one j hj', h.face_eq j hj' 1 (by simp)]
      · refine .inr ?_
        rw [glue, one_mul, add_sub_cancel, rimPeriodic_intCast]
        exact hb (T.face_vertex_mem_marked _ _)
  · intro j hj
    refine disjoint_left.2 ?_
    rintro x ⟨r, hr, rfl⟩ hx
    rw [h.glue_image_next (show j + 1 + 1 < L + 1 by omega)] at hx
    obtain ⟨y, hy, e⟩ := hx
    have hA := h.a_mem j (by omega)
    have hB := h.b_mem j (by omega)
    have hv := h.vertices_le (show j < L + 1 by omega)
    have hA₂ := h.a_mem (j + 1 + 1) (by omega)
    have hB₂ := h.b_mem (j + 1 + 1) (by omega)
    have hv₂ := h.vertices_le (show j + 1 + 1 < L + 1 by omega)
    have h₁ : rimPeriodic (a j + r * (A j - a j)) ∈ G j '' closedBall 0 1 :=
      image_mono sphere_subset_closedBall ((hG j (by omega)).2.2.1.superset
        (.inr (mem_image_of_mem _ ⟨by nlinarith [hr.1, hA.2], by nlinarith [hr.2, hA.2, hB.1]⟩)))
    have h₂ : y ∈ G (j + 1 + 1) '' closedBall 0 1 := by
      refine image_mono sphere_subset_closedBall ((hG _ (by omega)).2.2.1.superset (.inr
        (image_mono (Icc_subset_Icc ?_ le_rfl) hy)))
      linarith [hA₂.2]
    rcases h.eq_or_glue hG (show j ≤ j + 1 + 1 by omega) (by omega) h₁ h₂ e.symm with
      ⟨he, -⟩ | ⟨-, -, he⟩
    · omega
    · have := he (hglue_free j (by omega) r hr).2
      omega
  · intro j hj
    rintro _ ⟨s, hs, rfl⟩
    rw [hDim, (hG j (by omega)).2.2.1, image_one_sub]
    rw [ht' j (by omega), ht' (j + 1) (by omega)] at hs
    have hlt := h.t_lt j (by omega)
    refine ⟨_, .inl ⟨(s - t j) / (t (j + 1) - t j), ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩, rfl⟩, ?_⟩
    rw [h.face_eq j (by omega) _ ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩, div_mul_cancel₀ _ (by linarith),
      add_sub_cancel]
  · intro j hj x hx
    have hj' : j < L + 1 := by omega
    rw [hDim, (hG j hj').2.2.1, image_one_sub] at hx
    obtain ⟨_, ⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩ := hx
    · rw [h.face_eq j hj' r hr]
      exact .inl (.inl (mem_image_of_mem γ (h.time_mem hj' hr).2))
    rcases le_total x (A j) with h₁ | h₁
    · rcases hj.eq_or_lt with rfl | hlt
      · refine .inl (.inr (face_rim_mem_boundary hb (h.last j rfl) ?_))
        push_cast
        exact ⟨by linarith [hx.1, (h.a_mem j hj').1], by linarith⟩
      · exact .inr (.inr ⟨hlt, h.glue_image hj' ▸ mem_image_of_mem _
          (mem_image_of_mem _ ⟨hx.1, h₁⟩)⟩)
    rcases le_total x (B j) with h₂ | h₂
    · refine .inl (.inr ?_)
      rcases h.turn_or_pass j hj' with e | ⟨e, hp⟩
      · rw [le_antisymm (e ▸ h₂) h₁, rimPeriodic_intCast]
        exact hb (T.face_vertex_mem_marked _ _)
      · refine face_rim_mem_boundary hb hp ⟨h₁, ?_⟩
        rw [e] at h₂
        push_cast at h₂
        exact h₂
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact .inl (.inr (face_rim_mem_boundary hb h.start.2
          ⟨h₂, by linarith [hx.2, (h.b_mem 0 hj').2]⟩))
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact .inr (.inl ⟨i, rfl, (h.glue_image_next hj').symm ▸
          mem_image_of_mem _ (mem_image_of_mem _ ⟨h₂, hx.2⟩)⟩)
  · intro i k hik hk x hx
    rw [hDim, hDim] at hx
    obtain ⟨⟨y, hy, rfl⟩, y', hy', e⟩ := hx
    rcases h.eq_or_glue hG (show i ≤ k + 1 by omega) (by omega) hy hy' e.symm with
      ⟨he, -⟩ | ⟨-, he, -⟩
    · omega
    · exact he k hik (by omega)

end BoundaryStrip

end Canon.IdealTriangulation

end
