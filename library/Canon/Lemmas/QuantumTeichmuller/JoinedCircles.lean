/-
The 3-sphere as the join of two circles, glued from one tetrahedron.
-/
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FaceSigns
import Canon.Lemmas.Knot.GreatCircleDisc
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.FoldMap
import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# The 3-sphere as the join of two circles

A tetrahedron is the join of its edges `01` and `23`.  Gluing the side opposite to `0` to the one
opposite to `1`, and the side opposite to `2` to the one opposite to `3`, closes both edges to
circles, so the quotient is the join of two circles, the 3-sphere.  It has two vertices, and the
edges `01` and `23` are great circles.

## Main definitions

* `QuantumTeichmuller.JoinedCircles.joined`: the ordered triangulation.
* `QuantumTeichmuller.JoinedCircles.joinedGlued`: the triangulation of the sphere.

## Main results

* `QuantumTeichmuller.JoinedCircles.card_vertex_ne_one`: there is more than one vertex.
* `QuantumTeichmuller.JoinedCircles.image_edge01`: the edge `01` is the unknot.
-/

noncomputable section

open Filter Metric
open scoped Manifold Topology

namespace QuantumTeichmuller.JoinedCircles

open FurtherTheory.TriangulationSigns TrefoilSphere
open TuraevViro (GluedSpace GluedTetrahedra)

/-! ## The map of the tetrahedron -/

/-- The point of the plane with the squared norm `a + b`, at the part `b / (a + b)` of a turn. -/
def planePoint (a b : ℝ) : ℂ :=
  (Real.sqrt (a + b) : ℂ) * turn (b / (a + b))

theorem norm_planePoint (a b : ℝ) : ‖planePoint a b‖ = Real.sqrt (a + b) := by
  simp [planePoint, norm_turn, abs_of_nonneg]

theorem continuous_planePoint {T : Type*} [TopologicalSpace T] {f g : T → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => planePoint (f t) (g t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases h : f t + g t = 0
  · have h0 : planePoint (f t) (g t) = 0 := by simp [planePoint, h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_planePoint]
    simpa [h] using (hf.add hg).sqrt.tendsto t
  · exact (Complex.continuous_ofReal.comp (hf.add hg).sqrt).continuousAt.mul
      (continuous_turn.continuousAt.comp (hg.continuousAt.div (hf.add hg).continuousAt h))

/-- Two pairs with the same point are equal, or one of them is at the beginning and the other at the
end of the turn. -/
theorem planePoint_eq {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h : planePoint a b = planePoint a' b') :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a ∧ (a = 0 ∨ b = 0)) := by
  have hs : a + b = a' + b' := by
    have := congrArg norm h
    rw [norm_planePoint, norm_planePoint] at this
    exact (Real.sqrt_inj (by positivity) (by positivity)).1 this
  by_cases h0 : a + b = 0
  · left; constructor <;> linarith
  have hr : ((Real.sqrt (a + b) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0))).ne'
  rw [planePoint, planePoint, ← hs] at h
  obtain ⟨n, hn⟩ := turn_eq_iff.1 (mul_left_cancel₀ hr h)
  have hp : 0 < a + b := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hn' : b = b' + n * (a + b) := by
    field_simp at hn
    linarith
  have h1 : (n : ℝ) ≤ 1 := by
    by_contra hlt
    nlinarith
  have h2 : (-1 : ℝ) ≤ n := by
    by_contra hlt
    nlinarith
  have h1' : n ≤ 1 := by exact_mod_cast h1
  have h2' : -1 ≤ n := by exact_mod_cast h2
  interval_cases n <;> push_cast at hn'
  · exact Or.inr ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith, Or.inl (by linarith)⟩

/-- Every point of the plane is one of these. -/
theorem exists_planePoint_eq (z : ℂ) : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ planePoint a b = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, 0, le_rfl, le_rfl, by simp [planePoint]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  obtain ⟨t, ht⟩ := exists_turn_eq (z := z / (‖z‖ : ℂ)) (by simp [hn])
  have hf : turn (Int.fract t) = z / (‖z‖ : ℂ) := by
    rw [← ht, turn_eq_iff]
    exact ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩
  refine ⟨‖z‖ ^ 2 * (1 - Int.fract t), ‖z‖ ^ 2 * Int.fract t,
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Int.fract_lt_one t).le),
    mul_nonneg (sq_nonneg _) (Int.fract_nonneg t), ?_⟩
  have e : ‖z‖ ^ 2 * (1 - Int.fract t) + ‖z‖ ^ 2 * Int.fract t = ‖z‖ ^ 2 := by ring
  rw [planePoint, e, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn), hf, Real.sqrt_sq (norm_nonneg z)]
  exact mul_div_cancel₀ z (by exact_mod_cast hn)

/-- The image of a point of the tetrahedron: on the join of the circles `(z, 0)` and `(0, w)`. -/
def joinPoint (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(planePoint (x 0) (x 1)).re, (planePoint (x 0) (x 1)).im,
    (planePoint (x 2) (x 3)).re, (planePoint (x 2) (x 3)).im]

theorem re_sq_add_im_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (planePoint a b).re ^ 2 + (planePoint a b).im ^ 2 = a + b := by
  rw [← Real.sq_sqrt (add_nonneg ha hb), ← norm_planePoint, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_joinPoint {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : ‖joinPoint x‖ = 1 := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [joinPoint, Real.norm_eq_abs, sq_abs]
  have h1 := re_sq_add_im_sq (hx.1 0) (hx.1 1)
  have h2 := re_sq_add_im_sq (hx.1 2) (hx.1 3)
  simp
  linarith

theorem continuous_joinPoint : Continuous joinPoint := by
  have h1 : Continuous fun x : Fin 4 → ℝ => planePoint (x 0) (x 1) :=
    continuous_planePoint (continuous_apply 0) (continuous_apply 1)
  have h2 : Continuous fun x : Fin 4 → ℝ => planePoint (x 2) (x 3) :=
    continuous_planePoint (continuous_apply 2) (continuous_apply 3)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp h1, Complex.continuous_im.comp h1,
    Complex.continuous_re.comp h2, Complex.continuous_im.comp h2]

theorem joinPoint_eq_iff {x y : Fin 4 → ℝ} : joinPoint x = joinPoint y ↔
    planePoint (x 0) (x 1) = planePoint (y 0) (y 1) ∧
      planePoint (x 2) (x 3) = planePoint (y 2) (y 3) := by
  refine ⟨fun h => ?_, fun h => by rw [joinPoint, h.1, h.2]; rfl⟩
  have hc (i : Fin 4) := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  exact ⟨Complex.ext (hc 0) (hc 1), Complex.ext (hc 2) (hc 3)⟩

/-! ## The triangulation -/

/-- A tetrahedron of the sign `ε` with the side opposite to `0` glued to the one opposite to `1`,
and the side opposite to `2` to the one opposite to `3`. -/
def joined (ε : ℤˣ) : OrderedTriangulation where
  Tet := Unit
  sign _ := ε
  partner s := (s.1, ![1, 0, 3, 2] s.2)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by revert ε; decide

/-- The sides of the two faces. -/
def side : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), ![![0, 1], ![2, 3]] p.1 (if p.2 then 1 else 0))
  invFun s := (![0, 0, 1, 1] s.2, ![false, true, false, true] s.2)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The gluings of the two faces. -/
def perm : Fin 2 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1, Equiv.swap 2 3]

/-- The glued tetrahedron. -/
abbrev JoinSpace : Type :=
  GluedSpace side perm fun _ _ => False

/-- A point of the tetrahedron is glued to the one with the coordinates `0` and `1`, or `2` and `3`,
exchanged if one of these is zero. -/
theorem mk_swap (f : Fin 2) {x y : TuraevViro.truncatedTetrahedron fun _ => False}
    (h : x.1 (side (f, false)).2 = 0 ∨ x.1 (side (f, true)).2 = 0) (hy : y.1 = x.1 ∘ perm f) :
    (Quot.mk _ ⟨(), x⟩ : JoinSpace) = Quot.mk _ ⟨(), y⟩ := by
  have hp : ∀ f, (perm f).symm = perm f := by decide
  have he : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2 := by decide
  rcases h with h | h
  · exact Quot.sound ⟨f, rfl, h, rfl, by rw [hy, hp]⟩
  · refine (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm
    · show y.1 (side (f, false)).2 = 0
      rw [hy, Function.comp_apply, he, h]
    · show x.1 = y.1 ∘ (perm f).symm
      rw [hy, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The map of the glued tetrahedron to the sphere. -/
def joinMap : JoinSpace → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun p => ⟨joinPoint p.2.1, by simpa using norm_joinPoint p.2.2.1⟩) fun p q h => by
    obtain ⟨f, -, h2, -, h4⟩ := h
    have key : ∀ a, planePoint 0 a = planePoint a 0 := fun a => by
      by_cases ha : a = 0
      · rw [ha]
      · simp [planePoint, ha, turn]
    refine Subtype.ext (joinPoint_eq_iff.2 ?_)
    rw [h4]
    fin_cases f
    · have h2' : (p.2 : Fin 4 → ℝ) 0 = 0 := h2
      simp [perm, Equiv.swap_apply_def, h2', key]
    · have h2' : (p.2 : Fin 4 → ℝ) 2 = 0 := h2
      simp [perm, Equiv.swap_apply_def, h2', key]

theorem continuous_joinMap : Continuous joinMap :=
  continuous_quot_lift _ (continuous_sigma fun _ =>
    (continuous_joinPoint.comp continuous_subtype_val).subtype_mk _)

theorem injective_joinMap : Function.Injective joinMap := by
  intro a b h
  obtain ⟨⟨⟨⟩, x⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨⟨⟩, y⟩, rfl⟩ := Quot.exists_rep b
  obtain ⟨h01, h23⟩ := joinPoint_eq_iff.1 (congrArg Subtype.val h)
  have hx := x.2.1
  have hy := y.2.1
  have hsx := hx.2
  rw [Fin.sum_univ_four] at hsx
  have key01 := planePoint_eq (hx.1 0) (hx.1 1) (hy.1 0) (hy.1 1) h01
  have key23 := planePoint_eq (hx.1 2) (hx.1 3) (hy.1 2) (hy.1 3) h23
  let z : TuraevViro.truncatedTetrahedron fun _ => False := ⟨![y.1 0, y.1 1, x.1 2, x.1 3],
    ⟨fun i => by fin_cases i; exacts [hy.1 0, hy.1 1, hx.1 2, hx.1 3], by
      rw [Fin.sum_univ_four]
      show y.1 0 + y.1 1 + x.1 2 + x.1 3 = 1
      rcases key01 with ⟨e0, e1⟩ | ⟨e0, e1, -⟩ <;> linarith⟩, fun _ h => h.elim⟩
  trans (Quot.mk _ ⟨(), z⟩ : JoinSpace)
  · rcases key01 with ⟨e0, e1⟩ | ⟨e0, e1, h0⟩
    · congr 2
      exact Subtype.ext (funext fun i => by fin_cases i <;> simp [z, e0, e1])
    · exact mk_swap 0 h0 (funext fun i => by
        fin_cases i <;> simp [z, e0, e1, perm, Equiv.swap_apply_def])
  · rcases key23 with ⟨e0, e1⟩ | ⟨e0, e1, h0⟩
    · congr 2
      exact Subtype.ext (funext fun i => by fin_cases i <;> simp [z, e0, e1])
    · exact mk_swap 1 h0 (funext fun i => by
        fin_cases i <;> simp [z, e0, e1, perm, Equiv.swap_apply_def])

theorem surjective_joinMap : Function.Surjective joinMap := by
  intro p
  obtain ⟨a, b, ha, hb, hz⟩ := exists_planePoint_eq ⟨p.1 0, p.1 1⟩
  obtain ⟨c, d, hc, hd, hw⟩ := exists_planePoint_eq ⟨p.1 2, p.1 3⟩
  have hs : ∑ i, ![a, b, c, d] i = 1 := by
    have h1 := re_sq_add_im_sq ha hb
    have h2 := re_sq_add_im_sq hc hd
    have hp := norm_eq_of_mem_sphere p
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hp
    simp only [Real.norm_eq_abs, sq_abs] at hp
    rw [hz] at h1
    rw [hw] at h2
    rw [Fin.sum_univ_four]
    show a + b + c + d = 1
    linarith
  refine ⟨Quot.mk _ ⟨(), ⟨![a, b, c, d], ⟨fun i => by fin_cases i <;> assumption, hs⟩,
    fun _ h => h.elim⟩⟩, Subtype.ext ?_⟩
  show joinPoint ![a, b, c, d] = p.1
  ext i
  fin_cases i <;> simp [joinPoint, hz, hw]

/-- The glued tetrahedron is the sphere. -/
@[reducible] def joinedGlued :
    GluedTetrahedra ↥(Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) where
  Tet := Unit
  Face := Fin 2
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI : CompactSpace (TuraevViro.truncatedTetrahedron fun _ => False) := by
      have h : (TuraevViro.truncatedTetrahedron fun _ => False) = stdSimplex ℝ (Fin 4) :=
        Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, fun _ h => h.elim⟩⟩
      rw [h]
      infer_instance
    haveI : CompactSpace JoinSpace := inferInstanceAs (CompactSpace (Quot _))
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective joinMap ⟨injective_joinMap, surjective_joinMap⟩)
      continuous_joinMap).trans (Homeomorph.Set.univ _).symm

theorem partner_side (ε : ℤˣ) (f : Fin 2) :
    (joined ε).partner (side (f, false)) = side (f, true) ∧
      ∀ k : Fin 3, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k := by
  have h : ∀ f, (![1, 0, 3, 2] (side (f, false)).2 : Fin 4) = (side (f, true)).2 ∧
      ∀ k : Fin 3, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k := by
    decide
  exact ⟨Prod.ext rfl (h f).1, (h f).2⟩

/-- A space with the gluing of `joined ε` and no vertex cut off has more than one vertex: the
vertices `0`, `1` are never glued to `2`, `3`. -/
theorem card_vertex_ne_one {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {ε : ℤˣ}
    {φ : (joined ε).Tet ≃ T.Tet}
    (h : ∀ f : T.Face,
      (joined ε).partner (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) =
          (φ.symm (T.side (f, true)).1, (T.side (f, true)).2) ∧
        ∀ k : Fin 3,
          T.perm f ((T.side (f, false)).2.succAbove k) = (T.side (f, true)).2.succAbove k)
    (hI : ∀ t a, ¬ T.ideal t a) : Nat.card T.Vertex ≠ 1 := fun hV => by
  have key : ∀ (i : Fin 4) (k : Fin 3), (![0, 0, 1, 1] : Fin 4 → Fin 2)
      ((![1, 0, 3, 2] i : Fin 4).succAbove k) = ![0, 0, 1, 1] (i.succAbove k) := by decide
  let pos : T.Vertex → Fin 2 := Quot.lift (fun x => ![0, 0, 1, 1] x.1.2) fun x y hxy => by
    obtain ⟨f, -, h2, h3⟩ := hxy
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
    have e : ![1, 0, 3, 2] (T.side (f, false)).2 = (T.side (f, true)).2 :=
      congrArg Prod.snd (h f).1
    rw [h3, ← hk, (h f).2, ← e, key]
  have hsurj : Function.Surjective pos := fun a => by
    fin_cases a
    exacts [⟨Quot.mk _ ⟨(φ (), 0), hI _ _⟩, rfl⟩, ⟨Quot.mk _ ⟨(φ (), 2), hI _ _⟩, rfl⟩]
  have := Nat.card_le_card_of_surjective pos hsurj
  simp [hV] at this

/-- The tetrahedron has the local sign `1` or `-1` at its barycentre. -/
theorem exists_map_hasLocalSign
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (ε : ℤˣ) (g : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : TuraevViro.truncatedTetrahedron fun _ => False),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) →
          g y = (joinedGlued.homeo (Quot.mk _ ⟨(), x⟩) :
            sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) ε := by
  obtain ⟨s, hs⟩ := exists_hasLocalSign_pieceMap joinedGlued o ()
  obtain ⟨ε, rfl⟩ := Int.isUnit_iff.2 hs.eq_one_or_neg_one
  exact ⟨ε, exists_hasLocalSign_of_pieceMap hs⟩

/-- The edge `01`. -/
def edge01 : TuraevViro.TetEdge :=
  ⟨{0, 1}, by decide⟩

/-- No other edge is glued to the edge `01`. -/
theorem eq_edge01 {ε : ℤˣ} {s : TuraevViro.TetEdge}
    (h : (joined ε).edge () s = (joined ε).edge () edge01) : s = edge01 := by
  have key : ∀ (i : Fin 4) (j k : Fin 3),
      ({i.succAbove j, i.succAbove k} : Finset (Fin 4)) = {0, 1} ↔
        ({(![1, 0, 3, 2] i : Fin 4).succAbove j, (![1, 0, 3, 2] i : Fin 4).succAbove k} :
          Finset (Fin 4)) = {0, 1} := by decide
  let isEdge01 : (joined ε).Edge → Prop := Quot.lift (fun v => v.2.1 = ({0, 1} : Finset (Fin 4)))
    fun v w ⟨i, j, k, _, _, h1, h2⟩ => by
      rw [h1, h2]
      exact propext (key i j k)
  exact Subtype.ext ((congrArg isEdge01 h).mpr rfl)

/-- The edge `01` is the great circle. -/
theorem image_edge01 (ε : ℤˣ) :
    {p | ∃ (t : Unit) (s : TuraevViro.TetEdge) (x : TuraevViro.truncatedTetrahedron fun _ => False),
      (joined ε).edge t s = (joined ε).edge () edge01 ∧ (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧
        (joinedGlued.homeo (Quot.mk _ ⟨t, x⟩) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = p} =
      SeifertSurface.GreatCircleDisc.unknot.carrier := by
  have h0 : planePoint 0 0 = 0 := by simp [planePoint]
  rw [SeifertSurface.GreatCircleDisc.carrier_unknot]
  ext p
  constructor
  · rintro ⟨⟨⟩, s, x, h, hx, rfl⟩
    obtain rfl := eq_edge01 h
    have h2 : x.1 2 = 0 := hx 2 (by decide)
    have h3 : x.1 3 = 0 := hx 3 (by decide)
    have hs := x.2.1.2
    rw [Fin.sum_univ_four, h2, h3, add_zero, add_zero] at hs
    have hz : planePoint (x.1 0) (x.1 1) ∈ Submonoid.unitSphere ℂ :=
      mem_sphere_zero_iff_norm.2 (by rw [norm_planePoint, hs, Real.sqrt_one])
    refine ⟨⟨_, hz⟩, Subtype.ext ((SeifertSurface.Hemisphere.knot_apply _).trans ?_)⟩
    show _ = joinPoint x.1
    rw [joinPoint, h2, h3, h0]
    rfl
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, ha, hb, hz⟩ := exists_planePoint_eq z
    have hs : a + b = 1 := by
      have h := norm_planePoint a b
      rwa [hz, Circle.norm_coe, eq_comm, Real.sqrt_eq_one] at h
    refine ⟨(), edge01, ⟨![a, b, 0, 0], ⟨fun i => by fin_cases i; exacts [ha, hb, le_rfl, le_rfl],
      by simpa [Fin.sum_univ_four] using hs⟩, fun _ h => h.elim⟩, rfl,
      fun i hi => by fin_cases i <;> simp_all [edge01], Subtype.ext ?_⟩
    rw [SeifertSurface.Hemisphere.knot_apply]
    show joinPoint ![a, b, 0, 0] = _
    simp [joinPoint, hz, h0]

end QuantumTeichmuller.JoinedCircles

end
