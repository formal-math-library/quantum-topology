import Canon.Lemmas.Skein.Stated.SquareOrientedChart
import Canon.Skein.Stated.MarkedSurfaceSum

/-!
# Two bigons glued to a bigon

The bigon is the square with its lower and its upper side as edges, both run along the boundary:
the lower side from left to right, the upper side from right to left. Two bigons, one put on top
of the other, give a bigon again.

## Main definitions

* `GluedBigons.bigon`: the square with its lower and its upper side as edges.
* `GluedBigons.proj`: the map of two squares onto the lower and the upper half of one square.
-/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace GluedBigons

open SquareEdgeChart (Square)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The sign `1` for `false` and `-1` for `true`. -/
def sgn (b : Bool) : ℝ := cond b (-1) 1

theorem sgn_eq (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

theorem sgn_mul_mem (b : Bool) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sgn b * a ∈ Icc (-1 : ℝ) 1 := by
  rcases sgn_eq b with h | h <;> rw [h] <;> constructor <;> linarith [ha.1, ha.2]

theorem neg_sgn_mem (b : Bool) : -sgn b ∈ Icc (-1 : ℝ) 1 := by
  rcases sgn_eq b with h | h <;> rw [h] <;> norm_num

/-- The lower side of the square, from left to right, for `false`, and the upper side, from right
to left, for `true`. -/
def side (b : Bool) : C(I, Square) :=
  ⟨fun t => (⟨sgn b * (2 * t - 1), sgn_mul_mem b ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
    ⟨-sgn b, neg_sgn_mem b⟩), (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const⟩

theorem side_fst (b : Bool) (t : I) : ((side b t).1 : ℝ) = sgn b * (2 * t - 1) := rfl

theorem side_snd (b : Bool) (t : I) : ((side b t).2 : ℝ) = -sgn b := rfl

/-- The bigon: the square with its lower and its upper side as edges. -/
def bigon : ArcMarkedSurface SquareEdgeChart.model Square where
  Edge := Bool
  edge := side
  injective := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h1 := congrArg (fun p : Square => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
    simp only [side_fst, side_snd] at h1 h2
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> first | rfl | (exfalso; norm_num [sgn] at h2)
    refine Prod.ext rfl (Subtype.ext ?_)
    rcases sgn_eq b with h | h <;> rw [h] at h1 <;> linarith
  edge_mem b t := (SquareEdgeChart.mem_boundary _).2 (Or.inl (by
    rw [side_snd]; cases b <;> simp [sgn]))
  finrank_eq := Fact.out
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The bigon is a disc with two edges on its boundary circle. -/
theorem isBigon_bigon : bigon.IsBigon := by
  have hD : ∀ p : Square, ((p.1 : ℝ), (p.2 : ℝ)) ∈ diskWithHoles 0 := fun p =>
    ⟨mem_closedBall_zero_iff.2 (max_le (abs_le.2 p.1.2) (abs_le.2 p.2.2)), fun hp =>
      (mem_iUnion.1 hp).choose.elim0⟩
  have hB : ∀ q : diskWithHoles 0, |(q : ℝ × ℝ).1| ≤ 1 ∧ |(q : ℝ × ℝ).2| ≤ 1 := fun q =>
    max_le_iff.1 (mem_closedBall_zero_iff.1 q.2.1)
  let h : Square ≃ₜ diskWithHoles 0 :=
    { toFun := fun p => ⟨((p.1 : ℝ), (p.2 : ℝ)), hD p⟩
      invFun := fun q => (⟨q.1.1, abs_le.1 (hB q).1⟩, ⟨q.1.2, abs_le.1 (hB q).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) hD
      continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
        (Continuous.subtype_mk (by fun_prop) _) }
  have hn : ∀ (b : Bool) (t : I), |((side b t).2 : ℝ)| = 1 := fun b t => by
    rw [side_snd]
    rcases sgn_eq b with h | h <;> rw [h] <;> norm_num
  exact ⟨(Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool, h, fun b t =>
    (congrArg (max |((side b t).1 : ℝ)|) (hn b t)).trans (max_eq_right (abs_le.2 (side b t).1.2))⟩

/-- The lower half of the square, for `false`, and the upper half, for `true`, as an image of the
square. -/
def half (b : Bool) : C(Square, Square) :=
  ⟨fun w => (w.1, ⟨((w.2 : ℝ) - sgn b) / 2, by
      have h := neg_sgn_mem b
      constructor <;> linarith [w.2.2.1, w.2.2.2, h.1, h.2]⟩),
    continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩

theorem half_fst (b : Bool) (w : Square) : (half b w).1 = w.1 := rfl

theorem half_snd (b : Bool) (w : Square) : ((half b w).2 : ℝ) = ((w.2 : ℝ) - sgn b) / 2 := rfl

theorem injective_half (b : Bool) : Injective (half b) := fun v w h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
  simp only [half_fst, half_snd] at h1 h2
  exact Prod.ext h1 (Subtype.ext (by linarith))

/-- The lower half has the lower side of the square, the upper half its upper side. -/
theorem half_side (b : Bool) (t : I) : half b (side b t) = side b t :=
  Prod.ext rfl (Subtype.ext (by rw [half_snd, side_snd]; ring))

/-- Each half keeps the orientation: an oriented cube chart of the thickened square goes to an
oriented cube chart. -/
theorem half_comp_mem (b : Bool) {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    ((half b).prodMap (.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ))
  have hdet : 0 < LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
    rw [show (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = LinearMap.prodMap LinearMap.id
        (LinearMap.prodMap ((1 / 2 : ℝ) • LinearMap.id) LinearMap.id) from
      LinearMap.ext fun _ => rfl, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul]
    simp
  refine SquareOrientedChart.prodMap_comp_mem (half b) (fun v => L v + (0, -sgn b / 2, 0))
    (fun w => ?_) (injective_half b).injOn
    (fun v _ _ => ⟨(L.contDiff.add contDiff_const).contDiffAt, ?_⟩) hβ
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [L, SquareOrientedChart.coord, half_fst]
    · simp [L, SquareOrientedChart.coord, half_snd]
      ring
    · simp [L, SquareOrientedChart.coord]
  · rw [fderiv_add_const, L.fderiv]
    exact hdet

/-- An oriented cube chart keeps off the edges of the bigon. -/
theorem notMem_range_side {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) (q : SkeinCube) (b : Bool) :
    (β q).1 ∉ range (side b) := by
  obtain ⟨U, T, -, hc, -, hT, hβT⟩ := SquareOrientedChart.exists_of_mem hβ
  rintro ⟨t, ht⟩
  have h := (SquareOrientedChart.coord_mem_Ioo ((hT _ (hc q.2)).1.differentiableAt (by simp))
    (hT _ (hc q.2)).2).2
  rw [← hβT, ← ht, side_snd] at h
  cases b <;> norm_num [sgn] at h

/-- The bigon with its two edges run against the boundary. -/
def turned : ArcMarkedSurface SquareEdgeChart.model Square where
  Edge := Bool
  edge b := (side b).comp ⟨σ, continuous_symm⟩
  injective := by
    rintro ⟨b, t⟩ ⟨b', t'⟩ h
    have h := Prod.mk.inj (bigon.injective (a₁ := (b, σ t)) (a₂ := (b', σ t')) h)
    exact Prod.ext h.1 (symm_bijective.injective h.2)
  edge_mem b t := bigon.edge_mem b (σ t)
  finrank_eq := Fact.out
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The projection of two bigons onto one: the first bigon is the lower half and the second one
the upper half. -/
def proj : C(Square ⊕ Square, Square) :=
  ⟨Sum.elim (half false) (half true), (half false).continuous.sumElim (half true).continuous⟩

theorem surjective_proj : Surjective proj := fun w => by
  by_cases h : (w.2 : ℝ) ≤ 0
  · refine ⟨.inl (w.1, ⟨2 * w.2 + 1, by linarith [w.2.2.1], by linarith⟩), Prod.ext rfl ?_⟩
    exact Subtype.ext (by rw [show proj (.inl _) = half false _ from rfl, half_snd]; simp [sgn])
  · refine ⟨.inr (w.1, ⟨2 * w.2 - 1, by linarith, by linarith [w.2.2.2]⟩), Prod.ext rfl ?_⟩
    exact Subtype.ext (by rw [show proj (.inr _) = half true _ from rfl, half_snd]; simp [sgn])

theorem isQuotientMap_proj : IsQuotientMap proj :=
  proj.continuous.isClosedMap.isQuotientMap proj.continuous surjective_proj

/-- The upper side of the first bigon meets the lower side of the second one, run backwards. -/
theorem proj_side (t : I) : proj (.inl (side true t)) = proj (.inr (side false (σ t))) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show -1 * (2 * (t : ℝ) - 1) = 1 * (2 * (1 - (t : ℝ)) - 1)
    ring
  · show (- -1 - (1 : ℝ)) / 2 = (-1 - -1) / 2
    norm_num

/-- Two points of different bigons have one image exactly when they lie at one another on the two
glued sides. -/
theorem proj_inl_eq_inr_iff (v w : Square) :
    proj (.inl v) = proj (.inr w) ↔ ∃ t, v = side true t ∧ w = side false (σ t) := by
  constructor
  · intro h
    have h1 := congrArg (fun p : Square => (p.1 : ℝ)) h
    have h2 := congrArg (fun p : Square => (p.2 : ℝ)) h
    replace h1 : (v.1 : ℝ) = w.1 := h1
    replace h2 : ((v.2 : ℝ) - 1) / 2 = ((w.2 : ℝ) - -1) / 2 := h2
    have hv : (v.2 : ℝ) = 1 := by linarith [v.2.2.2, w.2.2.1]
    have hw : (w.2 : ℝ) = -1 := by linarith
    refine ⟨⟨(1 - v.1) / 2, by linarith [v.1.2.2], by linarith [v.1.2.1]⟩,
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), Prod.ext (Subtype.ext ?_) (Subtype.ext hw)⟩
    · show (v.1 : ℝ) = -1 * (2 * ((1 - v.1) / 2) - 1)
      ring
    · rw [hv, side_snd]
      simp [sgn]
    · show (w.1 : ℝ) = 1 * (2 * (1 - (1 - v.1) / 2) - 1)
      rw [← h1]
      ring
  · rintro ⟨t, rfl, rfl⟩
    exact proj_side t

/-- The upper edge of the first bigon is to be glued to the lower edge of the second one. -/
def seam (_ : Unit) : (bigon.sum bigon).Edge × (bigon.sum bigon).Edge :=
  (Sum.inl true, Sum.inr false)

/-- The two edges which are not glued are the lower and the upper edge of the glued bigon. -/
def keptEdges : {c : (bigon.sum bigon).Edge // ∀ i, c ≠ (seam i).1 ∧ c ≠ (seam i).2} ≃ Bool where
  toFun c := Sum.elim (fun _ => false) (fun _ => true) c.1
  invFun b := ⟨cond b (Sum.inr true) (Sum.inl false), fun _ => by
    cases b <;> exact ⟨nofun, nofun⟩⟩
  left_inv := by
    rintro ⟨(b | b), h⟩
    · cases b
      · rfl
      · exact absurd rfl (h ()).1
    · cases b
      · exact absurd rfl (h ()).2
      · rfl
  right_inv b := by cases b <;> rfl

/-- The kept edges are the edges of the glued bigon, with their parametrisations. -/
theorem edge_keptEdges (c : {c : (bigon.sum bigon).Edge // ∀ i, c ≠ (seam i).1 ∧ c ≠ (seam i).2})
    (t : I) : bigon.edge (keptEdges c) t = proj ((bigon.sum bigon).edge c t) := by
  obtain ⟨(b | b), h⟩ := c
  · cases b
    · exact (half_side false t).symm
    · exact absurd rfl (h ()).1
  · cases b
    · exact absurd rfl (h ()).2
    · exact (half_side true t).symm

/-- The product chart along an edge of the bigon, on the whole space: the edge is the face
`y = -1` of the cube. -/
def edgeMap (b : Bool) (v : ℝ × ℝ × ℝ) : ThickenedSquare :=
  ((clamp (sgn b * v.1), clamp (sgn b * ((v.2.1 - 1) / 2))), clamp v.2.2)

theorem continuous_edgeMap (b : Bool) : Continuous (edgeMap b) :=
  ((continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))).prodMk
    (continuous_clamp.comp (by fun_prop))

theorem coord_edgeMap (b : Bool) {v : ℝ × ℝ × ℝ} (h1 : v.1 ∈ Icc (-1 : ℝ) 1)
    (h2 : v.2.1 ∈ Icc (-1 : ℝ) 1) (h3 : v.2.2 ∈ Icc (-1 : ℝ) 1) :
    SquareOrientedChart.coord (edgeMap b v) =
      (sgn b * v.1, sgn b * ((v.2.1 - 1) / 2), v.2.2) :=
  Prod.ext (SquareEdgeChart.coe_clamp (sgn_mul_mem b h1))
    (Prod.ext (SquareEdgeChart.coe_clamp (sgn_mul_mem b
      ⟨by linarith [h2.1], by linarith [h2.2]⟩)) (SquareEdgeChart.coe_clamp h3))

/-- The product chart along an edge of the bigon. -/
def edgeChart (b : Bool) : C(SkeinCube, ThickenedSquare) :=
  ⟨fun p => edgeMap b p.1, (continuous_edgeMap b).comp continuous_subtype_val⟩

theorem coord_edgeChart (b : Bool) (p : SkeinCube) :
    SquareOrientedChart.coord (edgeChart b p) =
      (sgn b * p.1.1, sgn b * ((p.1.2.1 - 1) / 2), p.1.2.2) :=
  coord_edgeMap b ⟨p.2.1.1, p.2.2.1⟩ ⟨p.2.1.2.1, p.2.2.2.1⟩ ⟨p.2.1.2.2, p.2.2.2.2⟩

/-- The edges of the bigon run along its boundary. -/
theorem isPositive_bigon : bigon.IsPositive squareOrientation := by
  intro b
  have hs : sgn b * sgn b = 1 := by rcases sgn_eq b with h | h <;> rw [h] <;> norm_num
  refine ⟨edgeChart b, ?_, ?_, fun p q => ⟨?_, fun h1 h2 => ?_⟩, fun t => ?_⟩
  · refine ((edgeChart b).continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
    have h := (coord_edgeChart b p).symm.trans ((congrArg _ h).trans (coord_edgeChart b q))
    simp only [Prod.mk.injEq] at h
    have hm : ∀ {x y : ℝ}, sgn b * x = sgn b * y → x = y := fun {x y} h => by
      rcases sgn_eq b with h' | h' <;> rw [h'] at h <;> linarith
    exact Subtype.ext (Prod.ext (hm h.1) (Prod.ext (by linarith [hm h.2.1]) h.2.2))
  · let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
      ((sgn b / 2) • ContinuousLinearMap.id ℝ ℝ).prodMap
        (((sgn b / 4) • ContinuousLinearMap.id ℝ ℝ).prodMap
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
    have hdet : 0 < LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
      rw [show (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = LinearMap.prodMap ((sgn b / 2) • LinearMap.id)
          (LinearMap.prodMap ((sgn b / 4) • LinearMap.id) ((1 / 2 : ℝ) • LinearMap.id)) from
        LinearMap.ext fun _ => rfl, LinearMap.det_prodMap, LinearMap.det_prodMap,
        LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_smul]
      simp only [LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
      nlinarith
    have hU : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2) :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hco : ∀ v ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2,
        SquareOrientedChart.coord (edgeMap b ((1 / 2 : ℝ) • v)) = L v + (0, -sgn b / 2, 0) := by
      rintro v ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      rw [coord_edgeMap b (v := (1 / 2 : ℝ) • v)]
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [L] <;> ring
      all_goals simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; constructor <;> linarith
    refine SquareOrientedChart.mem_of hU (fun v hv => ?_)
      (T := fun v => edgeMap b ((1 / 2 : ℝ) • v))
      (fun v _ => ((continuous_edgeMap b).comp (continuous_const_smul _)).continuousAt)
      (fun v hv w hw h => ?_) (fun v hv => ?_) fun q => rfl
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hv
      simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := (hco v hv).symm.trans ((congrArg _ h).trans (hco w hw))
      exact (SquareOrientedChart.equivOfDetPos L hdet).injective (add_right_cancel h)
    · have he : (fun y => SquareOrientedChart.coord (edgeMap b ((1 / 2 : ℝ) • y))) =ᶠ[𝓝 v]
          fun y => L y + (0, -sgn b / 2, 0) :=
        Filter.mem_of_superset (hU.mem_nhds hv) hco
      refine ⟨(L.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq, fderiv_add_const, L.fderiv]
      exact hdet
  · exact congrArg (fun w => w.2.2) (coord_edgeChart b p)
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (congrArg Prod.fst (coord_edgeChart b p)).trans
        ((congrArg _ h1).trans (congrArg Prod.fst (coord_edgeChart b q)).symm)
    · exact (congrArg (fun w => w.2.1) (coord_edgeChart b p)).trans
        ((congrArg (fun y => sgn b * ((y - 1) / 2)) h2).trans
          (congrArg (fun w => w.2.1) (coord_edgeChart b q)).symm)
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst (coord_edgeChart b (SkeinCube.bottomEdge t))
    · refine (congrArg (fun w => w.2.1) (coord_edgeChart b (SkeinCube.bottomEdge t))).trans ?_
      show sgn b * ((-1 - 1) / 2) = -sgn b
      ring

end GluedBigons
