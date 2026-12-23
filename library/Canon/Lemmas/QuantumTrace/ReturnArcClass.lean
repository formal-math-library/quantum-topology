/-
Vertical arcs which return to the same side of a smooth ideal triangle have one isotopy class.
-/
import Canon.Lemmas.QuantumTrace.CornerArcClass

/-!
# Returning arcs of a smooth ideal triangle

Let `T` be a smooth ideal triangulation of a surface with one face whose three sides lie on three
different edges.  A vertical arc (`Skein.StatedSurfaceTangle.IsVerticalArc`) whose two end points
lie on the same side of the triangle is a returning arc.  Both ends lie over one boundary
component, so the order of their heights cannot change in an isotopy, and the two directions
along the side are not equivalent either.  This file shows that there is nothing else: two
returning arcs on the side `k` whose first end is the higher one, with their ends in the same
order in the direction of the side and with the same states, are isotopic stated tangles.

As for the corner arcs (`Skein.StatedTangle.class_eq_of_cornerArc`), the proof reads the triangle
in its plane coordinates and applies the classification of vertical planar bands of a convex
region.  The comparison arc is an arc of parabola between the two end points, through the open
triangle; it leaves and reaches the side transversally.

## Main definitions and statements

* `Surface.bezierArc P M Q`: the arc of parabola from `P` to `Q` with control point `M`.
* `Surface.isArc_bezierArc`: between two points of a side, with the control point in the open
  triangle, it is an embedded arc of the open triangle.
* `Skein.StatedTangle.class_eq_of_returnArc`: two returning arcs on one side, higher end first,
  with their ends in the same order along the side and with the same states, are isotopic.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Surface

/-! ### Arcs of parabola in the plane triangle -/

/-- The arc of parabola from `P` to `Q` with control point `M`: the point at the parameter `t`
divides in the ratio `t : 1 - t` the segment between the points which divide the segments from
`P` to `M` and from `M` to `Q` in that ratio.  The arc leaves `P` towards `M` and reaches `Q`
coming from `M`. -/
def bezierArc (P M Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • ((1 - t) • P + t • M) + t • ((1 - t) • M + t • Q)

/-- The barycentric coordinates of the points of an arc of parabola. -/
theorem planeToTriangle_bezierArc (P M Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 3) :
    planeToTriangle (bezierArc P M Q t) i = (1 - t) ^ 2 * planeToTriangle P i +
      2 * t * (1 - t) * planeToTriangle M i + t ^ 2 * planeToTriangle Q i := by
  unfold bezierArc
  rw [planeToTriangle_combo _ _ (by ring), planeToTriangle_combo _ _ (by ring),
    planeToTriangle_combo _ _ (by ring)]
  ring

/-- The velocity of an arc of parabola. -/
theorem hasDerivAt_bezierArc (P M Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (bezierArc P M Q) ((2 * (1 - t)) • (M - P) + (2 * t) • (Q - M)) t := by
  have e : bezierArc P M Q =
      fun t : ℝ => P + ((2 * t) • (M - P) + (t ^ 2) • ((P - M) + (Q - M))) := by
    funext t
    unfold bezierArc
    module
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => (2 * t) • (M - P)) ((2 * 1 : ℝ) • (M - P)) t :=
    ((hasDerivAt_id t).const_mul 2).smul_const _
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • ((P - M) + (Q - M)))
      ((2 * t : ℝ) • ((P - M) + (Q - M))) t := by
    simpa using (hasDerivAt_pow 2 t).smul_const ((P - M) + (Q - M))
  have hd : (2 * (1 - t)) • (M - P) + (2 * t) • (Q - M) =
      (2 * 1 : ℝ) • (M - P) + (2 * t : ℝ) • ((P - M) + (Q - M)) := by
    module
  rw [hd]
  exact (h1.add h2).const_add P

/-- The barycentric coordinates of the velocity of an arc of parabola. -/
theorem inner_coordGrad_derivWithin_bezierArc (i : Fin 3) (P M Q : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ⟪coordGrad i, derivWithin (bezierArc P M Q) (Icc 0 1) t⟫_ℝ =
      2 * (1 - t) * (planeToTriangle M i - planeToTriangle P i) +
        2 * t * (planeToTriangle Q i - planeToTriangle M i) := by
  rw [(hasDerivAt_bezierArc P M Q t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht), inner_add_right, inner_smul_right, inner_smul_right,
    inner_coordGrad, inner_coordGrad]

/-- The arc of parabola between two points of a side of the plane triangle at different
positions along the side, with its control point in the open triangle, is an embedded arc of the
open triangle. -/
theorem isArc_bezierArc {k : Fin 3} {P M Q : EuclideanSpace ℝ (Fin 2)} (hP : OnPlaneSide k P)
    (hQ : OnPlaneSide k Q) (hM : M ∈ openPlaneTriangle)
    (hne : planeToTriangle P (k + 1) ≠ planeToTriangle Q (k + 1)) :
    Skein.DiscArc.IsArc openPlaneTriangle P Q (bezierArc P M Q) := by
  have hc : ∀ t, planeToTriangle (bezierArc P M Q t) (k + 2) =
      2 * t * (1 - t) * planeToTriangle M (k + 2) := fun t => by
    rw [planeToTriangle_bezierArc, hP.2, hQ.2]
    ring
  have hm := hM (k + 2)
  refine ⟨?_, fun t ht t' ht' e => ?_, fun t ht h0 => ?_, fun t ht i => ?_,
    by simp [bezierArc], by simp [bezierArc]⟩
  · have : ContDiff ℝ ∞ (bezierArc P M Q) := by
      unfold bezierArc
      fun_prop
    exact this.contDiffOn
  · have e1 := hc t
    rw [e, hc t'] at e1
    have e2 := planeToTriangle_bezierArc P M Q t (k + 1)
    rw [e, planeToTriangle_bezierArc P M Q t' (k + 1)] at e2
    have e3 : (t - t') * (1 - t - t') = 0 := by
      have : (t' * (1 - t') - t * (1 - t)) * planeToTriangle M (k + 2) = 0 := by
        linear_combination (1 / 2 : ℝ) * e1
      rcases mul_eq_zero.1 this with h | h
      · linear_combination (-1 : ℝ) * h
      · exact absurd h hm.ne'
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · obtain rfl : t' = 1 - t := by linarith
      have e4 : (1 - 2 * t) * (planeToTriangle P (k + 1) - planeToTriangle Q (k + 1)) = 0 := by
        linear_combination (-1 : ℝ) * e2
      rcases mul_eq_zero.1 e4 with h' | h'
      · linarith
      · exact absurd (sub_eq_zero.1 h') hne
  · have i1 := inner_coordGrad_derivWithin_bezierArc (k + 2) P M Q ht
    have i2 := inner_coordGrad_derivWithin_bezierArc (k + 1) P M Q ht
    rw [h0, inner_zero_right, hP.2, hQ.2] at i1
    rw [h0, inner_zero_right] at i2
    have ht2 : t = 1 / 2 := by
      have : (1 - 2 * t) * planeToTriangle M (k + 2) = 0 := by
        linear_combination (-1 / 2 : ℝ) * i1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hm.ne'
    subst ht2
    apply hne
    linarith
  · rw [planeToTriangle_bezierArc]
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have := mul_pos (mul_pos (mul_pos two_pos ht.1) h1) (hM i)
    have := mul_nonneg (sq_nonneg (1 - t)) (hP.nonneg i)
    have := mul_nonneg (sq_nonneg t) (hQ.nonneg i)
    linarith

/-- The barycentre of the plane triangle is a point of the open triangle. -/
theorem barycentre_mem_openPlaneTriangle :
    (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) ∈ openPlaneTriangle := by
  intro i
  fin_cases i
  · change (0 : ℝ) < 1 - (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 0
      - (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 1
    norm_num
  · change (0 : ℝ) < (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 0
    norm_num
  · change (0 : ℝ) < (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 1
    norm_num

/-- Two points of one side of the plane triangle at the same position along the side are
equal. -/
theorem OnPlaneSide.eq_of_coord_eq {k : Fin 3} {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : OnPlaneSide k P) (hQ : OnPlaneSide k Q)
    (e : planeToTriangle P (k + 1) = planeToTriangle Q (k + 1)) : P = Q := by
  rw [← triangleToPlane_planeToTriangle P, ← triangleToPlane_planeToTriangle Q]
  congr 1
  funext i
  have sP := idealTriangle_sum hP.1 k
  have sQ := idealTriangle_sum hQ.1 k
  have hi : i = k ∨ i = k + 1 ∨ i = k + 2 := by
    fin_cases i <;> fin_cases k <;> decide
  rcases hi with rfl | rfl | rfl
  · linarith [hP.2, hQ.2]
  · exact e
  · rw [hP.2, hQ.2]

end Surface

namespace Skein

open Surface Surface.IdealTriangulation DiscArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- In a boundary tangle with one rectangle whose two ends lie over the same component of the
end locus, no height of the first end is a height of the second end. -/
theorem IsTangleParam.end_heights_ne {X : Set S} {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hcomp : connectedComponentIn X (a (0, 0)).1 = connectedComponentIn X (a (1, 0)).1)
    {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) :
    (a (0, s)).2 ≠ (a (1, s')).2 := by
  intro e
  have m0 : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have m1 : ((1 : ℝ), s') ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs'⟩
  have hmem : ∀ p ∈ bandRect,
      a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) := fun p hp => by
    rw [bandSystemSet_fin_zero_one]
    exact ⟨p, hp, rfl⟩
  have b0 := (ha.1.2.2.2.2.1 0 (0, s) m0).2 (Or.inl rfl)
  have b1 := (ha.1.2.2.2.2.1 0 (1, s') m1).2 (Or.inr rfl)
  have e0 : (a (0, s)).1 = (a (0, 0)).1 := (ha.2.1 0 0 (by simp) s hs).2
  have e1 : (a (1, s')).1 = (a (1, 0)).1 := (ha.2.1 0 1 (by simp) s' hs').2
  have h := ha.2.2.2 _ (hmem _ m0) _ (hmem _ m1) b0 b1 (by rw [e0, e1]; exact hcomp) e
  exact zero_ne_one (congrArg Prod.fst (ha.1.2.2.2.1 0 0 _ m0 _ m1 h).2)

variable [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-! ### Returning arcs -/

/-- A vertical arc whose two end points lie on one side of the plane triangle, the first end
being the higher one, has the class of the standard band over the arc of parabola between the
plane coordinates of its end points, with any control point in the open triangle. -/
theorem IsPlaneCoordinates.bandClass_bezierArc_of_isVerticalArc
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hc : IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl)
    {k : Fin 3} {K : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ : S × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hp₁ : OnPlaneSide k (pl p₁.1))
    (hp₂ : OnPlaneSide k (pl p₂.1)) (hlt : p₂.2 < p₁.2) {M : EuclideanSpace ℝ (Fin 2)}
    (hM : M ∈ openPlaneTriangle) :
    IsPlaneCoordinates.bandClass par ((𝓡∂ 2).boundary S) ε ε'
      (fun p => bezierArc (pl p₁.1) M (pl p₂.1) p.1) (fun p => -3 * p.1 + 1 * p.2) =
        some (Quot.mk _ K) := by
  obtain ⟨a, ha, hT, hvert, -, hinj, h0, h1⟩ := hK
  obtain rfl : K = arcTangle ha ε ε' := Subtype.ext hT
  subst h0 h1
  set P := pl (a (0, 0)).1 with hP_def
  set Q := pl (a (1, 0)).1 with hQ_def
  have hP : OnPlaneSide k P := hp₁
  have hQ : OnPlaneSide k Q := hp₂
  have hplinj : Function.Injective pl := fun y y' e => by
    rw [← hc.par_pl y, ← hc.par_pl y', e]
  have hne : planeToTriangle P (k + 1) ≠ planeToTriangle Q (k + 1) := fun e =>
    zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (hplinj (hP.eq_of_coord_eq hQ e)))
  have hb := hc.isPlanarBand_of_isTangleParam ha
  have hβ : IsArc openPlaneTriangle P Q (bezierArc P M Q) := isArc_bezierArc hP hQ hM hne
  have hb' := hβ.isPlanarBand_vertical (-3) one_pos
  have hinv : IsPathInvariant openPlaneTriangle P Q
      (connectedComponentIn ((𝓡∂ 2).boundary S) (par P) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (par Q))
      (IsPlaneCoordinates.bandClass par ((𝓡∂ 2).boundary S) ε ε') :=
    ⟨fun hg hz => IsPlaneCoordinates.bandClass_congr par _ ε ε' hg hz, fun hpath =>
      hc.bandClass_eq_of_isPlanarPath hpath hP.1 hP.notMem hQ.1 hQ.notMem
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par P hP.1]; exact hP.notMem))
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par Q hQ.1]; exact hQ.notMem)) ε ε'⟩
  have hm := hM (k + 2)
  have key := hinv.eq_of_vertical isOpen_openPlaneTriangle convex_openPlaneTriangle hP.notMem
    hQ.notMem hβ (e₀ := coordGrad (k + 2)) (e₁ := coordGrad (k + 2))
    (fun x hx => by rw [inner_coordGrad, hP.2, sub_zero]; exact (hx _).le)
    (by simp [inner_coordGrad, hP.2, hQ.2])
    (fun x hx => by rw [inner_coordGrad, hQ.2, sub_zero]; exact (hx _).le)
    (by simp [inner_coordGrad, hP.2, hQ.2])
    (by
      rw [inner_coordGrad_derivWithin_bezierArc _ _ _ _ ⟨le_rfl, zero_le_one⟩, hP.2]
      linarith)
    (by
      rw [inner_coordGrad_derivWithin_bezierArc _ _ _ _ ⟨zero_le_one, le_rfl⟩, hQ.2]
      linarith)
    hb hb' (fun p hp => congrArg pl (hvert p.1 hp.1 p.2 hp.2)) (fun _ _ => rfl)
    (fun t ht t' ht' e => hinj ht ht' (hplinj e)) hβ.injOn
    (fun hord s hs s' hs' => ha.end_heights_ne
      (by rwa [hP_def, hQ_def, hc.par_pl, hc.par_pl] at hord) hs hs')
    (fun _ s hs s' hs' => by
      change -3 * (0 : ℝ) + 1 * s ≠ -3 * 1 + 1 * s'
      intro e
      linarith [hs.1, hs'.2])
    (fun _ => mul_pos (sub_pos.2 hlt) (by norm_num))
  rw [← key]
  exact hc.bandClass_of_isTangleParam ha ε ε'

/-- **Returning arcs are classified by the order of their ends.**  Let `T` be a smooth ideal
triangulation with one face whose three sides lie on three different edges.  Two vertical arcs
with both end points on the side `k` of the face, whose first end is higher than the second,
with the two end points in the same order in the direction of the side and with the same states
at their ends, are isotopic stated tangles.  The order along the side is read on the parameters
`t₁`, `t₂` of the ends of the first arc and `t₁'`, `t₂'` of the ends of the second: the
differences `t₂ - t₁` and `t₂' - t₁'` have the same sign.  The arcs may be tangent to the side
at their ends; their end points and heights are arbitrary otherwise. -/
theorem StatedTangle.class_eq_of_returnArc [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (T.side f)) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (K K' : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ p₁' p₂' : S × ℝ)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hK' : K'.IsVerticalArc p₁' p₂' ε₁ ε₂)
    (hlt : p₂.2 < p₁.2) (hlt' : p₂'.2 < p₁'.2)
    (hside : ∃ t₁ t₂ t₁' t₂' : ℝ, T.IsSidePoint f k t₁ p₁.1 ∧ T.IsSidePoint f k t₂ p₂.1 ∧
      T.IsSidePoint f k t₁' p₁'.1 ∧ T.IsSidePoint f k t₂' p₂'.1 ∧
      0 < (t₂ - t₁) * (t₂' - t₁')) :
    (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ) = Quot.mk _ K' := by
  obtain ⟨par, pl, hc, hplx, hsd⟩ := h.exists_isPlaneChart f hf
  have hsp : ∀ {t : ℝ} {s : S}, T.IsSidePoint f k t s →
      OnPlaneSide k (pl s) ∧ planeToTriangle (pl s) (k + 1) = t := by
    rintro t s ⟨x, hx, hxt, rfl⟩
    refine ⟨(hsd k _).1 (T.faceMap_mem_edgeSet hx), ?_⟩
    rw [hplx, planeToTriangle_triangleToPlane x.2]
    exact hxt
  obtain ⟨t₁, t₂, t₁', t₂', hs₁, hs₂, hs₁', hs₂', ht⟩ := hside
  obtain ⟨hP, hPt⟩ := hsp hs₁
  obtain ⟨hQ, hQt⟩ := hsp hs₂
  obtain ⟨hP', hPt'⟩ := hsp hs₁'
  obtain ⟨hQ', hQt'⟩ := hsp hs₂'
  have hM := barycentre_mem_openPlaneTriangle
  have e₁ := hc.bandClass_bezierArc_of_isVerticalArc hK hP hQ hlt hM
  have e₂ := hc.bandClass_bezierArc_of_isVerticalArc hK' hP' hQ' hlt' hM
  set P := pl p₁.1 with hP_def
  set Q := pl p₂.1 with hQ_def
  set P' := pl p₁'.1 with hP'_def
  set Q' := pl p₂'.1 with hQ'_def
  set M : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3] with hM_def
  -- the arcs of parabola between the points which slide along the side
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • P + u • P' with hA_def
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • Q + u • Q' with hB_def
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, OnPlaneSide k (A u) := fun u hu =>
    hP.combo hP' (by linarith [hu.2]) hu.1 (by ring)
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, OnPlaneSide k (B u) := fun u hu =>
    hQ.combo hQ' (by linarith [hu.2]) hu.1 (by ring)
  have hAB : ∀ u ∈ Icc (0 : ℝ) 1,
      planeToTriangle (A u) (k + 1) ≠ planeToTriangle (B u) (k + 1) := by
    intro u hu
    rw [hA_def, hB_def]
    simp only
    rw [planeToTriangle_combo _ _ (by ring), planeToTriangle_combo _ _ (by ring), hPt, hQt, hPt',
      hQt']
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    rcases mul_pos_iff.1 ht with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
    · apply ne_of_lt
      by_cases hu1 : u < 1
      · nlinarith [mul_pos (sub_pos.2 hu1) ht, mul_nonneg hu.1 ht'.le]
      · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
        linarith
    · apply ne_of_gt
      by_cases hu1 : u < 1
      · nlinarith [mul_pos (sub_pos.2 hu1) (neg_pos.2 ht), mul_nonneg hu.1 (neg_pos.2 ht').le]
      · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
        linarith
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin 2)}, OnPlaneSide k x →
      x ∈ planeToTriangle ⁻¹' idealTriangle ∧ x ∉ openPlaneTriangle ∧
        par x ∈ (𝓡∂ 2).boundary S := fun {x} hx =>
    ⟨hx.1, hx.notMem, (hc.mem_boundary_iff _).2 (by rw [hc.pl_par x hx.1]; exact hx.notMem)⟩
  have hfam := hc.bandClass_eq_of_family (X := (𝓡∂ 2).boundary S)
    (G := fun u p => bezierArc (A u) M (B u) p.1) (Z := fun _ p => -3 * p.1 + 1 * p.2)
    (A := A) (B := B)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => bezierArc (A q.1) M (B q.1) q.2.1) := by
        simp only [bezierArc, hA_def, hB_def]
        fun_prop
      exact this.contDiffOn)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => -3 * q.2.1 + 1 * q.2.2) := by fun_prop
      exact this.contDiffOn)
    (fun u hu => (isArc_bezierArc (hA u hu) (hB u hu) hM (hAB u hu)).isPlanarBand_vertical
      (-3) one_pos)
    (fun u hu => hmem (hA u hu)) (fun u hu => hmem (hB u hu))
    (fun u hu _ s hs s' hs' => by
      change -3 * (0 : ℝ) + 1 * s ≠ -3 * 1 + 1 * s'
      intro e
      linarith [hs.1, hs'.2])
    ε₁ ε₂
  have hA0 : A 0 = P := by simp [hA_def]
  have hA1 : A 1 = P' := by simp [hA_def]
  have hB0 : B 0 = Q := by simp [hB_def]
  have hB1 : B 1 = Q' := by simp [hB_def]
  simp only [hA0, hA1, hB0, hB1] at hfam
  rw [e₁, e₂] at hfam
  exact Option.some.inj hfam

end Skein
