import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BendLeaf
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteArcs
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A route from a bend

A bend under the far end of the arm of a grown leaf gives a route at a leaf model: the inverse of
the bend takes the lines of the route to the bent lines.

## Main definitions

* `Canon.Clasper.LeafModel.leafFrame`: the room for the bend;
* `Canon.Clasper.LeafModel.routeData`: the route.

## Main results

* `Canon.Clasper.LeafModel.nonempty_bend`, `Canon.Clasper.LeafModel.invFun_bend_point`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow)
open RouteData (leafPoint)
open ClaspModel (clamp clamp_props exists_hasDerivAt_clamp)

namespace LeafModel

variable (M : LeafModel)

/-- The squeeze of the width of the box is increasing. -/
theorem strictMono_squeeze : StrictMono (clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun t => by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (b := 2) (B := 2 + M.δ) (by norm_num)
    (by linarith [M.delta_mem.1]) t
  rwa [h.deriv]

/-- The squeeze of the width lands in the enlarged box and fixes the box. -/
theorem squeeze_props (t : ℝ) :
    (|t| ≤ 2 → clamp 2 (2 + M.δ) t = t) ∧ |clamp 2 (2 + M.δ) t| < 2 + M.δ :=
  clamp_props (by norm_num) (by linarith [M.delta_mem.1]) t

/-- Beyond the box the squeeze lies between the box and its enlargement. -/
theorem squeeze_mem {t : ℝ} (ht : 2 < t) : clamp 2 (2 + M.δ) t ∈ Ioo (2 : ℝ) (2 + M.δ) :=
  ⟨by simpa [(M.squeeze_props 2).1] using M.strictMono_squeeze ht,
    (abs_lt.1 (M.squeeze_props t).2).2⟩

/-- A row beyond the tree, towards negative `y`. -/
def farRow : ℝ := min (sInf (Complex.im '' M.C)) 0 - 5

theorem farRow_lt : M.farRow < -4 := by
  unfold farRow
  linarith [min_le_right (sInf (Complex.im '' M.C)) 0]

theorem notMem_C_of_im_le {w : ℂ} (hw : w.im ≤ M.farRow + 4) : w ∉ M.C := fun h => by
  have h' := csInf_le ((M.isCompact_C.image Complex.continuous_im).bddBelow) (mem_image_of_mem _ h)
  unfold farRow at hw
  linarith [min_le_left (sInf (Complex.im '' M.C)) 0]

/-- The room for bending lines on the far row under the end of the arm. -/
def leafFrame : LeafFrame where
  x₅ := -9 / 2
  j₀ := -9 / 2
  j₁ := -33 / 10
  x₄ := -33 / 10
  x₀ := -2
  x₁ := 2
  xR := 29 / 10
  ya' := -4
  ya := -3
  yb := clamp 2 (2 + M.δ) 5
  yb' := clamp 2 (2 + M.δ) 18
  shift := M.farRow
  zc := 2
  zt := M.hi + 2
  top := 2 * M.hi + 31
  high := M.hi + 1
  le_j₀ := le_rfl
  j₀_lt := by norm_num
  j₁_le := le_rfl
  x₄_lt := by norm_num
  x₀_lt := by norm_num
  x₁_lt := by norm_num
  ya'_lt := by norm_num
  ya_le := by linarith [(M.squeeze_mem (show (2 : ℝ) < 5 by norm_num)).1]
  yb_lt := M.strictMono_squeeze (by norm_num)
  zc_lt := by linarith [M.lt_hi, M.delta_mem.1]
  zt_lt := by linarith [M.lt_hi, M.delta_mem.1]
  zc_lt_high := by linarith [M.lt_hi, M.delta_mem.1]
  high_room := by linarith [M.lt_hi, M.delta_mem.1]

/-- A bend for the levels at which lines cross the new leaf and its enlargement. -/
abbrev LeafBendAt : Type := M.leafFrame.Bend (clamp 2 (2 + M.δ) 12) (clamp 2 (2 + M.δ) 26)

/-- Every model has such a bend. -/
theorem nonempty_bend : Nonempty M.LeafBendAt := by
  have h1 := M.squeeze_mem (show (2 : ℝ) < 26 by norm_num)
  have hδ := M.delta_mem
  have hh := M.lt_hi
  refine M.leafFrame.exists_bend (M.squeeze_mem (by norm_num)).1
    (M.strictMono_squeeze (by norm_num)) ?_ ?_ ?_
  · show _ < M.hi + 1
    linarith [h1.2]
  · show _ < M.hi + 2
    linarith [h1.2]
  · rw [show M.leafFrame.width = 9 / 40 by
      simp only [LeafFrame.width, leafFrame]; norm_num [min_def]]
    simp only [leafFrame]
    linarith [h1.2, hδ.2]

variable {M} (b : M.LeafBendAt)

theorem strictMono_leafMap (i : Fin 3) : StrictMono (b.leafMap M.δ i) :=
  strictMono_of_deriv_pos (b.deriv_leafMap_pos M.delta_mem.1 i)

/-- The abscissa of a parameter has the level of the crossing. -/
theorem level_leafMap_zero (t : ℝ) :
    b.low + (b.Xhi - b.leafMap M.δ 0 t) / b.β = clamp 2 (2 + M.δ) (20 - t) := by
  have := b.β_pos
  simp only [LeafFrame.Bend.leafMap, Matrix.cons_val_zero]
  field_simp
  ring

/-- Around the new leaf the abscissae are in the window of the bend. -/
theorem leafMap_zero_mem {t : ℝ} (ht : t ∈ Icc (-6 : ℝ) 8) :
    b.leafMap M.δ 0 t ∈ Icc b.Xlo b.Xhi := by
  have hβ := b.β_pos
  have h1 := M.strictMono_squeeze.monotone (show (12 : ℝ) ≤ 20 - t by linarith [ht.2])
  have h2 := M.strictMono_squeeze.monotone (show 20 - t ≤ (26 : ℝ) by linarith [ht.1])
  have e := level_leafMap_zero b t
  have h3 : 0 ≤ (b.Xhi - b.leafMap M.δ 0 t) / b.β := by linarith [b.low_lt]
  have h4 : (b.Xhi - b.leafMap M.δ 0 t) / b.β ≤ (b.Xhi - b.Xlo) / b.β := by linarith [b.z₁_lt]
  rw [div_le_div_iff_of_pos_right hβ] at h4
  rw [le_div_iff₀ hβ] at h3
  exact ⟨by linarith, by linarith⟩

variable {A B : Set ℝ}

/-- The abscissae of a bundle and of the lines beside it are in the window. -/
private theorem insert_mem (hA' : A ⊆ Ioo (-1 / 2 : ℝ) 4) :
    ∀ X ∈ insert (b.leafMap M.δ 0 0) (b.leafMap M.δ 0 '' A), X ∈ Icc b.Xlo b.Xhi := by
  rintro X (rfl | ⟨a, ha, rfl⟩)
  · exact leafMap_zero_mem b ⟨by norm_num, by norm_num⟩
  · exact leafMap_zero_mem b ⟨by linarith [(hA' ha).1], by linarith [(hA' ha).2]⟩

private theorem window_bounds {X : ℝ} (hX : X ∈ Icc b.Xlo b.Xhi) :
    -9 / 2 < X ∧ X < -33 / 10 :=
  b.Icc_subset hX

private theorem deriv_φ_window {u : ℝ} (hu : u ∈ Icc b.Za b.Zb) : deriv b.φ u = b.β := by
  have h : HasDerivWithinAt b.φ b.β (Icc b.Za b.Zb) u := by
    refine HasDerivWithinAt.congr ?_ (fun w hw => b.φ_window w hw) (b.φ_window u hu)
    simpa using ((((hasDerivAt_id u).sub_const b.Za).const_mul b.β).const_add
      (b.φ b.Za)).hasDerivWithinAt
  exact (uniqueDiffOn_Icc b.Za_lt u hu).eq_deriv _
    ((b.contDiff_φ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt) h

/-- The route of the bend, for the bundle and the lines beside it with the parameters `A` and `B`
at the new leaf. -/
def routeData (hA : A.Finite) (hA' : A ⊆ Ioo (-1 / 2 : ℝ) 4) (hB : B.Finite)
    (hB' : B ⊆ Ioo (-3 : ℝ) (-2)) : RouteData M where
  route :=
    { phi := b.φ
      kappa := b.κ
      psi := b.ψ
      level := fun X => b.low + (b.Xhi - X) / b.β
      L := M.farRow
      I := b.leafMap M.δ 0 '' A
      Za := b.Za
      Zb := b.Zb
      zt := M.leafFrame.zt
      ztop := M.leafFrame.top
      top := M.leafFrame.high
      contDiff_phi := b.contDiff_φ
      contDiff_kappa := b.contDiff_κ
      contDiff_psi := b.contDiff_ψ
      phi_eq_zero := b.φ_eq_zero
      kappa_eq_zero := b.κ_eq_zero
      kappa_mem := b.κ_mem
      kappa_eq_one := b.κ_eq_one
      psi_nonneg := b.ψ_nonneg
      psi_eq_zero := fun X hX =>
        b.ψ_eq_zero X (window_bounds b (insert_mem b hA' X (.inr hX))).2.le
      window_subset := fun u hu => ⟨b.zt_lt_Za.trans_le hu.1,
        hu.2.trans_lt (b.Zb_le.trans_lt (b.Zc_lt.trans b.Zd_lt))⟩
      deriv_phi_pos := fun u hu => by rw [deriv_φ_window b hu]; exact b.β_pos
      covers := fun X hX =>
        ⟨(b.span_covered X (insert_mem b hA' X (.inr hX))).1.trans_lt b.xa_mem.2,
          b.xb_mem.1.trans_le (b.span_covered X (insert_mem b hA' X (.inr hX))).2⟩
      level_eq := fun X hX u hu => b.level_eq X (insert_mem b hA' X (.inr hX)) u hu
      lt_outside := fun X hX u hu hx => ((b.clear_of_span X (insert_mem b hA' X (.inr hX)) u
        ⟨b.xa_mem.2.le.trans hx.1, hx.2.trans b.xb_mem.1.le⟩).resolve_left hu).2 }
  side := b.leafMap M.δ 0 0
  offsets := clamp 2 (2 + M.δ) '' B
  dist := fun X => 20 - invFun (b.leafMap M.δ 0) X
  Lo := M.lo - 2
  Hi := M.leafFrame.top + 1
  Zc := b.Zc
  Zd := b.Zd
  C' := Metric.cthickening 1 M.C ∪ Complex.equivRealProdCLM.symm ''
    (Icc (-6 : ℝ) 8 ×ˢ Icc (M.farRow - 5) 5)
  finite_I := hA.image _
  finite_offsets := hB.image _
  offsets_subset := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨by linarith [(abs_lt.1 (M.squeeze_props c).2).1, M.delta_mem.2], ?_⟩
    have := M.strictMono_squeeze (show c < -2 by linarith [(hB' hc).2])
    rwa [(M.squeeze_props (-2)).1 (by norm_num)] at this
  level_eq := by
    rintro _ ⟨a, -, rfl⟩
    show b.low + (b.Xhi - b.leafMap M.δ 0 a) / b.β = _
    rw [level_leafMap_zero, leftInverse_invFun (strictMono_leafMap b 0).injective]
  dist_mem := by
    rintro _ ⟨a, ha, rfl⟩
    rw [leftInverse_invFun (strictMono_leafMap b 0).injective]
    exact ⟨by linarith [(hA' ha).2], by linarith [(hA' ha).1]⟩
  strictAntiOn_dist := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨a', -, rfl⟩ h
    simp only [leftInverse_invFun (strictMono_leafMap b 0).injective _]
    linarith [(strictMono_leafMap b 0).lt_iff_lt.1 h]
  abscissa_mem := fun X hX =>
    let h := window_bounds b (insert_mem b hA' X hX)
    ⟨h.1.le, h.2.le⟩
  phi_mem := fun X hX u =>
    let h := b.x_mem X (insert_mem b hA' X hX) u
    ⟨h.1.le, h.2.le⟩
  psi_side :=
    b.ψ_eq_zero _ (window_bounds b (leafMap_zero_mem b ⟨by norm_num, by norm_num⟩)).2.le
  descent := fun X hX u hu => by
    by_cases hi : u ∈ Ioo M.leafFrame.zt M.leafFrame.top
    · exact (b.z_mem X (insert_mem b hA' X hX) u hi).1
    · show 2 < u - b.ψ (X + b.φ u)
      rw [b.φ_eq_zero u hi, add_zero,
        b.ψ_eq_zero X (window_bounds b (insert_mem b hA' X hX)).2.le, sub_zero]
      have := hu.1
      simp only [leafFrame] at this
      linarith [M.lt_hi, M.delta_mem.1]
  hi_lt_top := by simp [leafFrame]
  top_lt_zt := by simp [leafFrame]
  Lo_lt := by linarith
  zt_le_ztop := M.leafFrame.zt_lt.le
  Za_le_Zb := b.Za_lt.le
  Zb_le_Zc := b.Zb_le
  Zc_lt_Zd := b.Zc_lt
  phi_flat := b.φ_flat
  monotoneOn_phi := b.monotoneOn_φ
  ztop_lt := by linarith
  L_lt := M.farRow_lt
  notMem_C := fun w hw => M.notMem_C_of_im_le hw
  isClosed_C' := Metric.isClosed_cthickening.union
    ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous).isClosed
  C_subset := (Metric.self_subset_cthickening _).trans subset_union_left
  rect_subset := by
    refine subset_trans ?_ (interior_mono subset_union_right)
    show _ ⊆ interior (Complex.equivRealProdCLM.symm.toHomeomorph '' _)
    rw [← Complex.equivRealProdCLM.symm.toHomeomorph.image_interior, interior_prod_eq,
      interior_Icc, interior_Icc]
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(w.re, w.im), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      Complex.equivRealProdCLM.symm_apply_apply w⟩

variable (hA : A.Finite) (hA' : A ⊆ Ioo (-1 / 2 : ℝ) 4) (hB : B.Finite)
  (hB' : B ⊆ Ioo (-3 : ℝ) (-2))

/-- The plan of the route is compact. -/
theorem isCompact_plan : IsCompact (routeData b hA hA' hB hB').C' :=
  M.isCompact_C.cthickening.union
    ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous)

/-- The plan of the tree is inside that of the route. -/
theorem C_subset_interior_plan : M.C ⊆ interior (routeData b hA hA' hB hB').C' :=
  ((Metric.self_subset_thickening one_pos M.C).trans
    (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)).trans
      (interior_mono subset_union_left)

/-- The box of the bend is in the slab of the route. -/
theorem bendBox_subset : M.leafFrame.box ⊆
    {p | shadow p ∈ interior (routeData b hA hA' hB hB').C' ∧
      p 2 ∈ Ioo (routeData b hA hA' hB hB').Lo (routeData b hA hA' hB hB').Hi} := by
  rintro p ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩
  simp only [leafFrame] at h0 h0' h1 h1' h2 h2'
  rw [min_eq_left (by linarith [M.farRow_lt])] at h1
  rw [max_eq_right (by linarith [M.farRow_lt])] at h1'
  have h5 := M.squeeze_mem (show (2 : ℝ) < 18 by norm_num)
  refine ⟨(routeData b hA hA' hB hB').rect_subset ?_, ?_, ?_⟩
  · exact ⟨⟨by simp [shadow]; linarith, by simp [shadow]; linarith⟩,
      by simp [routeData, shadow]; linarith, by simp [shadow]; linarith [h5.2, M.delta_mem.2]⟩
  · show M.lo - 2 < p 2
    linarith [M.lo_lt, M.delta_mem.1]
  · show p 2 < 2 * M.hi + 31 + 1
    linarith

/-- The bundle has the parameters `A` on the axis of the new leaf. -/
theorem bundle_eq : (routeData b hA hA' hB hB').bundle =
    (fun a => (⟨b.leafMap M.δ 0 a, b.leafMap M.δ 1 0⟩ : ℂ)) '' A := by
  rw [RouteData.bundle, show (routeData b hA hA' hB hB').route.I = b.leafMap M.δ 0 '' A from rfl,
    image_image]
  refine image_congr fun a _ => Complex.ext rfl ?_
  show M.farRow = M.farRow + clamp 2 (2 + M.δ) 0
  rw [(M.squeeze_props 0).1 (by norm_num), add_zero]

/-- The lines beside the bundle have the parameters `B` beside the disc of the new leaf. -/
theorem sidePoints_eq :
    (fun c => (⟨(routeData b hA hA' hB hB').side, M.farRow + c⟩ : ℂ)) ''
      (routeData b hA hA' hB hB').offsets =
    (fun c => (⟨b.leafMap M.δ 0 0, b.leafMap M.δ 1 c⟩ : ℂ)) '' B := by
  rw [show (routeData b hA hA' hB hB').offsets = clamp 2 (2 + M.δ) '' B from rfl, image_image]
  rfl

/-- The inverse of the bend takes the lines of the route to the bent lines. -/
theorem invFun_bend_point {q : ℂ} (hq : q ∈ (routeData b hA hA' hB hB').points) (u : ℝ) :
    b.isotopy.invFun 1 (point q u) = (routeData b hA hA' hB hB').bentArcs q u := by
  classical
  set D := routeData b hA hA' hB hB'
  have h5 := M.squeeze_mem (show (2 : ℝ) < 5 by norm_num)
  have hline : ∀ X ∈ insert D.side D.route.I, ∀ c ∈ Icc (-3 : ℝ) 0,
      b.isotopy.invFun 1 (point ⟨X, M.farRow + c⟩ u) = D.bentArcs ⟨X, M.farRow + c⟩ u := by
    intro X hX c hc
    have hif : (⟨X, M.farRow + c⟩ : ℂ).re ∈ insert D.side D.route.I ∧
        (⟨X, M.farRow + c⟩ : ℂ).im ≤ D.route.L :=
      ⟨hX, by show M.farRow + c ≤ M.farRow; linarith [hc.2]⟩
    rw [RouteData.bentArcs, if_pos hif,
      show point ⟨X, M.farRow + c⟩ u = !₂[X, c + M.farRow, u] by simp [point, add_comm]]
    refine (b.invFun_line X (insert_mem b hA' X hX) c
      ⟨hc.1, hc.2.trans (show (0 : ℝ) ≤ clamp 2 (2 + M.δ) 5 by linarith [h5.1])⟩ u).trans ?_
    ext i
    fin_cases i <;> simp [RouteData.bend, D, routeData, leafFrame]
    ring
  have hfix : (q.im = (leafPoint (M := M)).im ∨ q ∈ M.S) →
      b.isotopy.invFun 1 (point q u) = point q u := by
    intro h
    obtain ⟨K, -, hK, hfix⟩ := b.exists_support
    refine (hfix _ (fun hm => ?_) 1).2
    obtain ⟨⟨h0, h0'⟩, ⟨-, h1⟩, -⟩ := hK hm
    simp only [leafFrame] at h0 h0' h1
    rw [max_eq_right (by linarith [M.farRow_lt])] at h1
    simp [point] at h0 h0' h1
    rcases h with h | h
    · rw [h] at h1
      simp [leafPoint] at h1
    · exact disjoint_left.1 M.others_outside h (.inr ⟨⟨by linarith, by linarith⟩,
        by linarith [(M.squeeze_mem (show (2 : ℝ) < 18 by norm_num)).2, M.delta_mem.2]⟩)
  rcases hq with ((hS | hp) | ⟨X, hX, rfl⟩) | ⟨c, hc, rfl⟩
  · rw [hfix (.inr hS), RouteData.bentArcs, if_neg]
    rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := D.abscissa_mem _ h1
    exact disjoint_left.1 M.others_outside hS (.inr ⟨⟨by linarith, by linarith⟩,
      by linarith [D.L_lt]⟩)
  · rw [mem_singleton_iff] at hp
    rw [hp] at hfix ⊢
    rw [hfix (.inl rfl), RouteData.bentArcs, if_neg]
    rintro ⟨-, h2⟩
    linarith [D.L_lt, RouteData.leafPoint_im_mem (M := M)|>.1]
  · have := hline X (.inr hX) 0 ⟨by norm_num, le_rfl⟩
    simpa [D, routeData] using this
  · exact hline D.side (mem_insert _ _) c
      ⟨(D.offsets_subset hc).1.le, by linarith [(D.offsets_subset hc).2]⟩

end LeafModel

end Canon.Clasper

end
