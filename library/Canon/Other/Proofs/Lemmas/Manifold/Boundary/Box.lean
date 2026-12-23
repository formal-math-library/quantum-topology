import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Precedes
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.Separation.Hausdorff

/-!
# Boxes at boundary points of a marked surface

A box at a point of the boundary is a neighbourhood with coordinates in the closed half plane that
make positive frames positive, in which the point is the origin and whose image contains the
half of the closed square of half side two. Finitely many boundary points have disjoint boxes.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- In every chart a point lies on the boundary exactly if its first coordinate vanishes. -/
lemma extChartAt_zero_iff {p y : S.carrier} (hy : y ∈ (extChartAt (𝓡∂ 2) p).source) :
    extChartAt (𝓡∂ 2) p y 0 = 0 ↔ y ∈ S.boundary := by
  refine ⟨fun h => ?_, extChartAt_boundary_zero hy⟩
  by_contra hb
  have hi : (𝓡∂ 2).IsInteriorPoint y :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).2 hb
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
    (by simpa using hy)] at hi
  have h' := interior_mono (t := range (𝓡∂ 2)) (by
    rw [OpenPartialHomeomorph.extend_target]; exact inter_subset_right) hi
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
  exact absurd h (ne_of_gt h')

/-- A box at the point `p` of the boundary: coordinates on a neighbourhood, with values in the
closed half plane and `p` at the origin, in which positive frames are those of positive
determinant and whose image contains the closed square of half side two, as far as it lies in
the half plane. -/
structure BoundaryBox (S : MarkedSurface) (p : S.carrier) where
  /-- The coordinates. -/
  coord : S.carrier → EuclideanSpace ℝ (Fin 2)
  /-- The point with given coordinates. -/
  point : EuclideanSpace ℝ (Fin 2) → S.carrier
  /-- The neighbourhood. -/
  nbhd : Set S.carrier
  isOpen_nbhd : IsOpen nbhd
  mem_nbhd : p ∈ nbhd
  coord_self : coord p = 0
  contMDiffOn_coord : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ coord nbhd
  coord_nonneg : ∀ x ∈ nbhd, 0 ≤ coord x 0
  coord_zero_iff : ∀ x ∈ nbhd, coord x 0 = 0 ↔ x ∈ S.boundary
  mem_image : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → (∀ i, |v i| ≤ 2) → v ∈ coord '' nbhd
  point_coord : ∀ x ∈ nbhd, point (coord x) = x
  contMDiffOn_point : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ point (coord '' nbhd)
  isPositiveFrame_iff : ∀ x ∈ nbhd, ∀ v w : EuclideanSpace ℝ (Fin 2),
    IsPositiveFrame x v w ↔ 0 < differential (𝓡∂ 2) (𝓡 2) coord x v 0 *
      differential (𝓡∂ 2) (𝓡 2) coord x w 1 -
      differential (𝓡∂ 2) (𝓡 2) coord x w 0 * differential (𝓡∂ 2) (𝓡 2) coord x v 1
  differential_edge : ∀ x ∈ nbhd, x ∈ S.boundary →
    differential (𝓡∂ 2) (𝓡 2) coord x (EuclideanSpace.single 1 1) 0 = 0

/-- The change of chart at a point of the boundary keeps vectors along the boundary along it. -/
lemma tangentCoordChange_edge {p x : S.carrier}
    (hx : x ∈ (extChartAt (𝓡∂ 2) p).source) (hb : x ∈ S.boundary) :
    tangentCoordChange (𝓡∂ 2) x p x (EuclideanSpace.single 1 1) 0 = 0 := by
  set z := extChartAt (𝓡∂ 2) x x with hz
  have hz0 : z 0 = 0 := extChartAt_boundary_zero (mem_extChartAt_source x) hb
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => z + s • EuclideanSpace.single (1 : Fin 2) 1
  have hℓ0 : ℓ 0 = z := by simp [ℓ]
  have hℓr : ∀ s, ℓ s ∈ range (𝓡∂ 2) := fun s => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [ℓ, hz0]
  have hℓc : Tendsto ℓ (𝓝 0) (𝓝[range (𝓡∂ 2)] z) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_const.add (continuous_id.smul
      continuous_const)).tendsto' 0 z (by simp [z]), .of_forall hℓr⟩
  set q : ℝ → S.carrier := fun s => (extChartAt (𝓡∂ 2) x).symm (ℓ s)
  have htgt : ∀ᶠ s in 𝓝 (0 : ℝ), ℓ s ∈ (extChartAt (𝓡∂ 2) x).target :=
    hℓc.eventually (extChartAt_target_mem_nhdsWithin x)
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ (extChartAt (𝓡∂ 2) p).source := by
    have hq : Tendsto q (𝓝 0) (𝓝 x) := by
      have h := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) x).tendsto).comp
        (hℓc.mono_right nhdsWithin_le_nhds)
      rwa [extChartAt_to_inv] at h
    exact hq.eventually ((isOpen_extChartAt_source p).mem_nhds hx)
  have hzero : ∀ᶠ s in 𝓝 (0 : ℝ), extChartAt (𝓡∂ 2) p (q s) 0 = 0 := by
    filter_upwards [htgt, hsrc] with s hs hs'
    refine extChartAt_boundary_zero hs' ((extChartAt_zero_iff
      ((extChartAt (𝓡∂ 2) x).map_target hs)).1 ?_)
    rw [(extChartAt (𝓡∂ 2) x).right_inv hs]
    simp [ℓ, hz0]
  have hd : HasDerivAt (fun s => extChartAt (𝓡∂ 2) p (q s))
      (tangentCoordChange (𝓡∂ 2) x p x (EuclideanSpace.single 1 1)) 0 :=
    hasDerivWithinAt_univ.1 ((hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ 2)
      ⟨mem_extChartAt_source x, hx⟩).comp_hasDerivWithinAt_of_eq (0 : ℝ) (f := ℓ)
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z).hasDerivWithinAt
      (fun s _ => hℓr s) hℓ0.symm |>.congr_deriv (by simp))
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd
  exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)

/-- Every point of the boundary has a box inside any given neighbourhood. -/
theorem exists_boundaryBox {p : S.carrier} (hp : p ∈ S.boundary) {U : Set S.carrier}
    (hU : IsOpen U) (hpU : p ∈ U) : ∃ B : BoundaryBox S p, B.nbhd ⊆ U := by
  obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff p
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 ((S.orientation.eventually_preserves p).and
    (((isOpen_extChartAt_source (I := 𝓡∂ 2) p).inter hU).eventually_mem
      ⟨mem_extChartAt_source p, hpU⟩))
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set c := φ p with hc
  have hc0 : c 0 = 0 := extChartAt_boundary_zero (mem_extChartAt_source p) hp
  have hVs : V ⊆ φ.source := fun y hy => (hV y hy).2.1
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, Metric.ball c δ ∩ range (𝓡∂ 2) ⊆ φ '' V := by
    refine Metric.mem_nhdsWithin_iff.1 ?_
    rw [← map_extChartAt_nhds]
    exact image_mem_map (hVo.mem_nhds hpV)
  obtain ⟨a, ha, haδ⟩ : ∃ a : ℝ, 0 < a ∧ a * δ = 4 := ⟨4 / δ, by positivity, by field_simp⟩
  set b : ℝ := a * (k / |k|)
  have hb : b ≠ 0 := mul_ne_zero ha.ne' (div_ne_zero hk (abs_ne_zero.2 hk))
  have hbabs : |b| = a := by
    rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hk), mul_one, abs_of_pos ha]
  have hkb : 0 < k * b := by
    rw [show k * b = a * (k * k) / |k| by simp only [b]; ring]
    exact div_pos (mul_pos ha (mul_self_pos.2 hk)) (abs_pos.2 hk)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
      (b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)
  have hL : ∀ z, L z 0 = a * z 0 ∧ L z 1 = b * z 1 := fun z => by simp [L]
  let crd : S.carrier → EuclideanSpace ℝ (Fin 2) := fun x => L (φ x - c)
  let back : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    c + !₂[v 0 / a, v 1 / b]
  have hback : ∀ z, back (L (z - c)) = z := fun z => by
    ext i
    fin_cases i <;> (simp [back, (hL _).1, (hL _).2]; field_simp; ring)
  have hdiff : ∀ x ∈ V, differential (𝓡∂ 2) (𝓡 2) crd x =
      L.comp (tangentCoordChange (𝓡∂ 2) x p x) := by
    intro x hx
    have hs : x ∈ (chartAt (EuclideanHalfSpace 2) p).source := by simpa [φ] using hVs hx
    have h1 := hasMFDerivAt_extChartAt (I := 𝓡∂ 2) hs
    rw [mfderiv_chartAt_eq_tangentCoordChange hs] at h1
    have h2 := ((L.hasFDerivAt (x := φ x - c)).comp (φ x)
      ((hasFDerivAt_id (φ x)).sub_const c)).hasMFDerivAt
    rw [ContinuousLinearMap.comp_id] at h2
    exact (h2.comp x h1).mfderiv
  refine ⟨⟨crd, fun v => φ.symm (back v), V, hVo, hpV, by simp [crd, c], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, fun y hy => (hV y hy).2.2⟩
  · have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => L (z - c) :=
      L.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (x := p)).mono fun y hy => by simpa [φ] using hVs hy)
  · intro x hx
    have : φ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (φ.map_source (hVs hx))
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    have hx0 : 0 ≤ φ x 0 := this
    simp only [crd, (hL _).1, PiLp.sub_apply, hc0, sub_zero]
    positivity
  · intro x hx
    simp only [crd, (hL _).1, PiLp.sub_apply, hc0, sub_zero, mul_eq_zero, ha.ne', false_or]
    exact extChartAt_zero_iff (hVs hx)
  · intro v hv0 hv
    obtain ⟨x, hx, hxv⟩ : back v ∈ φ '' V := by
      refine hball ⟨?_, ?_⟩
      · have hn : ∀ s : ℝ, |s| ≤ 2 → ∀ d : ℝ, |d| = a → (s / d) ^ 2 ≤ (δ / 2) ^ 2 := by
          intro s hs d hd
          refine sq_le_sq.2 ?_
          rw [abs_div, hd, abs_of_pos (half_pos hδ), div_le_iff₀ ha]
          linarith [mul_comm a δ]
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
          Real.sqrt_lt' hδ]
        simp only [back, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
        have h0 := hn (v 0) (hv 0) a (abs_of_pos ha)
        have h1 := hn (v 1) (hv 1) b hbabs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [mul_pos hδ hδ]
      · rw [range_modelWithCornersEuclideanHalfSpace]
        show 0 ≤ back v 0
        simp only [back, PiLp.add_apply, hc0, zero_add, Matrix.cons_val_zero]
        exact div_nonneg hv0 ha.le
    refine ⟨x, hx, ?_⟩
    ext i
    fin_cases i <;> simp [crd, hxv, back, (hL _).1, (hL _).2, ha.ne', hb, mul_div_cancel₀]
  · intro x hx
    show φ.symm (back (L (φ x - c))) = x
    rw [hback, φ.left_inv (hVs hx)]
  · have h : ContDiff ℝ ∞ back := contDiff_const.add (contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact (contDiff_piLp_apply 2).div_const a
      · exact (contDiff_piLp_apply 2).div_const b)
    refine (contMDiffOn_extChartAt_symm p).comp h.contMDiff.contMDiffOn ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, show back (crd x) = φ x from hback _]
    exact φ.map_source (hVs hx)
  · intro x hx v w
    obtain ⟨h, hiff⟩ := (hV x hx).1
    set T := tangentCoordChange (𝓡∂ 2) x p x
    have e : frameMap T.toLinearMap h (fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)) =
        fun i => ![T v, T w] (Fin.cast finrank_euclideanSpace_fin i) := by
      funext i
      show T (![v, w] (Fin.cast finrank_euclideanSpace_fin i)) = ![T v, T w] _
      generalize Fin.cast finrank_euclideanSpace_fin i = j
      fin_cases j <;> rfl
    have hi := hiff fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)
    rw [e] at hi
    rw [show IsPositiveFrame x v w ↔ IsPositiveFrame p (T v) (T w) from hi, hkf, hdiff x hx]
    simp only [ContinuousLinearMap.comp_apply, (hL _).1, (hL _).2]
    rw [show a * T v 0 * (b * T w 1) - a * T w 0 * (b * T v 1) =
      a * b * (T v 0 * T w 1 - T w 0 * T v 1) by ring]
    have hk2 : k * b * (a * b * (T v 0 * T w 1 - T w 0 * T v 1)) =
        b * b * a * (k * (T v 0 * T w 1 - T w 0 * T v 1)) := by ring
    constructor <;> intro h'
    · exact pos_of_mul_pos_right (hk2 ▸ mul_pos (mul_pos (mul_self_pos.2 hb) ha) h') hkb.le
    · exact pos_of_mul_pos_right (hk2 ▸ mul_pos hkb h')
        (mul_pos (mul_self_pos.2 hb) ha).le
  · intro x hx hxb
    rw [hdiff x hx, ContinuousLinearMap.comp_apply, (hL _).1,
      tangentCoordChange_edge (hVs hx) hxb, mul_zero]

/-- Points of the boundary in a finite set have disjoint boxes, each holding only its own point of
the set. -/
theorem exists_boundaryBoxes {P : Finset S.carrier} (hP : (P : Set S.carrier) ⊆ S.boundary) :
    ∃ B : ∀ p : P, BoundaryBox S p, (Pairwise fun p q => Disjoint (B p).nbhd (B q).nbhd) ∧
      ∀ p : P, ∀ q ∈ P, q ∈ (B p).nbhd → q = p := by
  obtain ⟨U, hU, hd⟩ := P.finite_toSet.t2_separation
  choose B hB using fun p : P => exists_boundaryBox (hP p.2) (hU p.1).2 (hU p.1).1
  have hdisj : Pairwise fun p q => Disjoint (B p).nbhd (B q).nbhd := fun p q hne =>
    (hd p.2 q.2 fun e => hne (Subtype.ext e)).mono (hB p) (hB q)
  refine ⟨B, hdisj, fun p q hq hqp => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hdisj (i := ⟨q, hq⟩) (j := p) fun e => hne (congrArg Subtype.val e))
    (B ⟨q, hq⟩).mem_nbhd hqp

namespace BoundaryBox

variable {p : S.carrier} (B : BoundaryBox S p)

lemma point_mem {v : EuclideanSpace ℝ (Fin 2)} (h : v ∈ B.coord '' B.nbhd) :
    B.point v ∈ B.nbhd ∧ B.coord (B.point v) = v := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨(B.point_coord x hx).symm ▸ hx, by rw [B.point_coord x hx]⟩

/-- At the boundary the coordinates keep transversality. -/
lemma differential_zero_iff {x : S.carrier} (hx : x ∈ B.nbhd) (hb : x ∈ S.boundary)
    (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡∂ 2) (𝓡 2) B.coord x v 0 = 0 ↔ v 0 = 0 := by
  set D := differential (𝓡∂ 2) (𝓡 2) B.coord x
  have e : D v 0 = v 0 * D (EuclideanSpace.single 0 1) 0 := by
    conv_lhs => rw [show v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]
    simp [D, B.differential_edge x hx hb]
  rw [e, mul_eq_zero]
  refine ⟨fun h => h.resolve_right fun h0 => ?_, .inl⟩
  obtain ⟨k, hk, hkf⟩ := exists_isPositiveFrame_iff x
  have h1 := (hkf (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)).symm.trans
    (B.isPositiveFrame_iff x hx _ _)
  have h2 := (hkf (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)).symm.trans
    (B.isPositiveFrame_iff x hx _ _)
  simp [D] at h0
  simp [B.differential_edge x hx hb, h0] at h1 h2
  rcases hk.lt_or_gt with hn | hpos <;> linarith

end BoundaryBox

end Canon.MarkedSurface
