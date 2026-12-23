/-
Riemann surfaces with intervals in the boundary as surfaces with open ends.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered.DBrane
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.InteriorCover
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.FreeSurface
import Canon.Lemmas.TopManifold.Basic
import Canon.Models.StatementNotions.OpenModuli.SlitPlane

/-!
# Surfaces with intervals in the boundary

An open boundary is in the literature an interval in the boundary of a compact Riemann surface.
Without the intervals the surface has an open end at each of them, and holomorphic coordinates
about the interval give a collar of the end.

## Main definitions

* `StatementNotions.OpenModuli.ArcCoordinates`: holomorphic coordinates about the intervals.
* `StatementNotions.OpenModuli.ArcCoordinates.family`: the surface with open ends.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A connected open part of a surface stays connected when boundary points are left out. -/
theorem isPreconnected_inter_of_interior {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [T2Space M] [SecondCountableTopology M] {C U : Set M}
    (hC : IsPreconnected C) (hCo : IsOpen C) (hU : ∀ x, x ∉ (𝓡∂ 2).boundary M → x ∈ U) :
    IsPreconnected (C ∩ U) := by
  have hM : TopManifold.IsTopologicalManifold 2 M :=
    TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2
      ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  let p : C → ↥(((∅ : Finset M) : Set M)ᶜ) := fun x => ⟨x.1, by simp⟩
  have hp : IsLocalHomeomorph p :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) hCo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (IsOpen.isOpenEmbedding_subtypeVal (by simp)).isLocalHomeomorph
      (continuous_subtype_val.subtype_mk _)
  have hI : ∀ x : M, x ∈ TopManifold.manifoldInterior 2 M ↔ x ∉ (𝓡∂ 2).boundary M := fun x => by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact ⟨fun h => h, fun h _ => h⟩
  have h := (GarsideBaxter.DonaldsonThomas.isPreconnected_over_interior hM hp).image _
    continuous_subtype_val.continuousOn
  refine h.subset_closure ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hU _ ((hI _).1 hx)⟩
  · by_cases hb : x ∈ (𝓡∂ 2).boundary M
    · rw [← TopManifold.boundary_eq_modelBoundary] at hb
      obtain ⟨-, -, -, hc⟩ := GarsideBaxter.DonaldsonThomas.exists_nhds_isPreconnected_over_interior
        hp (e := ⟨x, hx.1⟩) hb
      exact image_closure_subset_closure_image continuous_subtype_val ⟨_, hc, rfl⟩
    · exact subset_closure ⟨⟨x, hx.1⟩, (hI x).2 hb, rfl⟩

/-- The inclusion of an open part of a Riemann surface is holomorphic. -/
theorem mfderiv_val_timesI {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [BorderedRiemannSurface M] (U : Opens M) (x : U) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → M) x (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → M) x v) := by
  have hU : Nonempty U := ⟨x⟩
  set f := chartAt (EuclideanHalfSpace 2) x.1
  refine mfderiv_timesI (contMDiff_subtype_val x)
    (s := (chartAt (EuclideanHalfSpace 2) x).target) (chartAt _ x).open_target
    (mem_chart_target _ x) ?_ v
  refine ((BorderedRiemannSurface.isHolomorphicInside f (chart_mem_atlas _ _) f
    (chart_mem_atlas _ _)).mono ?_).congr ?_
  · rintro z ⟨hz, h⟩
    have h := f.subtypeRestr_target_subset hU h
    exact ⟨hz, h, f.map_target h⟩
  · rintro z ⟨-, h⟩
    simp only [Function.comp_apply]
    rw [← f.subtypeRestr_symm_apply hU h]
    rfl

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- No thin components. -/
def noThin (α β : OpenClosedBoundary L) : DBraneSurface.Thin α β where
  annulus _ := none
  annulus_injective := by simp
  disc _ := none
  disc_injective := by simp
  disc_src := by simp
  disc_tgt := by simp

/-- The open boundaries of a surface without thin components. -/
def arcIndex : Fin α.numOpen ⊕ Fin β.numOpen → (noThin α β).OpenIn ⊕ (noThin α β).OpenOut :=
  Sum.map (fun i => ⟨i, rfl⟩) fun j => ⟨j, fun _ h => nomatch h⟩

theorem arcIndex_surjective : Function.Surjective (arcIndex (α := α) (β := β))
  | .inl i => ⟨.inl i.1, rfl⟩
  | .inr j => ⟨.inr j.1, rfl⟩

/-- A point of the real line in the half-disc. -/
def realDisc (t : Ioo (-5 : ℝ) 5) : halfDisc :=
  ⟨⟨!₂[0, t], by simp⟩, by
    show ‖(!₂[0, (t : ℝ)] : Plane)‖ < 5
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using abs_lt.2 t.2⟩

/-- The sign with which the parametrisation of an open boundary runs along the boundary. -/
def arcSign : Fin α.numOpen ⊕ Fin β.numOpen → ℝ := Sum.elim 1 (-1)

/-- Holomorphic coordinates about the open boundaries of a surface, in which these are the interval
`[-1, 1]`, run through from left to right if incoming and from right to left if outgoing, at any
speed. -/
structure ArcCoordinates (S : DBraneSurface.Ordinary (noThin α β)) where
  /-- The inverse coordinates, on a half-disc. -/
  toFun : Fin α.numOpen ⊕ Fin β.numOpen → halfDisc → S.surface.carrier
  isLocalDiffeomorph : ∀ o, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (toFun o)
  isHolomorphic : ∀ o, BorderedRiemannSurface.IsHolomorphic (toFun o)
  injective : Function.Injective fun p : (Fin α.numOpen ⊕ Fin β.numOpen) × halfDisc => toFun p.1 p.2
  range_arcParam : ∀ o, range (S.surface.arcParam (arcIndex o)) =
    (fun s => toFun o (realDisc s)) '' {s | |s.1| ≤ 1}
  arcParam_zero : ∀ (o) (s : Ioo (-5 : ℝ) 5), s.1 = -arcSign o →
    S.surface.arcParam (arcIndex o) 0 = toFun o (realDisc s)
  arcParam_one : ∀ (o) (s : Ioo (-5 : ℝ) 5), s.1 = arcSign o →
    S.surface.arcParam (arcIndex o) 1 = toFun o (realDisc s)

namespace ArcCoordinates

variable {S : DBraneSurface.Ordinary (noThin α β)} (κ : ArcCoordinates S)

theorem arcSign_eq (o : Fin α.numOpen ⊕ Fin β.numOpen) : arcSign o = 1 ∨ arcSign o = -1 :=
  match o with
  | .inl _ => .inl rfl
  | .inr _ => .inr rfl

theorem continuous_realDisc : Continuous realDisc :=
  Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

theorem continuous_toFun (o : Fin α.numOpen ⊕ Fin β.numOpen) : Continuous (κ.toFun o) :=
  (κ.isLocalDiffeomorph o).contMDiff.continuous

include κ in
theorem isClosed_arcs : IsClosed (⋃ o, range (S.surface.arcParam o)) := by
  have : Finite ((noThin α β).OpenIn ⊕ (noThin α β).OpenOut) :=
    Finite.of_surjective _ arcIndex_surjective
  refine isClosed_iUnion_of_finite fun o => ?_
  obtain ⟨o, rfl⟩ := arcIndex_surjective o
  have h : IsCompact {s : Ioo (-5 : ℝ) 5 | |s.1| ≤ 1} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (-1 : ℝ)) (b := 1) using 1
    ext s
    refine ⟨fun ⟨r, hr, h⟩ => h ▸ abs_le.1 hr, fun hs => ⟨⟨s, ?_⟩, abs_le.2 hs, rfl⟩⟩
    constructor <;> linarith [hs.1, hs.2]
  rw [κ.range_arcParam]
  exact (h.image ((κ.continuous_toFun o).comp continuous_realDisc)).isClosed

/-- The surface without the intervals. -/
def body : Opens S.surface.carrier :=
  ⟨(⋃ o, range (S.surface.arcParam o))ᶜ, κ.isClosed_arcs.isOpen_compl⟩

theorem fociSum_realDisc (t : Ioo (-5 : ℝ) 5) : fociSum (realDisc t).1 = |t.1 - 1| + |t.1 + 1| := by
  have h : toComplex (realDisc t).1.1 = ((t : ℝ) : ℂ) := rfl
  rw [fociSum, h, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem eq_realDisc_of_fociSum_le {x : halfDisc} (hx : fociSum x.1 ≤ 2) :
    ∃ s : Ioo (-5 : ℝ) 5, |s.1| ≤ 1 ∧ x = realDisc s := by
  set u := toComplex x.1.1 with hu
  have h1 : ‖(2 : ℂ) + 2 * u.im * Complex.I‖ ≤ 2 := by
    have h2 := norm_add_le (u + 1) (1 - (starRingEnd ℂ) u)
    have h3 : ‖1 - (starRingEnd ℂ) u‖ = ‖u - 1‖ := by
      rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj, norm_sub_rev]
    have h4 : u + 1 + (1 - (starRingEnd ℂ) u) = 2 + 2 * u.im * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    rw [h3, h4] at h2
    exact h2.trans ((add_comm _ _).trans_le hx)
  have h0 : u.im = 0 := by
    have h2 := Complex.sq_norm ((2 : ℂ) + 2 * u.im * Complex.I)
    rw [Complex.normSq_apply] at h2
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.im_ofNat,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im] at h2
    nlinarith [norm_nonneg ((2 : ℂ) + 2 * u.im * Complex.I)]
  have hx0 : x.1.1 = !₂[0, u.re] := by
    ext i
    fin_cases i
    · exact h0
    · rfl
  have hs : u.re ∈ Ioo (-5 : ℝ) 5 := by
    have h := x.2
    change ‖x.1.1‖ < 5 at h
    rw [hx0] at h
    simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_lt] using h
  have hxs : x = realDisc ⟨u.re, hs⟩ := Subtype.ext (Subtype.ext hx0)
  refine ⟨⟨u.re, hs⟩, ?_, hxs⟩
  rw [hxs, fociSum_realDisc] at hx
  have h5 : |u.re - 1| + |u.re + 1| ≤ 2 := hx
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (u.re - 1), le_abs_self (u.re + 1), le_abs_self (u.re - 1),
    neg_abs_le (u.re + 1)]

/-- The points of the half-disc that lie on the interval. -/
theorem mem_arcs_iff (o : Fin α.numOpen ⊕ Fin β.numOpen) (x : halfDisc) :
    κ.toFun o x ∈ (⋃ o, range (S.surface.arcParam o)) ↔ fociSum x.1 ≤ 2 := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨o', t, h⟩
    obtain ⟨o', rfl⟩ := arcIndex_surjective o'
    obtain ⟨s, hs, hst⟩ := (κ.range_arcParam o').subset (mem_range_self t)
    have h' : realDisc s = x :=
      (Prod.ext_iff.1 (κ.injective (a₁ := (o', _)) (a₂ := (o, x)) (hst.trans h))).2
    obtain ⟨h0, h1⟩ := abs_le.1 (show |s.1| ≤ 1 from hs)
    rw [← h', fociSum_realDisc, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · intro h
    obtain ⟨s, hs, rfl⟩ := eq_realDisc_of_fociSum_le h
    exact ⟨arcIndex o, (κ.range_arcParam o).superset ⟨s, hs, rfl⟩⟩

theorem two_lt_fociSum (z : halfAnnulus) : 2 < fociSum (slitDisc z).1 := by
  have h : fociSum (slitDisc z).1 = ‖z.1.1‖ + ‖z.1.1‖⁻¹ := fociSum_slit z.2.1.le
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  rw [h, ← sub_pos, show ‖z.1.1‖ + ‖z.1.1‖⁻¹ - 2 = (‖z.1.1‖ - 1) ^ 2 / ‖z.1.1‖ by
    field_simp
    ring]
  have := sub_pos.2 h1
  positivity

/-- The collar at an interval. -/
def collar (o : Fin α.numOpen ⊕ Fin β.numOpen) (z : halfAnnulus) : κ.body :=
  ⟨κ.toFun o (slitDisc z), fun h => ((κ.mem_arcs_iff o _).1 h).not_gt (two_lt_fociSum z)⟩

theorem isLocalDiffeomorph_collar (o : Fin α.numOpen ⊕ Fin β.numOpen) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (κ.collar o) :=
  isLocalDiffeomorph_codRestrict_opens (f := κ.toFun o ∘ slitDisc)
    (fun z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_slitDisc z)
      (κ.isLocalDiffeomorph o _)) κ.body fun z => (κ.collar o z).2

theorem collar_eq {o o' : Fin α.numOpen ⊕ Fin β.numOpen} {z z' : halfAnnulus}
    (h : κ.collar o z = κ.collar o' z') : o = o' ∧ z = z' := by
  have h' := κ.injective (a₁ := (o, slitDisc z)) (a₂ := (o', slitDisc z')) (congrArg Subtype.val h)
  exact ⟨(Prod.ext_iff.1 h').1, injective_slitDisc (Prod.ext_iff.1 h').2⟩

theorem mfderiv_toFun_timesI (o : Fin α.numOpen ⊕ Fin β.numOpen) (x : halfDisc) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.toFun o) x (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.toFun o) x v) := by
  have hc := κ.continuous_toFun o
  refine mfderiv_timesI (((κ.isLocalDiffeomorph o).contMDiff x).of_le ENat.LEInfty.out)
    (s := (chartAt (EuclideanHalfSpace 2) x).target ∩ (chartAt (EuclideanHalfSpace 2) x).symm ⁻¹'
      (κ.toFun o ⁻¹' (chartAt (EuclideanHalfSpace 2) (κ.toFun o x)).source)) ?_ ?_ ?_ v
  · exact (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage_symm
      ((chartAt (EuclideanHalfSpace 2) (κ.toFun o x)).open_source.preimage hc)
  · refine ⟨mem_chart_target _ x, ?_⟩
    rw [mem_preimage, (chartAt (EuclideanHalfSpace 2) x).left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ _
  · exact (κ.isHolomorphic o).2 _ (chart_mem_atlas _ _) _ (chart_mem_atlas _ _)

theorem mfderiv_collar_timesI (o : Fin α.numOpen ⊕ Fin β.numOpen) (z : halfAnnulus) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.collar o) z (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.collar o) z v) := by
  have h1 := mfderiv_comp z ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := κ.body)
    (n := 1)).mdifferentiable one_ne_zero _)
      ((κ.isLocalDiffeomorph_collar o).mdifferentiable (by simp) z)
  have h2 := mfderiv_comp z ((κ.isLocalDiffeomorph o).mdifferentiable (by simp) (slitDisc z))
    (isLocalDiffeomorph_slitDisc.mdifferentiable (by simp) z)
  rw [mfderiv_opens_subtype_val] at h1
  have h3 : ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.collar o) z v =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.toFun o) (slitDisc z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) slitDisc z v) := fun v =>
    (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
  rw [h3, mfderiv_slitDisc_timesI]
  exact (κ.mfderiv_toFun_timesI o _ _).trans (congrArg timesI (h3 v).symm)

theorem isCompact_halfBall (r : ℝ) : IsCompact {x : EuclideanHalfSpace 2 | ‖x.1‖ ≤ r} := by
  have h : IsClosed {v : Plane | 0 ≤ v 0} := isClosed_le continuous_const (by fun_prop)
  have e : {x : EuclideanHalfSpace 2 | ‖x.1‖ ≤ r} =
      (Subtype.val : EuclideanHalfSpace 2 → Plane) ⁻¹' Metric.closedBall 0 r := by
    ext x
    exact mem_closedBall_zero_iff.symm
  rw [e]
  exact h.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 r)

/-- The collars run out of the surface towards the intervals. -/
theorem tendsto_collar (o : Fin α.numOpen ⊕ Fin β.numOpen) :
    Tendsto (κ.collar o) (comap radius (𝓝[>] 1)) (cocompact κ.body) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  let T : Set halfDisc := {x | ‖x.1.1‖ ≤ 9 / 2} ∩ κ.toFun o ⁻¹' (Subtype.val '' K)
  have hT : IsCompact T := by
    refine IsCompact.inter_right ?_ (hK'.preimage (κ.continuous_toFun o))
    rw [Subtype.isCompact_iff]
    convert isCompact_halfBall (9 / 2) using 1
    ext x
    refine ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, ?_⟩, hx, rfl⟩⟩
    exact lt_of_le_of_lt (show ‖x.1‖ ≤ 9 / 2 from hx) (by norm_num)
  have h2 : ∀ x ∈ T, 2 < fociSum x.1 := fun x hx => by
    obtain ⟨y, -, hy⟩ := hx.2
    exact lt_of_not_ge fun h => y.2 (hy ▸ (κ.mem_arcs_iff o x).2 h)
  obtain ⟨m, hm, hTm⟩ : ∃ m, 2 < m ∧ ∀ x ∈ T, m ≤ fociSum x.1 := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨3, by norm_num, fun x hx => absurd hx (h ▸ notMem_empty x)⟩
    · obtain ⟨x, hx, hmin⟩ := hT.exists_isMinOn h
        (continuous_fociSum.comp continuous_subtype_val).continuousOn
      exact ⟨_, h2 x hx, hmin⟩
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), r + r⁻¹ < m := by
    have hc : ContinuousAt (fun r : ℝ => r + r⁻¹) 1 :=
      continuousAt_id.add (continuousAt_inv₀ one_ne_zero)
    refine nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds ?_))
    norm_num
    exact hm
  filter_upwards [tendsto_comap.eventually hev] with z hz hzK
  refine ((hTm (slitDisc z) ⟨(norm_slit_lt z.2.1.le z.2.2).le, _, hzK, rfl⟩).trans_lt ?_).false
  exact (fociSum_slit z.2.1.le).trans_lt hz

/-- The points of the surface near the intervals lie on the collars. -/
theorem exists_collar_iff (x : κ.body) : (∃ o z, radius z < 2 ∧ κ.collar o z = x) ↔
    x.1 ∈ ⋃ o, κ.toFun o '' {y | fociSum y.1 < 5 / 2} := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨o, z, hz, rfl⟩
    refine ⟨o, slitDisc z, ?_, rfl⟩
    have h : fociSum (slitDisc z).1 = radius z + (radius z)⁻¹ := fociSum_slit z.2.1.le
    have h1 : 1 < radius z := z.2.1
    show fociSum (slitDisc z).1 < 5 / 2
    rw [h, ← sub_pos, show 5 / 2 - (radius z + (radius z)⁻¹) =
      (2 - radius z) * (radius z - 1 / 2) / radius z by
        field_simp
        ring]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · rintro ⟨o, y, hy, hyx⟩
    have h2 : 2 < fociSum y.1 := lt_of_not_ge fun h => x.2 (hyx ▸ (κ.mem_arcs_iff o y).2 h)
    obtain ⟨w, hw, hwy⟩ := exists_slit_eq h2
    have hy' : ‖w.1‖ + ‖w.1‖⁻¹ < 5 / 2 := by
      rw [← fociSum_slit hw.le, hwy]
      exact hy
    have hw2 : ‖w.1‖ < 2 := by
      by_contra h
      rw [← sub_pos, show 5 / 2 - (‖w.1‖ + ‖w.1‖⁻¹) =
        (2 - ‖w.1‖) * (‖w.1‖ - 1 / 2) / ‖w.1‖ by
          field_simp
          ring] at hy'
      refine absurd hy' (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (norm_nonneg _)))
    exact ⟨o, ⟨w, hw, hw2.trans (by norm_num)⟩, hw2, Subtype.ext (.trans (congrArg (κ.toFun o)
      (Subtype.ext hwy)) hyx)⟩

theorem isCompact_core : IsCompact {x : κ.body | ∀ o z, radius z < 2 → κ.collar o z ≠ x} := by
  have := S.compactSpace
  have ho : IsOpen (⋃ o, κ.toFun o '' {y | fociSum y.1 < 5 / 2}) := isOpen_iUnion fun o =>
    (κ.isLocalDiffeomorph o).isLocalHomeomorph.isOpenMap _
      (isOpen_lt (continuous_fociSum.comp continuous_subtype_val) continuous_const)
  rw [Subtype.isCompact_iff]
  convert ho.isClosed_compl.isCompact using 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    obtain ⟨o, z, hz, h⟩ := (κ.exists_collar_iff x).2 h
    exact hx o z hz h
  · intro hx
    have hxb : x ∈ κ.body := fun h => hx ?_
    · exact ⟨⟨x, hxb⟩, fun o z hz h => hx ((κ.exists_collar_iff ⟨x, hxb⟩).1 ⟨o, z, hz, h⟩), rfl⟩
    · obtain ⟨o, t, ht⟩ := mem_iUnion.1 h
      obtain ⟨o, rfl⟩ := arcIndex_surjective o
      obtain ⟨s, -, hs⟩ := (κ.range_arcParam o).subset (mem_range_self t)
      refine mem_iUnion.2 ⟨o, _, ?_, hs.trans ht⟩
      refine lt_of_le_of_lt ((κ.mem_arcs_iff o _).1 ?_) (by norm_num : (2 : ℝ) < 5 / 2)
      rw [show κ.toFun o (realDisc s) = x from hs.trans ht]
      exact h

section Free

variable (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
include hα hβ

theorem isEmpty_closed : IsEmpty ((noThin α β).ClosedIn ⊕ (noThin α β).ClosedOut) :=
  ⟨fun c => c.elim (fun c => (hα ▸ c.1).elim0) fun c => (hβ ▸ c.1).elim0⟩

theorem mem_freeBoundary {x : κ.body} (hx : x ∈ (𝓡∂ 2).boundary κ.body) :
    x.1 ∈ S.surface.freeBoundary := by
  have := isEmpty_closed hα hβ
  refine ⟨?_, fun h => h.elim (fun h => ?_) x.2⟩
  · rwa [ModelWithCorners.boundary_open] at hx
  · obtain ⟨c, -⟩ := mem_iUnion.1 h
    exact isEmptyElim c

/-- Every component of the surface has free boundary. -/
theorem nonempty_free (x : κ.body) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary κ.body).Nonempty := by
  have := S.compactSpace
  have := isEmpty_closed hα hβ
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : Plane // 0 ≤ x 0})
  have : SecondCountableTopology S.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.surface.carrier
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.surface.carrier
  obtain ⟨c, ζ, -⟩ | ⟨y, hy, hyb, -, hya⟩ := S.surface.standing x.1
  · exact isEmptyElim (Sum.inl c : (noThin α β).ClosedIn ⊕ (noThin α β).ClosedOut)
  have hyU : y ∈ κ.body := fun h => by
    obtain ⟨o, ho⟩ := mem_iUnion.1 h
    exact hya o ho
  have hC : IsPreconnected (connectedComponent x.1 ∩ (κ.body : Set S.surface.carrier)) :=
    isPreconnected_inter_of_interior isPreconnected_connectedComponent isOpen_connectedComponent
      fun z hz h => by
        obtain ⟨o, t, rfl⟩ := mem_iUnion.1 h
        exact hz (S.surface.arcParam_mem_boundary o t)
  have hC' : IsPreconnected {z : κ.body | z.1 ∈ connectedComponent x.1} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert hC using 1
    ext z
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨hw, w.2⟩, fun h => ⟨⟨z, h.2⟩, h.1, rfl⟩⟩
  refine ⟨⟨y, hyU⟩, hC'.subset_connectedComponent mem_connectedComponent hy, ?_⟩
  rwa [ModelWithCorners.boundary_open]

/-- The brane on either side of an interval. -/
theorem label_realDisc (o : Fin α.numOpen ⊕ Fin β.numOpen) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (s : Ioo (-5 : ℝ) 5) (hs : 1 < ε * s) (h : κ.toFun o (realDisc s) ∈ S.surface.freeBoundary) :
    S.label ⟨_, h⟩ = if ε = arcSign o then Sum.elim α.tgt β.tgt o else Sum.elim α.src β.src o := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let q : Ioo (1 : ℝ) 5 → Ioo (-5 : ℝ) 5 := fun r => ⟨ε * r, by
    have := r.2
    rcases hε with rfl | rfl <;> constructor <;> linarith [this.1, this.2]⟩
  have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
  have hκ := IsEmbeddingFamily.const 0 (κ.isLocalDiffeomorph o) fun x y h =>
    (Prod.ext_iff.1 (κ.injective (a₁ := (o, x)) (a₂ := (o, y)) h)).2
  have hfree : ∀ r, κ.toFun o (realDisc (q r)) ∈ S.surface.freeBoundary := fun r => by
    have h1 : 2 < fociSum (realDisc (q r)).1 := by
      rw [fociSum_realDisc]
      have h1 := r.2.1
      show 2 < |ε * r - 1| + |ε * r + 1|
      rcases hε with rfl | rfl
      · linarith [le_abs_self (1 * (r : ℝ) - 1), le_abs_self (1 * (r : ℝ) + 1)]
      · linarith [neg_abs_le (-1 * (r : ℝ) - 1), neg_abs_le (-1 * (r : ℝ) + 1)]
    refine κ.mem_freeBoundary hα hβ (x := ⟨_, fun h => ((κ.mem_arcs_iff o _).1 h).not_gt h1⟩) ?_
    rw [ModelWithCorners.boundary_open]
    refine (hκ.mem_boundary_iff ((ExtendedSimplex.chart 0).symm 0)).2 ?_
    rw [ModelWithCorners.boundary_open, mem_preimage, HalfSpace.mem_boundary_iff]
    rfl
  let γ : Ioo (1 : ℝ) 5 → S.surface.freeBoundary := fun r => ⟨_, hfree r⟩
  have hγ : Continuous γ :=
    Continuous.subtype_mk ((κ.continuous_toFun o).comp (continuous_realDisc.comp hq)) _
  have : PreconnectedSpace (Ioo (1 : ℝ) 5) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hconst := (S.isLocallyConstant_label.comp_continuous hγ).apply_eq_of_preconnectedSpace
  -- the label next to the interval
  have hne : NeBot (comap ((↑) : Ioo (1 : ℝ) 5 → ℝ) (𝓝 1)) :=
    mem_closure_iff_comap_neBot.1 (by rw [closure_Ioo (by norm_num)]; simp)
  have hε' : ε ∈ Ioo (-5 : ℝ) 5 := by rcases hε with rfl | rfl <;> norm_num
  have hlim : Tendsto (fun r => (γ r).1) (comap (↑) (𝓝 (1 : ℝ)))
      (𝓝 (κ.toFun o (realDisc ⟨ε, hε'⟩))) := by
    refine (((κ.continuous_toFun o).comp continuous_realDisc).tendsto ⟨ε, hε'⟩).comp
      (tendsto_subtype_rng.2 ?_)
    have h1 : Tendsto (fun r : ℝ => ε * r) (𝓝 1) (𝓝 ε) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_one ε)
    exact h1.comp tendsto_comap
  have key : ∃ r, S.label (γ r) =
      if ε = arcSign o then Sum.elim α.tgt β.tgt o else Sum.elim α.src β.src o := by
    split_ifs with he
    · have h1 := S.label_end (arcIndex o)
      rw [κ.arcParam_one o ⟨ε, hε'⟩ he] at h1
      obtain ⟨r, hr⟩ := ((tendsto_comap_iff.2 hlim).eventually h1).exists
      exact ⟨r, hr.trans (by rcases o with i | j <;> rfl)⟩
    · have h1 := S.label_start (arcIndex o)
      have he' : ε = -arcSign o := by
        rcases hε with h1 | h1 <;> rcases arcSign_eq o with h2 | h2
        · exact absurd (h1.trans h2.symm) he
        · rw [h1, h2, neg_neg]
        · rw [h1, h2]
        · exact absurd (h1.trans h2.symm) he
      rw [κ.arcParam_zero o ⟨ε, hε'⟩ he'] at h1
      obtain ⟨r, hr⟩ := ((tendsto_comap_iff.2 hlim).eventually h1).exists
      exact ⟨r, hr.trans (by rcases o with i | j <;> rfl)⟩
  obtain ⟨r, hr⟩ := key
  have hs' : ε * s ∈ Ioo (1 : ℝ) 5 := ⟨hs, by
    have := s.2
    rcases hε with rfl | rfl <;> linarith [this.1, this.2]⟩
  have hqs : q ⟨ε * s, hs'⟩ = s := Subtype.ext (by
    show ε * (ε * s) = s
    rw [← mul_assoc, hε2, one_mul])
  refine Eq.trans ?_ ((hconst ⟨ε * s, hs'⟩ r).trans hr)
  exact congrArg S.label (Subtype.ext (congrArg (fun s => κ.toFun o (realDisc s)) hqs.symm))

/-- The brane on either side of an interval, in the coordinate of the collar. -/
theorem label_collar (o : Fin α.numOpen ⊕ Fin β.numOpen) (z : halfAnnulus)
    (x : (𝓡∂ 2).boundary κ.body) (h : x.1 = κ.collar o z) :
    S.label ⟨x.1.1, κ.mem_freeBoundary hα hβ x.2⟩ =
      if z.1.1 1 * arcSign o < 0 then Sum.elim α.src β.src o else Sum.elim α.tgt β.tgt o := by
  have hc := IsEmbeddingFamily.const 0 (κ.isLocalDiffeomorph_collar o) fun z w h =>
    (κ.collar_eq h).2
  have hz : z.1.1 0 = 0 := by
    have h1 := (hc.mem_boundary_iff ((ExtendedSimplex.chart 0).symm 0)).1 (h ▸ x.2)
    rwa [ModelWithCorners.boundary_open, mem_preimage, HalfSpace.mem_boundary_iff] at h1
  set t := z.1.1 1 with ht
  have hw : toComplex z.1.1 = (t : ℂ) := Complex.ext rfl hz
  have ht1 : 1 < |t| := by
    have h1 : 1 < ‖z.1.1‖ := z.2.1
    rwa [← norm_toComplex, hw, Complex.norm_real, Real.norm_eq_abs] at h1
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at ht1
    linarith
  have hs : toComplex (slit z.1).1 = (((t + t⁻¹) / 2 : ℝ) : ℂ) := by
    rw [toComplex_slit z.2.1.le, hw]
    push_cast
    rfl
  have hsd := (slitDisc z).2
  change ‖(slit z.1).1‖ < 5 at hsd
  rw [← norm_toComplex, hs, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hsd
  have hreal : slitDisc z = realDisc ⟨(t + t⁻¹) / 2, hsd⟩ := by
    refine Subtype.ext (Subtype.ext (toComplex.injective ?_))
    exact hs
  have hx : x.1.1 = κ.toFun o (realDisc ⟨(t + t⁻¹) / 2, hsd⟩) := by
    rw [h, ← hreal]
    rfl
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 0 < ε * t →
      S.label ⟨x.1.1, κ.mem_freeBoundary hα hβ x.2⟩ =
        if ε = arcSign o then Sum.elim α.tgt β.tgt o else Sum.elim α.src β.src o :=
      fun ε hε hεt => by
    have hεa : ε * t = |t| := by
      rcases hε with rfl | rfl
      · rw [one_mul] at hεt ⊢
        exact (abs_of_pos hεt).symm
      · rw [neg_one_mul] at hεt ⊢
        exact (abs_of_neg (by linarith)).symm
    have h1 : 1 < ε * ((t + t⁻¹) / 2) := by
      have h2 : ε * t⁻¹ = |t|⁻¹ := by
        rcases hε with rfl | rfl
        · rw [← hεa, one_mul, one_mul]
        · rw [← hεa, neg_one_mul, neg_one_mul, inv_neg]
      rw [mul_div_assoc', mul_add, hεa, h2, ← sub_pos,
        show (|t| + |t|⁻¹) / 2 - 1 = (|t| - 1) ^ 2 / (2 * |t|) by
          field_simp
          ring]
      have := sub_pos.2 ht1
      positivity
    refine Eq.trans ?_ (κ.label_realDisc hα hβ o hε ⟨_, hsd⟩ h1
      (hx ▸ κ.mem_freeBoundary hα hβ x.2))
    exact congrArg S.label (Subtype.ext hx)
  rcases lt_or_gt_of_ne ht0 with h0 | h0
  · rw [key (-1) (.inr rfl) (by linarith)]
    rcases arcSign_eq o with h | h <;> rw [h]
    · rw [if_neg (by norm_num), if_pos (by linarith)]
    · rw [if_pos rfl, if_neg (by linarith)]
  · rw [key 1 (.inl rfl) (by linarith)]
    rcases arcSign_eq o with h | h <;> rw [h]
    · rw [if_pos rfl, if_neg (by linarith)]
    · rw [if_neg (by norm_num), if_pos (by linarith)]

omit hα hβ in
theorem mfderiv_outgoing_timesI (o : Fin α.numOpen ⊕ Fin β.numOpen) (z : halfAnnulus) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.collar o ∘ turnAnnulus) z (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) (κ.collar o ∘ turnAnnulus) z v) := by
  have h := mfderiv_comp z ((κ.isLocalDiffeomorph_collar o).mdifferentiable (by simp) _)
    (isLocalDiffeomorph_turnAnnulus.mdifferentiable (by simp) z)
  refine (DFunLike.congr_fun h _).trans
    (Eq.trans ?_ (congrArg timesI (DFunLike.congr_fun h v).symm))
  exact (congrArg _ (mfderiv_turnAnnulus_timesI z v)).trans (κ.mfderiv_collar_timesI o _ _)

/-- The surface without the intervals, with the collars that the coordinates give. -/
def family (n : ℕ) : SurfaceFamily α β n :=
  have := borderedRiemannSurface_opens κ.body
  have hc (o) : IsEmbeddingFamily fun _ : ExtendedSimplex n => κ.collar o :=
    .const n (κ.isLocalDiffeomorph_collar o) fun _ _ h => (κ.collar_eq h).2
  have ht : IsEmbeddingFamily fun _ : ExtendedSimplex n => turnAnnulus :=
    .const n isLocalDiffeomorph_turnAnnulus (Function.LeftInverse.injective turnAnnulus_turnAnnulus)
  { numClosed_in := hα
    numClosed_out := hβ
    carrier := κ.body
    J := fun _ _ => planeI
    isComplexFamily := isComplexFamily_of_borderedRiemannSurface κ.body n
    incoming := fun i _ => κ.collar (.inl i)
    isCollar_incoming := fun i => ⟨hc _, fun _ z v => by
      rw [planeI_eq_timesI]
      exact κ.mfderiv_collar_timesI _ z v, fun _ _ _ _ => rfl⟩
    tendsto_incoming := fun i _ => κ.tendsto_collar _
    incoming_ne := fun i i' h _ z z' e => h (Sum.inl_injective (κ.collar_eq e).1)
    outgoing := fun j _ => κ.collar (.inr j) ∘ turnAnnulus
    isCollar_outgoing := fun j => ⟨(hc _).comp ht, fun _ z v => by
      rw [planeI_eq_timesI]
      exact κ.mfderiv_outgoing_timesI _ z v, fun _ _ _ _ => rfl⟩
    tendsto_outgoing := fun j _ => (κ.tendsto_collar _).comp tendsto_turnAnnulus
    outgoing_ne := fun j j' h _ z z' e => h (Sum.inr_injective (κ.collar_eq e).1)
    radius_le_radius := fun i j _ z w e => nomatch (κ.collar_eq e).1
    isCompact_core := fun b => by
      convert κ.isCompact_core using 1
      ext x
      simp only [compl_union, compl_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_image,
        mem_ofPred_eq, not_exists, not_and, Sum.forall]
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
      · refine fun e => h (turnAnnulus z) ?_ ?_
        · rw [radius_turnAnnulus, lt_div_iff₀ (show 0 < radius z from zero_lt_one.trans z.2.1)]
          linarith
        · show κ.collar _ (turnAnnulus (turnAnnulus z)) = x
          rwa [turnAnnulus_turnAnnulus]
      · refine h (turnAnnulus z) ?_
        rw [radius_turnAnnulus, div_lt_iff₀ (show 0 < radius z from zero_lt_one.trans z.2.1)]
        linarith
    nonempty_freeBoundary := κ.nonempty_free hα hβ
    label := fun x => S.label ⟨x.1.1, κ.mem_freeBoundary hα hβ x.2⟩
    isLocallyConstant_label := S.isLocallyConstant_label.comp_continuous (by fun_prop)
    label_incoming := fun i _ z x h => by
      rw [κ.label_collar hα hβ (.inl i) z x h, show arcSign (.inl i) = 1 from rfl, mul_one]
      rfl
    label_outgoing := fun j _ z x h => by
      rw [κ.label_collar hα hβ (.inr j) (turnAnnulus z) x h, show arcSign (.inr j) = -1 from rfl]
      simp only [turnAnnulus_apply_one]
      rfl }

end Free

end ArcCoordinates

end StatementNotions.OpenModuli

end
