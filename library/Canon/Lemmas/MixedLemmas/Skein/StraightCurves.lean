/-
A system of curves of a surface with boundary, straight at its ends, is a union of loops and arcs.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Curves
import Canon.Lemmas.Skein.RelFibred.CentreLine
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.MixedLemmas.Skein.PlanarInterior

/-!
# Systems of curves with straight ends

A compact subset of a surface with boundary which near each point is a smooth arc, and which next
to the boundary runs along the axes of finitely many half-plane charts, is a disjoint union of
smooth loops and smooth arcs, and the arcs begin and end along these axes.  The proof trims the
straight ends, takes the curves of what is left from the planar interior of the surface, and puts
the straight ends back.

## Main definitions

* `MixedLemmas.Skein.IsStraightSystem C χ δ`: the compact set `C` is a system of curves which runs
  along the axes of the charts `χ i` up to the depth `δ`.
* `MixedLemmas.Skein.IsStraightParam C χ δ ℓ γ τ η`: the loops `ℓ` and the arcs `γ` parametrise it.

## Main results

* `MixedLemmas.Skein.IsStraightSystem.exists_param`: every such system has a parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Metric _root_.Skein Skein.SurfaceDiagram Skein.RelFibred FurtherTheory.ColouredRelExists

noncomputable section

namespace MixedLemmas.Skein

/-- The open half-plane in coordinates of the complex plane in which the real axis runs
perpendicularly to the boundary and the origin is the point at depth `d`. -/
def depthCoord (d : ℝ) : OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ where
  toFun z := ⟨d - z.1 0, z.1 1⟩
  invFun w := halfPoint (d - w.re) w.im
  source := {z | 0 < z.1 0}
  target := {w | w.re < d}
  map_source' z hz := by
    change d - z.1 0 < d
    linarith [show 0 < z.1 0 from hz]
  map_target' w hw := by
    change 0 < max (d - w.re) 0
    exact lt_max_of_lt_left (by linarith [show w.re < d from hw])
  left_inv' z hz := by
    simp only [sub_sub_cancel]
    exact halfPoint_eta z
  right_inv' w hw := by
    have h : 0 ≤ d - w.re := by linarith [show w.re < d from hw]
    apply Complex.ext
    · simp [halfPoint_val_zero, max_eq_left h]
    · simp [halfPoint_val_one]
  open_source := isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
  open_target := isOpen_lt Complex.continuous_re continuous_const
  continuousOn_toFun := by
    have h : Continuous fun z : EuclideanHalfSpace 2 => (⟨d - z.1 0, z.1 1⟩ : ℂ) := by
      have h0 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
      have h1 : Continuous fun z : EuclideanHalfSpace 2 => z.1 1 :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
      have h2 : (fun z : EuclideanHalfSpace 2 => (⟨d - z.1 0, z.1 1⟩ : ℂ)) =
          fun z => ((d - z.1 0 : ℝ) : ℂ) + ((z.1 1 : ℝ) : ℂ) * Complex.I :=
        funext fun z => Complex.mk_eq_add_mul_I _ _
      rw [h2]
      fun_prop
    exact h.continuousOn
  continuousOn_invFun := (continuous_halfPoint.comp
    ((continuous_const.sub Complex.continuous_re).prodMk Complex.continuous_im)).continuousOn

/-- The coordinates by depth are smooth. -/
theorem contMDiffOn_depthCoord (d : ℝ) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (depthCoord d) (depthCoord d).source := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (((d - v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) := by
    have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub h0)).add
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  refine ((h.contMDiff.comp (𝓡∂ 2).contMDiff).contMDiffOn).congr fun z _ => ?_
  exact Complex.mk_eq_add_mul_I _ _

/-- The inverse of the coordinates by depth is smooth. -/
theorem contMDiffOn_depthCoord_symm (d : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (depthCoord d).symm (depthCoord d).target := by
  intro w hw
  have h : ContDiff ℝ ∞ fun w : ℂ => ((d - w.re, w.im) : ℝ × ℝ) :=
    (contDiff_const.sub Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff
  exact ((contMDiffAt_halfPoint (q := (d - w.re, w.im))
    (by linarith [show w.re < d from hw])).comp w h.contMDiff.contMDiffAt).contMDiffWithinAt

/-- A curve is regular where a function along it has nonzero derivative. -/
theorem mfderiv_ne_zero_of_hasDerivAt_comp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {c : ℝ → M} {f : M → ℝ} {t d : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c t)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t)
    (h : HasDerivAt (f ∘ c) d t) (hd : d ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0 := by
  intro h0
  have h1 := mfderiv_comp t hf hc
  rw [h0, h.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  have h2 : ContinuousLinearMap.toSpanSingleton ℝ d = (0 : ℝ →L[ℝ] ℝ) :=
    h1.trans (ContinuousLinearMap.comp_zero _)
  exact hd (by simpa using DFunLike.congr_fun h2 (1 : ℝ))

/-- A closed set which in smooth plane coordinates is the first axis is a local arc at the
centre. -/
theorem isLocalArc_of_chart {G : Type*} [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] {C : Set G} (hC : IsClosed C)
    {e : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target) {y : G} (hy : y ∈ e.source)
    (hy0 : e y = 0) (h : ∀ z ∈ e.source, (z ∈ C ↔ e z 1 = 0)) : IsLocalArc (𝓡 2) C y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (hy0 ▸ e.map_source hy))
  set a := r / 2
  have ha : 0 < a := half_pos hr
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • EuclideanSpace.single 0 1 with hv
  have hv1 : ∀ t, v t 1 = 0 := fun t => by simp [hv]
  have hv0 : ∀ t, v t 0 = t := fun t => by simp [hv]
  have hvn : ∀ t, ‖v t‖ = |t| := fun t => by simp [hv, norm_smul]
  have hvs : ContDiff ℝ ∞ v := contDiff_id.smul contDiff_const
  have hveq : ∀ w : EuclideanSpace ℝ (Fin 2), w 1 = 0 → v (w 0) = w := fun w hw => by
    ext i
    fin_cases i
    · exact hv0 _
    · exact (hv1 _).trans hw.symm
  have hmem : ∀ t ∈ Icc (0 - a) (0 + a), v t ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
    fun t ht => by
      rw [mem_ball_zero_iff, hvn]
      exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t| ≤ a).trans_lt (half_lt_self hr)
  set c : ℝ → G := fun t => e.symm (v t)
  have hcs : ∀ t ∈ Icc (0 - a) (0 + a), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c t := fun t ht =>
    (he'.contMDiffAt (e.open_target.mem_nhds (hball (hmem t ht)))).comp t hvs.contMDiff.contMDiffAt
  have hO : IsOpen (e.symm '' ball 0 a) := e.symm.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball (half_le_self hr.le)).trans hball)
  have h0 : c 0 = y := by
    simp only [c, hv, zero_smul, ← hy0]
    exact e.left_inv hy
  rw [← h0]
  refine isLocalArc_of_union ha (fun t ht => (hcs t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hcs t (Ioo_subset_Icc_self ht)).contMDiffWithinAt) (fun t ht => ?_)
    (fun t ht t' ht' heq => ?_) (hC.sdiff hO) ?_ ?_
  · have ht' := Ioo_subset_Icc_self ht
    have hpr := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff (n := ∞)
    have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => e z 0) (c t) :=
      hpr.contMDiffAt.comp _ (he.contMDiffAt
        (e.open_source.mem_nhds (e.map_target (hball (hmem t ht')))))
    refine mfderiv_ne_zero_of_hasDerivAt_comp (hf.mdifferentiableAt (by simp))
      ((hcs t ht').mdifferentiableAt (by simp)) ((hasDerivAt_id t).congr_of_eventuallyEq ?_)
      one_ne_zero
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    simp only [Function.comp_apply, c, e.right_inv (hball (hmem u (Ioo_subset_Icc_self hu))), hv0,
      id]
  · have h1 := congrArg (fun w => w 0) (e.symm.injOn (hball (hmem t ht)) (hball (hmem t' ht')) heq)
    simpa only [hv0] using h1
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨-, hn⟩
    refine hn (mem_image_of_mem _ ?_)
    rw [mem_ball_zero_iff, hvn]
    exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ sdiff_subset)
    · by_cases hzO : z ∈ e.symm '' ball 0 a
      · obtain ⟨w, hw, rfl⟩ := hzO
        have hwt := hball (ball_subset_ball (half_le_self hr.le) hw)
        have hw1 := (h _ (e.map_target hwt)).1 hz
        rw [e.right_inv hwt] at hw1
        rw [← hveq w hw1, mem_ball_zero_iff, hvn, abs_lt] at hw
        refine Or.inl ⟨w 0, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
        simp only [c, hveq w hw1]
      · exact Or.inr ⟨hz, hzO⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine (h _ (e.map_target (hball (hmem t ht)))).2 ?_
      rw [e.right_inv (hball (hmem t ht)), hv1]

universe u

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {C : Set F}
  {χ : ι → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point with coordinates in the half-plane is an interior point of the surface exactly when it
has positive depth. -/
theorem isInteriorPoint_symm_halfPoint_iff {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    {x y : ℝ} (hx : 0 ≤ x) (ht : halfPoint x y ∈ e.target) :
    (𝓡∂ 2).IsInteriorPoint (e.symm (halfPoint x y)) ↔ 0 < x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    Brouwer.isBoundaryPoint_halfSpace_iff e (e.map_target ht), e.right_inv ht,
    halfPoint_val_zero, max_eq_left hx]
  exact ⟨fun h' => lt_of_le_of_ne hx (Ne.symm h'), fun h' => h'.ne'⟩

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve along the axis of a half-plane chart is smooth. -/
theorem contMDiffWithinAt_depthCurve {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : IsSmoothChart (𝓡∂ 2) e) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {s : Set ℝ}
    (hs : ∀ u ∈ s, 0 ≤ g u) {u : ℝ} (hu : u ∈ s) (ht : halfPoint (g u) 0 ∈ e.target) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u => e.symm (halfPoint (g u) 0)) s u :=
  (he.2.contMDiffAt (e.open_target.mem_nhds ht)).comp_contMDiffWithinAt u
    ((contMDiffOn_halfPoint (g u, 0) (hs u hu)).comp (t := {r : ℝ × ℝ | 0 ≤ r.1}) u
      (hg.prodMk contDiff_const).contMDiff.contMDiffAt.contMDiffWithinAt hs)

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve along the axis of a half-plane chart is regular where its depth is. -/
theorem mfderiv_depthCurve_ne_zero {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : IsSmoothChart (𝓡∂ 2) e) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {u d : ℝ} (hu : 0 < g u)
    (ht : halfPoint (g u) 0 ∈ e.target) (hd : HasDerivAt g d u) (hd0 : d ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => e.symm (halfPoint (g u) 0)) u ≠ 0 := by
  have hpos : {v | 0 < g v} ∈ 𝓝 u := (isOpen_lt continuous_const hg.continuous).mem_nhds hu
  have hc := (contMDiffWithinAt_depthCurve he hg (s := {v | 0 < g v}) (fun v hv => le_of_lt hv) hu
    ht).contMDiffAt hpos
  refine mfderiv_ne_zero_of_hasDerivAt_comp (f := fun y => (e y).1 0)
    (((contMDiffOn_inwardCoord he).contMDiffAt (e.open_source.mem_nhds
      (e.map_target ht))).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    (hd.congr_of_eventuallyEq ?_) hd0
  have htv : ∀ᶠ v in 𝓝 u, halfPoint (g v) 0 ∈ e.target :=
    (continuous_halfPoint.comp (hg.continuous.prodMk continuous_const)).continuousAt.eventually_mem
      (e.open_target.mem_nhds ht)
  filter_upwards [hpos, htv] with v hv hvt
  simp only [Function.comp_apply, e.right_inv hvt, halfPoint_val_zero]
  exact max_eq_left (le_of_lt hv)

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The compact set `C` is a **system of curves with straight ends** in the half-plane charts
`χ i`: up to the depth `δ` it is the axis of each chart, and near every other point it is a smooth
arc. -/
structure IsStraightSystem (C : Set F) (χ : ι → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (δ : ℝ) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact C
  /-- The charts are smooth. -/
  isSmoothChart : ∀ i, IsSmoothChart (𝓡∂ 2) (χ i)
  /-- The domains of the charts are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (χ i).source (χ j).source
  /-- The depth is positive. -/
  pos : 0 < δ
  /-- The charts reach as far as the depth. -/
  mem_target : ∀ i x y, x ≤ δ → |y| ≤ δ → halfPoint x y ∈ (χ i).target
  /-- Up to the depth the set is the axis of each chart. -/
  mem_iff : ∀ i x y, 0 ≤ x → x ≤ δ → |y| ≤ δ → ((χ i).symm (halfPoint x y) ∈ C ↔ y = 0)
  /-- Near every point but the ends the set is a smooth arc. -/
  arc : ∀ p ∈ C, (∀ i, p ≠ (χ i).symm (halfPoint 0 0)) → IsArcAt C p

namespace IsStraightSystem

variable (h : IsStraightSystem C χ δ)
include h

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points in the boxes of the charts are the same only if they have the same coordinates. -/
theorem eq_of_symm_eq {i i' : ι} {x y x' y' : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ δ) (hy : |y| ≤ δ)
    (hx' : 0 ≤ x') (hxδ' : x' ≤ δ) (hy' : |y'| ≤ δ)
    (he : (χ i).symm (halfPoint x y) = (χ i').symm (halfPoint x' y')) :
    i = i' ∧ x = x' ∧ y = y' := by
  have h1 := (χ i).map_target (h.mem_target i x y hxδ hy)
  have h2 := (χ i').map_target (h.mem_target i' x' y' hxδ' hy')
  have hii : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (h.disjoint hne) h1 (he ▸ h2)
  subst hii
  exact ⟨rfl, halfPoint_injOn hx hx' ((χ i).symm.injOn (h.mem_target i x y hxδ hy)
    (h.mem_target i x' y' hxδ' hy') he)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The trimmed system.**  Away from the half of the straight ends next to the boundary the
system is a system of arcs in the interior of the surface, with coordinates along the straight
ends. -/
theorem exists_isArcSystem [Finite ι] {G : Type*} [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] {j : OpenPartialHomeomorph F G}
    (hsrc : j.source = (𝓡∂ 2).interior F) (htgt : j.target = univ)
    (hj : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ j j.source) (hj' : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ j.symm) :
    ∃ (C' : Set G) (E : ι → OpenPartialHomeomorph G ℂ), IsArcSystem C' E ∧
      (∀ y, y ∈ C' ↔ j.symm y ∈ C ∧ ∀ i, ∀ x ∈ Ico 0 (δ / 2),
        j.symm y ≠ (χ i).symm (halfPoint x 0)) ∧
      ∀ i x, 0 ≤ x → ((-x : ℝ) : ℂ) ∈ (E i).target → halfPoint (δ / 2 + x) 0 ∈ (χ i).target ∧
        j.symm ((E i).symm ((-x : ℝ) : ℂ)) = (χ i).symm (halfPoint (δ / 2 + x) 0) := by
  have hδ := h.pos
  set d := δ / 2 with hd
  have hd0 : 0 < d := half_pos hδ
  have hdδ : d < δ := half_lt_self hδ
  have h00 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  -- the removed boxes
  set Z : ι → Set F := fun i => (χ i).source ∩ χ i ⁻¹' {z | z.1 0 < d ∧ |z.1 1| < δ} with hZ
  have hZo : ∀ i, IsOpen (Z i) := fun i => (χ i).isOpen_inter_preimage <|
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
      continuous_const).inter (isOpen_lt
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).abs
        continuous_const)
  have hCZ : ∀ p ∈ C, ∀ i, p ∈ Z i ↔ ∃ x ∈ Ico 0 d, p = (χ i).symm (halfPoint x 0) := by
    intro p hp i
    constructor
    · rintro ⟨hps, h0, h1⟩
      have h2 : p = (χ i).symm (halfPoint ((χ i p).1 0) ((χ i p).1 1)) := by
        rw [halfPoint_eta, (χ i).left_inv hps]
      have h3 := (h.mem_iff i _ _ (χ i p).2 (h0.le.trans hdδ.le) h1.le).1 (h2 ▸ hp)
      rw [h3] at h2
      exact ⟨_, ⟨(χ i p).2, h0⟩, h2⟩
    · rintro ⟨x, hx, rfl⟩
      have ht := h.mem_target i x 0 (hx.2.le.trans hdδ.le) h00
      refine ⟨(χ i).map_target ht, ?_⟩
      rw [mem_preimage, (χ i).right_inv ht]
      exact ⟨by rw [halfPoint_val_zero, max_eq_left hx.1]; exact hx.2, by
        rw [halfPoint_val_one, abs_zero]; exact hδ⟩
  set CF : Set F := C \ ⋃ i, Z i with hCF
  have hCFc : IsCompact CF := h.isCompact.diff (isOpen_iUnion hZo)
  have hCFmem : ∀ p, p ∈ CF ↔ p ∈ C ∧ ∀ i, ∀ x ∈ Ico 0 d, p ≠ (χ i).symm (halfPoint x 0) := by
    intro p
    rw [hCF, mem_sdiff, mem_iUnion, not_exists]
    refine and_congr_right fun hp => forall_congr' fun i => ?_
    rw [hCZ p hp i]
    push Not
    rfl
  have hCFint : CF ⊆ j.source := fun p hp => by
    rw [hsrc]
    exact isInteriorPoint_of_isArcAt (h.arc p hp.1 fun i => ((hCFmem p).1 hp).2 i 0 ⟨le_rfl, hd0⟩)
  have hjc : Continuous j.symm := hj'.continuous
  set C' : Set G := j.symm ⁻¹' CF with hC'
  have hC'c : IsCompact C' := by
    have h1 : C' = j '' CF := by
      refine Subset.antisymm (fun y hy => ⟨j.symm y, hy, j.right_inv (htgt ▸ mem_univ y)⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [hC', mem_preimage, j.left_inv (hCFint hp)]
      exact hp
    rw [h1]
    exact hCFc.image_of_continuousOn (j.continuousOn.mono hCFint)
  set E : ι → OpenPartialHomeomorph G ℂ := fun i => j.symm ≫ₕ (χ i ≫ₕ depthCoord d) with hE
  have hEsymm : ∀ i w,
      j.symm ((E i).symm w) = j.symm (j ((χ i).symm (halfPoint (d - w.re) w.im))) := fun i w => rfl
  have hEt : ∀ i w, w ∈ (E i).target ↔ w.re < d ∧ halfPoint (d - w.re) w.im ∈ (χ i).target := by
    intro i w
    simp only [hE, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    refine ⟨fun hw => hw.1, fun hw => ⟨hw, ?_⟩⟩
    change (χ i).symm (halfPoint (d - w.re) w.im) ∈ j.source
    have h1 : 0 < d - w.re := by linarith [hw.1]
    rw [hsrc]
    exact (isInteriorPoint_symm_halfPoint_iff h1.le hw.2).2 h1
  have hEinv : ∀ i w, w ∈ (E i).target →
      j.symm ((E i).symm w) = (χ i).symm (halfPoint (d - w.re) w.im) := by
    intro i w hw
    rw [hEsymm]
    simp only [hE, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hw
    exact j.left_inv hw.2
  have hball : ∀ i, ball (0 : ℂ) d ⊆ (E i).target := fun i w hw => by
    rw [mem_ball_zero_iff] at hw
    have h1 := (Complex.abs_re_le_norm w).trans_lt hw
    have h2 := (Complex.abs_im_le_norm w).trans_lt hw
    rw [abs_lt] at h1
    exact (hEt i w).2 ⟨h1.2, h.mem_target i _ _ (by linarith) (h2.le.trans hdδ.le)⟩
  have hE0 : ∀ i, j.symm ((E i).symm 0) = (χ i).symm (halfPoint d 0) := fun i => by
    rw [hEinv i 0 (hball i (mem_ball_self hd0))]
    simp
  refine ⟨C', E, ⟨hC'c, fun i => ?_, fun i => ?_, fun i => hball i (mem_ball_self hd0),
    fun i i' he => ?_, fun i => ⟨d, hd0, hball i, ?_⟩, fun y hy hne => ?_⟩, fun y => hCFmem _,
    fun i x hx hxt => ?_⟩
  · rw [hE]
    exact ((contMDiffOn_depthCoord d).comp' (h.isSmoothChart i).1).comp' hj'.contMDiffOn
  · have h1 := hj.comp' ((h.isSmoothChart i).2.comp' (contMDiffOn_depthCoord_symm d))
    exact h1
  · have h1 := congrArg j.symm he
    simp only [hE0] at h1
    exact (h.eq_of_symm_eq hd0.le hdδ.le h00 hd0.le hdδ.le h00 h1).1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hy, w, hw, rfl⟩
      have hwt := hball i hw
      rw [mem_ball_zero_iff] at hw
      have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
      have h2 := (Complex.abs_im_le_norm w).trans_lt hw
      have h3 : (χ i).symm (halfPoint (d - w.re) w.im) ∈ CF := hEinv i w hwt ▸ hy
      obtain ⟨hC, hn⟩ := (hCFmem _).1 h3
      have h4 : w.im = 0 := (h.mem_iff i _ _ (by linarith) (by linarith) (h2.le.trans hdδ.le)).1 hC
      have h5 : w.re ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        exact hn i (d - w.re) ⟨by linarith, by linarith⟩ (by rw [h4])
      exact ⟨w, ⟨w.re, ⟨h1.1, h5⟩, Complex.ext rfl h4.symm⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) d := ofReal_mem_ball (abs_lt.2 ⟨hx.1, hx.2.trans_lt hd0⟩)
      refine ⟨?_, mem_image_of_mem _ hxb⟩
      rw [hC', mem_preimage, hEinv i _ (hball i hxb), hCFmem, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨(h.mem_iff i _ _ (by linarith [hx.2]) (by linarith [hx.1]) h00).2 rfl,
        fun i' x' hx' he => ?_⟩
      have h1 := (h.eq_of_symm_eq (by linarith [hx.2]) (by linarith [hx.1]) h00 hx'.1
        (hx'.2.le.trans hdδ.le) h00 he).2.1
      linarith [hx.2, hx'.2]
  · set p := j.symm y with hp
    obtain ⟨hpC, hpn⟩ := (hCFmem p).1 hy
    obtain ⟨e, he, hpe, he0, heK⟩ :=
      isArcAt_iff.1 (h.arc p hpC fun i => hpn i 0 ⟨le_rfl, hd0⟩)
    -- near the point nothing is removed
    set A : ι → Set F := fun i => (fun x => (χ i).symm (halfPoint x 0)) '' Icc 0 d
    have hAc : ∀ i, IsCompact (A i) := fun i => by
      refine isCompact_Icc.image_of_continuousOn ((χ i).continuousOn_symm.comp
        (continuous_halfPoint.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun x hx => h.mem_target i x 0 (hx.2.trans hdδ.le) h00)
    set O : Set F := (⋃ i, A i)ᶜ
    have hO : IsOpen O := (isCompact_iUnion hAc).isClosed.isOpen_compl
    have hpO : p ∈ O := by
      intro hpA
      obtain ⟨i, x, hx, hxp⟩ := mem_iUnion.1 hpA
      rcases eq_or_lt_of_le hx.2 with rfl | h1
      · refine hne i ?_
        exact j.symm.injOn (by simp [htgt]) (by simp [htgt]) (hxp.symm.trans (hE0 i).symm)
      · exact hpn i x ⟨hx.1, h1⟩ hxp.symm
    have hOC : ∀ q ∈ O, q ∈ CF ↔ q ∈ C := fun q hq => by
      rw [hCFmem]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', fun i x hx he =>
        hq (mem_iUnion.2 ⟨i, x, ⟨hx.1, hx.2.le⟩, he.symm⟩)⟩⟩
    have he₁ := he.restrOpen O hO
    refine isLocalArc_of_chart hC'c.isClosed (e := j.symm ≫ₕ e.restrOpen O hO)
      (he₁.1.comp' (hj'.contMDiffOn (s := j.symm.source))) (hj.comp' he₁.2) ?_ he0 fun z hz => ?_
    · refine ⟨by simp [htgt], ?_⟩
      rw [mem_preimage, OpenPartialHomeomorph.restrOpen_source]
      exact ⟨hpe, hpO⟩
    · have hz' : j.symm z ∈ e.source ∩ O := by
        rw [← OpenPartialHomeomorph.restrOpen_source e O hO]
        exact hz.2
      exact (hOC _ hz'.2).trans (heK _ hz'.1)
  · have h1 := hEinv i _ hxt
    have h2 := ((hEt i _).1 hxt).2
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_neg_eq_add] at h1 h2
    exact ⟨h2, h1⟩

end IsStraightSystem

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The loops `ℓ` and the arcs `γ` **parametrise** the system of curves `C` with straight ends in
the charts `χ i`: they are smooth, regular, embedded and disjoint, they fill `C`, every end is the
beginning or the end of exactly one arc, named by `τ`, and next to the ends the arcs run along the
axes of the charts. -/
structure IsStraightParam (C : Set F) (χ : ι → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (δ : ℝ) {n m : ℕ} (ℓ : Fin n → ℝ → F) (γ : Fin m → ℝ → F) (τ : Fin m × Bool → ι) (η : ℝ) :
    Prop where
  /-- The straight ends have positive length. -/
  pos : 0 < η
  /-- The loops are smooth. -/
  contMDiff_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (ℓ i)
  /-- The loops have period one. -/
  periodic : ∀ i s, ℓ i (s + 1) = ℓ i s
  /-- The loops are regular. -/
  loop_regular : ∀ i s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (ℓ i) s ≠ 0
  /-- The loops are embedded and disjoint. -/
  loop_injective : ∀ i j s t, ℓ i s = ℓ j t → i = j ∧ ∃ z : ℤ, s = t + z
  /-- The arcs are smooth. -/
  contMDiffOn_arc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1)
  /-- The arcs are regular. -/
  arc_regular : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) s ≠ 0
  /-- The arcs are embedded and disjoint. -/
  arc_injective : ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    γ j s = γ j' t → j = j' ∧ s = t
  /-- The loops miss the arcs. -/
  loop_ne_arc : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, ℓ i s ≠ γ j t
  /-- Every end belongs to exactly one end of one arc. -/
  bijective : Function.Bijective τ
  /-- At its beginning an arc runs along the axis of a chart. -/
  start : ∀ j, ∃ c > 0, c * η ≤ δ ∧ ∀ s ∈ Icc (0 : ℝ) η,
    γ j s = (χ (τ (j, false))).symm (halfPoint (c * s) 0)
  /-- At its end an arc runs along the axis of a chart. -/
  stop : ∀ j, ∃ c > 0, c * η ≤ δ ∧ ∀ s ∈ Icc (0 : ℝ) η,
    γ j (1 - s) = (χ (τ (j, true))).symm (halfPoint (c * s) 0)
  /-- They fill the system. -/
  cover : C = (⋃ i, range (ℓ i)) ∪ ⋃ j, γ j '' Icc 0 1

/-- **The curves of a system with straight ends.** -/
theorem IsStraightSystem.exists_param [Finite ι] (h : IsStraightSystem C χ δ) :
    ∃ (n m : ℕ) (ℓ : Fin n → ℝ → F) (γ : Fin m → ℝ → F) (τ : Fin m × Bool → ι) (η : ℝ),
      IsStraightParam C χ δ ℓ γ τ η := by
  have hδ := h.pos
  set d := δ / 2 with hd
  have hd0 : 0 < d := half_pos hδ
  have hdδ : d < δ := half_lt_self hδ
  have h00 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  by_cases hne : IsEmpty ι ∧ C = ∅
  · obtain ⟨hι, rfl⟩ := hne
    exact ⟨0, 0, Fin.elim0, Fin.elim0, fun p => p.1.elim0, 1,
      { pos := one_pos
        contMDiff_loop := fun i => i.elim0
        periodic := fun i => i.elim0
        loop_regular := fun i => i.elim0
        loop_injective := fun i => i.elim0
        contMDiffOn_arc := fun i => i.elim0
        arc_regular := fun i => i.elim0
        arc_injective := fun i => i.elim0
        loop_ne_arc := fun i => i.elim0
        bijective := ⟨fun p => p.1.elim0, fun i => isEmptyElim i⟩
        start := fun i => i.elim0
        stop := fun i => i.elim0
        cover := by simp }⟩
  have hF : ((𝓡∂ 2).interior F).Nonempty := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 fun hC => hne ⟨hι, hC⟩
      exact ⟨p, isInteriorPoint_of_isArcAt (h.arc p hp fun i => isEmptyElim i)⟩
    · exact ⟨_, (isInteriorPoint_symm_halfPoint_iff hδ.le (h.mem_target i _ _ le_rfl h00)).2 hδ⟩
  obtain ⟨G, _, _, _, _, j, hsrc, htgt, hj, hj', -⟩ := exists_planarInterior hF
  obtain ⟨C', E, hC', hmem, hEaxis⟩ := h.exists_isArcSystem hsrc htgt hj hj'
  obtain ⟨n, m, ℓ, γ, τ, η₀, hP⟩ := exists_curves hC'
  have hjinj : Function.Injective j.symm := fun a b hab =>
    j.symm.injOn (by simp [htgt]) (by simp [htgt]) hab
  choose c₀ hc₀ hstart using hP.start
  choose c₁ hc₁ hstop using hP.stop
  set η' := min η₀ (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hP.pos one_half_pos
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η₀ := min_le_left _ _
  set A : Fin m → ℝ := fun k => d / c₀ k with hA
  set B : Fin m → ℝ := fun k => d / c₁ k with hB
  have hA0 : ∀ k, 0 < A k := fun k => div_pos hd0 (hc₀ k)
  have hB0 : ∀ k, 0 < B k := fun k => div_pos hd0 (hc₁ k)
  set L : Fin m → ℝ := fun k => 1 + A k + B k with hL
  have hL0 : ∀ k, 0 < L k := fun k => by linarith [hA0 k, hB0 k]
  set θ : Fin m → ℝ → ℝ := fun k u => L k * u - A k with hθ
  have hθ₀ : ∀ k u, d + c₀ k * θ k u = c₀ k * L k * u := fun k u => by
    have := (hc₀ k).ne'
    simp only [hθ, hA]
    field_simp
    ring
  have hθ₁ : ∀ k u, d + c₁ k * (1 - θ k u) = c₁ k * L k * (1 - u) := fun k u => by
    have := (hc₁ k).ne'
    simp only [hθ, hL, hB]
    field_simp
    ring
  set Γ : Fin m → ℝ → F := fun k u =>
    if θ k u < 0 then (χ (τ (k, false))).symm (halfPoint (c₀ k * L k * u) 0)
    else if θ k u ≤ 1 then j.symm (γ k (θ k u))
    else (χ (τ (k, true))).symm (halfPoint (c₁ k * L k * (1 - u)) 0) with hΓ
  -- the arc along the axes of the two charts
  have hΓ0 : ∀ k u, 0 ≤ u → θ k u ≤ η' → halfPoint (c₀ k * L k * u) 0 ∈ (χ (τ (k, false))).target ∧
      Γ k u = (χ (τ (k, false))).symm (halfPoint (c₀ k * L k * u) 0) := by
    intro k u hu hθu
    rcases lt_or_ge (θ k u) 0 with h1 | h1
    · refine ⟨h.mem_target _ _ _ ?_ h00, by simp only [hΓ, if_pos h1]⟩
      rw [← hθ₀]
      linarith [mul_neg_of_pos_of_neg (hc₀ k) h1]
    · obtain ⟨h2, h3⟩ := hstart k (θ k u) ⟨h1, hθu.trans hη'η⟩
      obtain ⟨h4, h5⟩ := hEaxis _ _ (mul_nonneg (hc₀ k).le h1) h2
      rw [← hd, hθ₀] at h4 h5
      refine ⟨h4, ?_⟩
      simp only [hΓ, if_neg (not_lt.2 h1), if_pos (show θ k u ≤ 1 by linarith)]
      rw [h3, h5]
  have hΓm : ∀ k u, θ k u ∈ Icc (0 : ℝ) 1 → Γ k u = j.symm (γ k (θ k u)) := fun k u hu => by
    simp only [hΓ, if_neg (not_lt.2 hu.1), if_pos hu.2]
  have hΓ1 : ∀ k u, u ≤ 1 → 1 - η' ≤ θ k u →
      halfPoint (c₁ k * L k * (1 - u)) 0 ∈ (χ (τ (k, true))).target ∧
      Γ k u = (χ (τ (k, true))).symm (halfPoint (c₁ k * L k * (1 - u)) 0) := by
    intro k u hu hθu
    have h0 : ¬ θ k u < 0 := by linarith
    rcases lt_or_ge 1 (θ k u) with h1 | h1
    · refine ⟨h.mem_target _ _ _ ?_ h00, by simp only [hΓ, if_neg h0, if_neg (not_le.2 h1)]⟩
      rw [← hθ₁]
      linarith [mul_neg_of_pos_of_neg (hc₁ k) (sub_neg.2 h1)]
    · obtain ⟨h2, h3⟩ := hstop k (1 - θ k u) ⟨by linarith, by linarith⟩
      obtain ⟨h4, h5⟩ := hEaxis _ _ (mul_nonneg (hc₁ k).le (sub_nonneg.2 h1)) h2
      rw [← hd, hθ₁] at h4 h5
      refine ⟨h4, ?_⟩
      simp only [hΓ, if_neg h0, if_pos h1]
      rw [← h5, ← h3, sub_sub_cancel]
  have hθc : ∀ k, ContDiff ℝ ∞ (θ k) := fun k =>
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hθd : ∀ k u, HasDerivAt (θ k) (L k) u := fun k u =>
    (((hasDerivAt_id u).const_mul (L k)).sub_const (A k)).congr_deriv (mul_one _)
  have hS₀ : ∀ k, 0 < c₀ k * L k := fun k => mul_pos (hc₀ k) (hL0 k)
  have hS₁ : ∀ k, 0 < c₁ k * L k := fun k => mul_pos (hc₁ k) (hL0 k)
  have hloc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ k) (Icc 0 1) u ∧
      (u ∈ Ioo (0 : ℝ) 1 → mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ k) u ≠ 0) := by
    intro k u hu
    rcases lt_or_ge (θ k u) η' with h1 | h1
    · have hg : ContDiff ℝ ∞ fun v : ℝ => c₀ k * L k * v := contDiff_const.mul contDiff_id
      have hnb : {v | θ k v < η'} ∈ 𝓝 u :=
        (isOpen_lt (hθc k).continuous continuous_const).mem_nhds h1
      have ht := (hΓ0 k u hu.1 h1.le)
      refine ⟨(contMDiffWithinAt_depthCurve (h.isSmoothChart _) hg
        (fun v hv => mul_nonneg (hS₀ k).le hv.1) hu ht.1).congr_of_eventuallyEq ?_ ht.2,
        fun hu' => ?_⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, self_mem_nhdsWithin] with v hv hv'
        exact (hΓ0 k v hv'.1 (le_of_lt hv)).2
      · have hev : Γ k =ᶠ[𝓝 u] fun v => (χ (τ (k, false))).symm (halfPoint (c₀ k * L k * v) 0) := by
          filter_upwards [hnb, Ioi_mem_nhds hu'.1] with v hv hv'
          exact (hΓ0 k v (le_of_lt hv') (le_of_lt hv)).2
        rw [hev.mfderiv_eq]
        exact mfderiv_depthCurve_ne_zero (h.isSmoothChart _) hg (mul_pos (hS₀ k) hu'.1) ht.1
          (((hasDerivAt_id u).const_mul _).congr_deriv (mul_one _)) (hS₀ k).ne'
    rcases lt_or_ge (1 - η') (θ k u) with h2 | h2
    · have hg : ContDiff ℝ ∞ fun v : ℝ => c₁ k * L k * (1 - v) :=
        contDiff_const.mul (contDiff_const.sub contDiff_id)
      have hnb : {v | 1 - η' < θ k v} ∈ 𝓝 u :=
        (isOpen_lt continuous_const (hθc k).continuous).mem_nhds h2
      have ht := (hΓ1 k u hu.2 h2.le)
      refine ⟨(contMDiffWithinAt_depthCurve (h.isSmoothChart _) hg
        (fun v hv => mul_nonneg (hS₁ k).le (sub_nonneg.2 hv.2)) hu ht.1).congr_of_eventuallyEq ?_
        ht.2, fun hu' => ?_⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, self_mem_nhdsWithin] with v hv hv'
        exact (hΓ1 k v hv'.2 (le_of_lt hv)).2
      · have hev : Γ k =ᶠ[𝓝 u]
            fun v => (χ (τ (k, true))).symm (halfPoint (c₁ k * L k * (1 - v)) 0) := by
          filter_upwards [hnb, Iio_mem_nhds hu'.2] with v hv hv'
          exact (hΓ1 k v (le_of_lt hv') (le_of_lt hv)).2
        rw [hev.mfderiv_eq]
        refine mfderiv_depthCurve_ne_zero (h.isSmoothChart _) hg
          (mul_pos (hS₁ k) (sub_pos.2 hu'.2)) ht.1
          (((hasDerivAt_id u).const_sub 1).const_mul (c₁ k * L k)) ?_
        rw [mul_neg, mul_one]
        exact neg_ne_zero.2 (hS₁ k).ne'
    · have hu1 : θ k u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hev : Γ k =ᶠ[𝓝 u] j.symm ∘ γ k ∘ θ k := by
        filter_upwards [(hθc k).continuous.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds hu1.1 hu1.2)] with v hv
        exact hΓm k v (Ioo_subset_Icc_self hv)
      have hmem : θ k u ∈ Ioo (-η₀) (1 + η₀) :=
        ⟨by linarith [hu1.1, hP.pos], by linarith [hu1.2, hP.pos]⟩
      have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ k) (θ k u) :=
        (hP.contMDiffOn_arc k).contMDiffAt (Ioo_mem_nhds hmem.1 hmem.2)
      have hγθ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ k ∘ θ k) u :=
        hγ.comp u (hθc k).contMDiff.contMDiffAt
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ k) u :=
        ((hj' _).comp u hγθ).congr_of_eventuallyEq hev
      refine ⟨hsm.contMDiffWithinAt, fun _ h0 => ?_⟩
      have hreg : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ k ∘ θ k) u ≠ 0 :=
        mfderiv_comp_ne_zero_of_hasDerivAt (hγ.mdifferentiableAt (by simp)) (hθd k u) (hL0 k).ne'
          (hP.arc_regular k _ hmem)
      refine hreg ?_
      have hsrcu : Γ k u ∈ j.source := by
        rw [hev.eq_of_nhds]
        exact j.map_target (by simp [htgt])
      have h3 : γ k ∘ θ k =ᶠ[𝓝 u] j ∘ Γ k := by
        filter_upwards [hev] with v hv
        rw [Function.comp_apply, Function.comp_apply, hv]
        exact (j.right_inv (by simp [htgt])).symm
      rw [h3.mfderiv_eq, mfderiv_comp u ((hj.contMDiffAt
        (j.open_source.mem_nhds hsrcu)).mdifferentiableAt (by simp))
        (hsm.mdifferentiableAt (by simp)), h0]
      exact ContinuousLinearMap.comp_zero _
  -- the parts of an arc next to the boundary
  set U : Fin m → Bool → ℝ → ℝ := fun k b x =>
    if b then 1 - x / (c₁ k * L k) else x / (c₀ k * L k) with hU
  have hend : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, θ k u ∉ Icc (0 : ℝ) 1 → ∃ b, ∃ x ∈ Ico 0 d,
      Γ k u = (χ (τ (k, b))).symm (halfPoint x 0) ∧ u = U k b x := by
    intro k u hu hn
    rcases lt_or_ge (θ k u) 0 with h1 | h1
    · refine ⟨false, c₀ k * L k * u, ⟨mul_nonneg (hS₀ k).le hu.1, ?_⟩,
        (hΓ0 k u hu.1 (h1.le.trans hη'0.le)).2, ?_⟩
      · rw [← hθ₀]
        linarith [mul_neg_of_pos_of_neg (hc₀ k) h1]
      · simp only [hU, Bool.false_eq_true, if_false]
        rw [mul_div_cancel_left₀ _ (hS₀ k).ne']
    · have h2 : 1 < θ k u := by
        by_contra h2
        exact hn ⟨h1, not_lt.1 h2⟩
      refine ⟨true, c₁ k * L k * (1 - u), ⟨mul_nonneg (hS₁ k).le (sub_nonneg.2 hu.2), ?_⟩,
        (hΓ1 k u hu.2 (by linarith)).2, ?_⟩
      · rw [← hθ₁]
        linarith [mul_neg_of_pos_of_neg (hc₁ k) (sub_neg.2 h2)]
      · simp only [hU, if_true]
        rw [mul_div_cancel_left₀ _ (hS₁ k).ne', sub_sub_cancel]
  have hend' : ∀ k b, ∀ x ∈ Ico 0 d, U k b x ∈ Icc (0 : ℝ) 1 ∧
      Γ k (U k b x) = (χ (τ (k, b))).symm (halfPoint x 0) := by
    intro k b x hx
    cases b
    · have h1 : c₀ k * L k * U k false x = x := by
        simp only [hU, Bool.false_eq_true, if_false]
        exact mul_div_cancel₀ _ (hS₀ k).ne'
      have h2 : 0 ≤ U k false x := by
        simp only [hU, Bool.false_eq_true, if_false]
        exact div_nonneg hx.1 (hS₀ k).le
      have h3 : θ k (U k false x) < 0 := by
        have := hθ₀ k (U k false x)
        rw [h1] at this
        exact neg_of_mul_neg_right (by linarith [hx.2]) (hc₀ k).le
      refine ⟨⟨h2, ?_⟩, ?_⟩
      · by_contra h4
        have h5 : L k * 1 ≤ L k * U k false x :=
          mul_le_mul_of_nonneg_left (not_le.1 h4).le (hL0 k).le
        simp only [hθ, hL] at h3 h5
        linarith [hB0 k]
      · rw [(hΓ0 k _ h2 (h3.le.trans hη'0.le)).2, h1]
    · have h1 : c₁ k * L k * (1 - U k true x) = x := by
        simp only [hU, if_true, sub_sub_cancel]
        exact mul_div_cancel₀ _ (hS₁ k).ne'
      have h2 : U k true x ≤ 1 := by
        simp only [hU, if_true]
        exact sub_le_self _ (div_nonneg hx.1 (hS₁ k).le)
      have h3 : 1 < θ k (U k true x) := by
        have := hθ₁ k (U k true x)
        rw [h1] at this
        have h4 := neg_of_mul_neg_right (show c₁ k * (1 - θ k (U k true x)) < 0 by
          linarith [hx.2]) (hc₁ k).le
        linarith
      refine ⟨⟨?_, h2⟩, ?_⟩
      · by_contra h4
        have h5 : L k * U k true x ≤ L k * 0 :=
          mul_le_mul_of_nonneg_left (not_le.1 h4).le (hL0 k).le
        simp only [hθ] at h3
        linarith [hA0 k]
      · rw [(hΓ1 k _ h2 (by linarith)).2, h1]
  have harcC : ∀ k, ∀ v ∈ Icc (0 : ℝ) 1, γ k v ∈ C' := fun k v hv => by
    rw [hP.cover]
    exact Or.inr (mem_iUnion.2 ⟨k, v, hv, rfl⟩)
  have hloopC : ∀ i v, ℓ i v ∈ C' := fun i v => by
    rw [hP.cover]
    exact Or.inl (mem_iUnion.2 ⟨i, v, rfl⟩)
  have hmid : ∀ y ∈ C', ∀ i, ∀ x ∈ Ico 0 d, j.symm y ≠ (χ i).symm (halfPoint x 0) :=
    fun y hy => ((hmem y).1 hy).2
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, (∀ k, η ≤ A k / L k ∧ η ≤ B k / L k) ∧ 0 < η := by
    refine ((Filter.eventually_all.2 fun k => ?_).and self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
    exact nhdsWithin_le_nhds (Filter.inter_mem (Iic_mem_nhds (div_pos (hA0 k) (hL0 k)))
      (Iic_mem_nhds (div_pos (hB0 k) (hL0 k))))
  refine ⟨n, m, fun i => j.symm ∘ ℓ i, Γ, τ, η,
    { pos := hη0
      contMDiff_loop := fun i => hj'.comp (hP.contMDiff_loop i)
      periodic := fun i s => congrArg j.symm (hP.periodic i s)
      loop_regular := fun i s h0 => hP.loop_regular i s ?_
      loop_injective := fun i i' s t he => hP.loop_injective i i' s t (hjinj he)
      contMDiffOn_arc := fun k u hu => (hloc k u hu).1
      arc_regular := fun k u hu => (hloc k u (Ioo_subset_Icc_self hu)).2 hu
      arc_injective := fun k k' u hu u' hu' he => ?_
      loop_ne_arc := fun i k s u hu he => ?_
      bijective := hP.bijective
      start := fun k => ⟨c₀ k * L k, hS₀ k, ?_, fun s hs => ?_⟩
      stop := fun k => ⟨c₁ k * L k, hS₁ k, ?_, fun s hs => ?_⟩
      cover := ?_ }⟩
  · have h1 : ℓ i = j ∘ (j.symm ∘ ℓ i) := funext fun v => (j.right_inv (by simp [htgt])).symm
    rw [h1, mfderiv_comp s ((hj.contMDiffAt
      (j.open_source.mem_nhds (j.map_target (by simp [htgt])))).mdifferentiableAt (by simp))
      ((hj'.comp (hP.contMDiff_loop i)).contMDiffAt.mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.comp_zero _
  · by_cases h1 : θ k u ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : θ k' u' ∈ Icc (0 : ℝ) 1
    · rw [hΓm k u h1, hΓm k' u' h2] at he
      obtain ⟨rfl, h3⟩ := hP.arc_injective k k' _ h1 _ h2 (hjinj he)
      refine ⟨rfl, mul_left_cancel₀ (hL0 k).ne' ?_⟩
      simp only [hθ] at h3
      linarith
    · obtain ⟨b, x, hx, h3, -⟩ := hend k' u' hu' h2
      rw [hΓm k u h1, h3] at he
      exact absurd he (hmid _ (harcC k _ h1) _ x hx)
    · obtain ⟨b, x, hx, h3, -⟩ := hend k u hu h1
      rw [hΓm k' u' h2, h3] at he
      exact absurd he.symm (hmid _ (harcC k' _ h2) _ x hx)
    · obtain ⟨b, x, hx, h3, h4⟩ := hend k u hu h1
      obtain ⟨b', x', hx', h3', h4'⟩ := hend k' u' hu' h2
      rw [h3, h3'] at he
      obtain ⟨h5, h6, -⟩ := h.eq_of_symm_eq hx.1 (hx.2.le.trans hdδ.le) h00 hx'.1
        (hx'.2.le.trans hdδ.le) h00 he
      have h7 := hP.bijective.1 h5
      rw [Prod.mk.injEq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      exact ⟨rfl, by rw [h4, h4', h6]⟩
  · by_cases h1 : θ k u ∈ Icc (0 : ℝ) 1
    · rw [hΓm k u h1] at he
      exact hP.loop_ne_arc i k s _ h1 (hjinj he)
    · obtain ⟨b, x, hx, h3, -⟩ := hend k u hu h1
      rw [h3] at he
      exact hmid _ (hloopC i s) _ x hx he
  · have h1 := (le_div_iff₀ (hL0 k)).1 (hη k).1
    have h2 := (le_div_iff₀ (hc₀ k)).1 h1
    linarith
  · have h1 := (le_div_iff₀ (hL0 k)).1 (hs.2.trans (hη k).1)
    exact (hΓ0 k s hs.1 (by simp only [hθ]; linarith)).2
  · have h1 := (le_div_iff₀ (hL0 k)).1 (hη k).2
    have h2 := (le_div_iff₀ (hc₁ k)).1 h1
    linarith
  · have h1 := (le_div_iff₀ (hL0 k)).1 (hs.2.trans (hη k).2)
    have h2 := (hΓ1 k (1 - s) (sub_le_self _ hs.1) (by simp only [hθ, hL] at h1 ⊢; linarith)).2
    rwa [sub_sub_cancel] at h2
  · refine Subset.antisymm (fun p hp => ?_) (union_subset ?_ ?_)
    · by_cases hpe : ∃ i, ∃ x ∈ Ico 0 d, p = (χ i).symm (halfPoint x 0)
      · obtain ⟨i, x, hx, rfl⟩ := hpe
        obtain ⟨⟨k, b⟩, rfl⟩ := hP.bijective.2 i
        obtain ⟨h1, h2⟩ := hend' k b x hx
        exact Or.inr (mem_iUnion.2 ⟨k, _, h1, h2⟩)
      · push Not at hpe
        have hpj : p ∈ j.source := by
          rw [hsrc]
          exact isInteriorPoint_of_isArcAt (h.arc p hp fun i => hpe i 0 ⟨le_rfl, hd0⟩)
        have h1 : j p ∈ C' := by
          rw [hmem, j.left_inv hpj]
          exact ⟨hp, hpe⟩
        rw [hP.cover] at h1
        rcases h1 with h1 | h1
        · obtain ⟨i, v, hv⟩ := mem_iUnion.1 h1
          exact Or.inl (mem_iUnion.2 ⟨i, v, by rw [Function.comp_apply, hv, j.left_inv hpj]⟩)
        · obtain ⟨k, v, hv, hvp⟩ := mem_iUnion.1 h1
          have h2 : θ k ((v + A k) / L k) = v := by
            simp only [hθ]
            rw [mul_div_cancel₀ _ (hL0 k).ne', add_sub_cancel_right]
          refine Or.inr (mem_iUnion.2 ⟨k, (v + A k) / L k, ⟨?_, ?_⟩, ?_⟩)
          · exact div_nonneg (add_nonneg hv.1 (hA0 k).le) (hL0 k).le
          · rw [div_le_one (hL0 k)]
            simp only [hL]
            linarith [hv.2, hB0 k]
          · rw [hΓm k _ (h2.symm ▸ hv), h2, hvp, j.left_inv hpj]
    · rintro _ ⟨_, ⟨i, rfl⟩, v, rfl⟩
      exact ((hmem _).1 (hloopC i v)).1
    · rintro _ ⟨_, ⟨k, rfl⟩, u, hu, rfl⟩
      by_cases h1 : θ k u ∈ Icc (0 : ℝ) 1
      · simp only [hΓm k u h1]
        exact ((hmem _).1 (harcC k _ h1)).1
      · obtain ⟨b, x, hx, h3, -⟩ := hend k u hu h1
        simp only [h3]
        exact (h.mem_iff _ x 0 hx.1 (hx.2.le.trans hdδ.le) h00).2 rfl

end MixedLemmas.Skein
