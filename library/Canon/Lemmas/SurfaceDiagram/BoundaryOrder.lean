/-
The direction of the boundary of the closed half-plane in oriented coordinates.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.BoundaryDirection
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.SurfaceDiagram.Image

/-!
# The direction of the boundary of the oriented half-plane

The closed half-plane `x₀ ≥ 0` carries the orientation of the plane.  Local coordinates of the
half-plane that preserve this orientation, with values in the half-plane, run along the boundary
in the same direction as the coordinate `x₁`.  An isotopy that fixes a boundary point keeps the
other boundary points on their sides of it, so two arcs whose ends alternate along the boundary
meet in every position in which their ends alternate.

## Main results

* `Skein.SurfaceDiagram.halfPlaneOrientation`: the orientation of the half-plane.
* `Skein.SurfaceDiagram.lt_of_preservesAt_chart`: oriented coordinates are increasing along the
  boundary.
* `Skein.SurfaceDiagram.lt_and_notMem_of_chart`, `Skein.SurfaceDiagram.exists_chart_of_lt`: the
  order of two boundary points in oriented coordinates, with a segment between them that avoids
  a set of marked points, is the order of their second coordinates.
* `Skein.SurfaceDiagram.isotopy_apply_side`: an isotopy fixing a boundary point keeps every
  boundary point on its side of that point.
* `Skein.SurfaceDiagram.inter_nonempty_of_isotopicB`: isotopic copies of two parabola arcs
  around a marked point meet if their ends alternate.
* `Skein.SurfaceDiagram.flipChart`: the reflection of the half-plane, coordinates that reverse
  the orientation.
* `Skein.SurfaceDiagram.Parabolas.midArc`, `nextArc`, `farArc`: three parabola arcs on the
  half-plane marked at `(0, 1/2)`.
* `Skein.SurfaceDiagram.Parabolas.scale`, `scaled`, `isotopic_scaled`: the isotopy by
  homotheties about the marked point, and the image of a diagram under it.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Skein.SurfaceDiagram

/-- The orientation of the closed half-plane given by the standard basis of the plane. -/
abbrev halfPlaneOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2) ((Manifold.Orientation.euclidean 2).toFun 0)

/-- The determinant of a linear map of the plane, from the images of the coordinate vectors. -/
theorem det_plane (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det A = A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix Manifold.BoundaryDirection.stdPlane A, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Manifold.BoundaryDirection.stdPlane]

/-- A map of the half-plane that preserves its orientation at a point has there, in the
coordinates of the plane, a derivative within the half-plane with positive determinant. -/
theorem exists_hasFDerivWithinAt_of_preservesAt {e : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {x : EuclideanHalfSpace 2}
    (h : halfPlaneOrientation.PreservesAt halfPlaneOrientation e x) :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => ((e
          ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) A (range (𝓡∂ 2)) x.1 ∧
      0 < A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
        A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
  obtain ⟨A, hA, hor⟩ := h
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hA' : ∀ v : EuclideanSpace ℝ (Fin 2), A' v = (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x : EuclideanSpace ℝ
      (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v := hA
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x := by
    by_contra hnd
    have h0 : mfderiv (𝓡∂ 2) (𝓡∂ 2) e x = 0 := mfderiv_zero_of_not_mdifferentiableAt hnd
    have h1 : A' (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [hA', h0]
      rfl
    have h2 := A'.map_eq_zero_iff.1 h1
    have h3 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := by rw [h2]
    simp at h3
  refine ⟨mfderiv (𝓡∂ 2) (𝓡∂ 2) e x, hd.hasMFDerivAt.2, ?_⟩
  have h1 := Manifold.Orientation.reindex_finCongr_self (V := (EuclideanSpace ℝ
      (Fin 2))) A.finrank_eq
    (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A'
        ((Manifold.Orientation.euclidean 2).toFun 0))
  have h2 : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A'
      ((Manifold.Orientation.euclidean 2).toFun 0) = (Manifold.Orientation.euclidean 2).toFun 0 :=
    h1.symm.trans hor
  have h3 := (_root_.Orientation.map_eq_iff_det_pos _ A' (by simp)).1 h2
  rw [det_plane] at h3
  have key : 0 < A' (EuclideanSpace.single 0 1) 0 * A' (EuclideanSpace.single 1 1) 1 -
      A' (EuclideanSpace.single 1 1) 0 * A' (EuclideanSpace.single 0 1) 1 := h3
  rw [hA', hA'] at key
  exact key


open Parabolas in
/-- The boundary point `(0, t)` of the half-plane depends continuously on `t`. -/
theorem continuous_pt_zero : Continuous fun t : ℝ => pt 0 t le_rfl := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id

open Parabolas in
/-- **The boundary runs the same way in all oriented coordinates.**  Orientation preserving local
coordinates of the half-plane `x₀ ≥ 0`, with values in the half-plane, are increasing along the
boundary: if they send the boundary points `p` and `q` to `(0, b)` and `(0, a)` with `a < b`,
and the segment between these lies in their image, then `q` lies below `p`. -/
theorem lt_of_preservesAt_chart (e : OpenPartialHomeomorph (EuclideanHalfSpace 2)
    (EuclideanHalfSpace 2))
    (ho : ∀ x ∈ e.source, halfPlaneOrientation.PreservesAt halfPlaneOrientation e x)
    {p q : EuclideanHalfSpace 2} (hp : p ∈ e.source) (hq : q ∈ e.source) (hp0 : (e p).1 0 = 0)
    (hq0 : (e q).1 0 = 0) (hlt : (e q).1 1 < (e p).1 1)
    (hseg : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → (e q).1 1 ≤ z.1 1 → z.1 1 ≤ (e p).1 1 → z ∈
        e.target) :
    q.1 1 < p.1 1 := by
  set a := (e q).1 1 with ha
  set b := (e p).1 1 with hb
  -- the boundary segment read backwards through the coordinates
  have hmem : ∀ t ∈ Icc a b, pt 0 t le_rfl ∈ e.target := fun t ht =>
    hseg _ rfl ht.1 ht.2
  have hγs : ∀ t ∈ Icc a b, e.symm (pt 0 t le_rfl) ∈ e.source := fun t ht =>
    e.map_target (hmem t ht)
  have hγe : ∀ t ∈ Icc a b, e (e.symm (pt 0 t le_rfl)) = pt 0 t le_rfl := fun t ht =>
    e.right_inv (hmem t ht)
  have hγ0 : ∀ t ∈ Icc a b, (e.symm (pt 0 t le_rfl)).1 0 = 0 := fun t ht => by
    rw [← isBoundaryPoint_halfSpace_iff,
      Brouwer.isBoundaryPoint_halfSpace_iff e (hγs t ht), hγe t ht]
    rfl
  have hγa : e.symm (pt 0 a le_rfl) = q := by
    rw [← eq_pt (e q) le_rfl hq0 rfl, e.left_inv hq]
  have hγb : e.symm (pt 0 b le_rfl) = p := by
    rw [← eq_pt (e p) le_rfl hp0 rfl, e.left_inv hp]
  set φ : ℝ → ℝ := fun t => (e.symm (pt 0 t le_rfl)).1 1 with hφ
  have hφc : ContinuousOn φ (Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => e.symm (pt 0 t le_rfl)) (Icc a b) :=
      e.continuousOn_symm.comp continuous_pt_zero.continuousOn hmem
    exact (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ
        (Fin 2) →L[ℝ] ℝ).continuous).comp continuous_subtype_val).comp_continuousOn h1
  have hφi : InjOn φ (Icc a b) := by
    intro t ht t' ht' h
    have h1 : e.symm (pt 0 t le_rfl) = e.symm (pt 0 t' le_rfl) := by
      rw [eq_pt (e.symm (pt 0 t le_rfl)) le_rfl (hγ0 t ht) rfl,
        eq_pt (e.symm (pt 0 t' le_rfl)) le_rfl (hγ0 t' ht') rfl]
      exact congrArg (fun u => pt 0 u le_rfl) h
    have h2 : pt 0 t le_rfl = pt 0 t' le_rfl := by
      rw [← hγe t ht, ← hγe t' ht', h1]
    simpa using congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h2
  have hqa : φ a = q.1 1 := by rw [hφ]; simp only; rw [hγa]
  have hpb : φ b = p.1 1 := by rw [hφ]; simp only; rw [hγb]
  rw [← hqa, ← hpb]
  rcases hφc.strictMonoOn_of_injOn_Icc' hlt.le hφi with hmono | hanti
  · exact hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  · exfalso
    have hab : a < b := hlt
    set t₀ : ℝ := (a + b) / 2 with ht₀
    have ht₀m : t₀ ∈ Icc a b := ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩
    set x₀ : EuclideanHalfSpace 2 := e.symm (pt 0 t₀ le_rfl) with hx₀
    set u₀ : ℝ := φ t₀ with hu₀
    have hx₀0 : x₀.1 0 = 0 := hγ0 t₀ ht₀m
    have hx₀1 : x₀.1 1 = u₀ := rfl
    have hex₀ : e x₀ = pt 0 t₀ le_rfl := hγe t₀ ht₀m
    obtain ⟨A, hA, hdet⟩ := exists_hasFDerivWithinAt_of_preservesAt (ho x₀ (hγs t₀ ht₀m))
    have hrange : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → y ∈ range (𝓡∂ 2) := fun y hy => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hy
    have hsymm : ∀ z : EuclideanHalfSpace 2, (𝓡∂ 2).symm z.1 = z := fun z => (𝓡∂ 2).left_inv z
    -- along the boundary
    have hφb : φ b < u₀ := hanti ht₀m (right_mem_Icc.2 hab.le) (by rw [ht₀]; linarith)
    have hφa : u₀ < φ a := hanti (left_mem_Icc.2 hab.le) ht₀m (by rw [ht₀]; linarith)
    have hivt : ∀ u ∈ Icc (φ b) (φ a), ∃ t ∈ Icc a b, φ t = u := fun u hu =>
      intermediate_value_Icc' hab.le hφc hu
    set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => x₀.1 + s • (EuclideanSpace.single (1 : Fin 2)
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      with hc
    have hc0 : ∀ s, c s 0 = 0 := fun s => by simp [hc, hx₀0]
    have hc1 : ∀ s, c s 1 = u₀ + s := fun s => by simp [hc, hx₀1]
    have hcpt : ∀ s, (𝓡∂ 2).symm (c s) = pt 0 (u₀ + s) le_rfl := fun s => by
      have h1 : c s = (pt 0 (u₀ + s) le_rfl).1 := by
        ext i
        fin_cases i
        · exact hc0 s
        · exact hc1 s
      rw [h1, hsymm]
    have hcd : HasDerivAt c (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0
        := by
      have h1 : HasDerivAt c ((1 : ℝ) • (EuclideanSpace.single (1 : Fin 2)
          (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).const_add x₀.1
      rw [one_smul] at h1
      exact h1
    have hgc : HasDerivAt ((fun y : EuclideanSpace ℝ (Fin 2) => ((e
        ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) ∘ c)
        (A (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 :=
      hA.comp_hasDerivAt_of_eq 0 hcd (Filter.Eventually.of_forall fun s =>
        hrange _ (hc0 s).ge) (by simp [hc])
    -- the value of the coordinates along the boundary
    have hval : ∀ s, u₀ + s ∈ Icc (φ b) (φ a) → ∃ t ∈ Icc a b, φ t = u₀ + s ∧
        ((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) ∘
            c) s = (pt 0 t le_rfl).1 := by
      intro s hs
      obtain ⟨t, ht, hφt⟩ := hivt _ hs
      refine ⟨t, ht, hφt, ?_⟩
      have h1 : e.symm (pt 0 t le_rfl) = pt 0 (u₀ + s) le_rfl :=
        eq_pt _ le_rfl (hγ0 t ht) hφt
      show (e ((𝓡∂ 2).symm (c s))).1 = _
      rw [hcpt, ← h1, hγe t ht]
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u₀ + s ∈ Icc (φ b) (φ a) := by
      have h1 : Icc (φ b - u₀) (φ a - u₀) ∈ 𝓝 (0 : ℝ) :=
        Icc_mem_nhds (by linarith) (by linarith)
      filter_upwards [h1] with s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h10 : A (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      have h1 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ
          (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) hgc
      have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (0 : ℝ) := hasDerivAt_const _ _
      refine h1.unique (h2.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with s hs
      obtain ⟨t, -, -, ht⟩ := hval s hs
      show (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
          (Fin 2))) ∘ c) s) 0 = 0
      rw [ht]
      rfl
    have h11 : A (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0 := by
      have h1 := ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ
          (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) hgc
      refine le_of_tendsto h1.tendsto_slope_zero_right ?_
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
      have hs0' : (0 : ℝ) < s := hs0
      obtain ⟨t, ht, hφt, hts⟩ := hval s hs
      have hv0 : ((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
          (Fin 2))) ∘ c) 0 = (pt 0 t₀ le_rfl).1 := by
        show (e ((𝓡∂ 2).symm (c 0))).1 = _
        rw [hcpt, ← hex₀]
        congr 2
        exact (eq_pt x₀ le_rfl hx₀0 (by rw [hx₀1]; ring)).symm
      have htlt : t < t₀ := by
        by_contra hge
        have h3 := hanti.antitoneOn ht₀m ht (not_lt.1 hge)
        rw [hφt] at h3
        linarith
      show s⁻¹ • ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) ∘
            c) (0 + s)) -
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) ∘
            c) 0)) ≤ 0
      rw [zero_add, hts, hv0]
      have h4 : (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (pt 0 t le_rfl).1 -
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (pt 0 t₀ le_rfl).1 =
              t - t₀ := rfl
      rw [h4, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs0'.le) (by linarith)
    -- into the half-plane
    set c₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => x₀.1 + s • (EuclideanSpace.single (0 : Fin 2)
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      with hc₀
    have hc₀d : HasDerivWithinAt c₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ
        (Fin 2)) (Ici 0) 0 := by
      have h1 : HasDerivAt c₀ ((1 : ℝ) • (EuclideanSpace.single (0 : Fin 2)
          (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).const_add x₀.1
      rw [one_smul] at h1
      exact h1.hasDerivWithinAt
    have hgc₀ : HasDerivWithinAt ((fun y : EuclideanSpace ℝ (Fin 2) => ((e
        ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ (Fin 2))) ∘ c₀)
        (A (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) (Ici 0) 0 :=
      hA.comp_hasDerivWithinAt_of_eq 0 hc₀d (fun s hs => hrange _ (by
        have hs' : (0 : ℝ) ≤ s := hs
        simp [hc₀, hx₀0, hs'])) (by simp [hc₀])
    have h00 : 0 ≤ A (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 := by
      have h1 := ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ
          (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivWithinAt
        (0 : ℝ) hgc₀
      have h2 := hasDerivWithinAt_iff_tendsto_slope.1 h1
      rw [Ici_sdiff_left] at h2
      refine ge_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      rw [slope_def_field]
      have hv0 : ((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
          (Fin 2))) ∘ c₀) 0 = (pt 0 t₀ le_rfl).1 := by
        show (e ((𝓡∂ 2).symm (c₀ 0))).1 = _
        have h3 : c₀ 0 = x₀.1 := by simp [hc₀]
        rw [h3, hsymm, hex₀]
      have h5 : (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
              (Fin 2))) ∘ c₀) 0) = 0 := by
        rw [hv0]
        rfl
      have h6 : 0 ≤ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
              (Fin 2))) ∘ c₀) s) :=
        (e ((𝓡∂ 2).symm (c₀ s))).2
      show 0 ≤ ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
              (Fin 2))) ∘ c₀) s) -
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (((fun y : EuclideanSpace ℝ (Fin 2) => ((e ((𝓡∂ 2).symm y)).1 : EuclideanSpace ℝ
              (Fin 2))) ∘ c₀) 0)) / (s - 0)
      rw [h5, sub_zero, sub_zero]
      exact div_nonneg h6 hs'.le
    rw [h10, zero_mul, sub_zero] at hdet
    nlinarith

open Parabolas in
/-- Local coordinates of the half-plane, with values in the half-plane, that send the points `p`
and `q` to the boundary and contain the boundary segment between their images: `p` and `q` lie
on the boundary, and every boundary point between them is the point with coordinates `(0, t)`
for some `t` between the second coordinates of the two images. -/
theorem exists_symm_pt_eq_of_chart (e : OpenPartialHomeomorph (EuclideanHalfSpace 2)
    (EuclideanHalfSpace 2))
    {p q : EuclideanHalfSpace 2} (hp : p ∈ e.source) (hq : q ∈ e.source) (hp0 : (e p).1 0 = 0)
    (hq0 : (e q).1 0 = 0) (hle : (e q).1 1 ≤ (e p).1 1)
    (hseg : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → (e q).1 1 ≤ z.1 1 → z.1 1 ≤ (e p).1 1 → z ∈
        e.target) :
    p.1 0 = 0 ∧ q.1 0 = 0 ∧ ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ uIcc (q.1 1) (p.1 1) →
      ∃ t ∈ Icc ((e q).1 1) ((e p).1 1), e.symm (pt 0 t le_rfl) = z := by
  set a := (e q).1 1 with ha
  set b := (e p).1 1 with hb
  have hmem : ∀ t ∈ Icc a b, pt 0 t le_rfl ∈ e.target := fun t ht =>
    hseg _ rfl ht.1 ht.2
  have hγs : ∀ t ∈ Icc a b, e.symm (pt 0 t le_rfl) ∈ e.source := fun t ht =>
    e.map_target (hmem t ht)
  have hγe : ∀ t ∈ Icc a b, e (e.symm (pt 0 t le_rfl)) = pt 0 t le_rfl := fun t ht =>
    e.right_inv (hmem t ht)
  have hγ0 : ∀ t ∈ Icc a b, (e.symm (pt 0 t le_rfl)).1 0 = 0 := fun t ht => by
    rw [← isBoundaryPoint_halfSpace_iff,
      Brouwer.isBoundaryPoint_halfSpace_iff e (hγs t ht), hγe t ht]
    rfl
  have hγa : e.symm (pt 0 a le_rfl) = q := by
    rw [← eq_pt (e q) le_rfl hq0 rfl, e.left_inv hq]
  have hγb : e.symm (pt 0 b le_rfl) = p := by
    rw [← eq_pt (e p) le_rfl hp0 rfl, e.left_inv hp]
  set φ : ℝ → ℝ := fun t => (e.symm (pt 0 t le_rfl)).1 1 with hφ
  have hφc : ContinuousOn φ (Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => e.symm (pt 0 t le_rfl)) (Icc a b) :=
      e.continuousOn_symm.comp continuous_pt_zero.continuousOn hmem
    exact (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).comp
      continuous_subtype_val).comp_continuousOn h1
  have hqa : φ a = q.1 1 := by rw [hφ]; simp only; rw [hγa]
  have hpb : φ b = p.1 1 := by rw [hφ]; simp only; rw [hγb]
  refine ⟨?_, ?_, fun z hz0 hz => ?_⟩
  · rw [← hγb]
    exact hγ0 b (right_mem_Icc.2 hle)
  · rw [← hγa]
    exact hγ0 a (left_mem_Icc.2 hle)
  · rw [← hqa, ← hpb] at hz
    have hφc' : ContinuousOn φ (uIcc a b) := by rwa [uIcc_of_le hle]
    obtain ⟨t, ht, hφt⟩ := intermediate_value_uIcc hφc' hz
    rw [uIcc_of_le hle] at ht
    refine ⟨t, ht, ?_⟩
    rw [eq_pt z le_rfl hz0 rfl]
    exact eq_pt _ le_rfl (hγ0 t ht) hφt

/-- The identity is a system of smooth local coordinates of the half-plane. -/
theorem isSmoothChart_refl : IsSmoothChart (𝓡∂ 2) (OpenPartialHomeomorph.refl
    (EuclideanHalfSpace 2)) :=
  ⟨contMDiffOn_id, contMDiffOn_id⟩

/-- The identity coordinates of the half-plane preserve its orientation. -/
theorem preservesAt_refl (x : EuclideanHalfSpace 2) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation (OpenPartialHomeomorph.refl
        (EuclideanHalfSpace 2)) x :=
  Manifold.Orientation.Preserves.id halfPlaneOrientation x

open Parabolas

/-- The second coordinate is continuous on the half-plane. -/
theorem continuous_halfPlane_apply (i : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ
      (Fin 2) →L[ℝ] ℝ).continuous).comp continuous_subtype_val

/-! ### Isotopies and the marked boundary points -/

/-- An isotopy of the half-plane that fixes the boundary point `b` keeps every boundary point on
the boundary and on its side of `b`. -/
theorem isotopy_apply_side
    (Φ : (ℝ × (EuclideanHalfSpace 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ ×
        (EuclideanHalfSpace 2)))
    (h1 : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) {b : EuclideanHalfSpace 2} (hb0 : b.1 0
        = 0)
    (hb : ∀ t, Φ (t, b) = (t, b)) {p : EuclideanHalfSpace 2} (hp : p.1 0 = 0) (t : ℝ) :
    (Φ (t, p)).2.1 0 = 0 ∧ (p.1 1 < b.1 1 → (Φ (t, p)).2.1 1 < b.1 1) ∧
      (b.1 1 < p.1 1 → b.1 1 < (Φ (t, p)).2.1 1) := by
  have hpb : (𝓡∂ 2).IsBoundaryPoint p := (isBoundaryPoint_halfSpace_iff p).2 hp
  have hbd : ∀ s, (Φ (s, p)).2.1 0 = 0 := fun s =>
    (isBoundaryPoint_halfSpace_iff _).1
      ((isBoundaryPoint_homeomorph_iff (timeMap Φ.toHomeomorph h1 s) p).2 hpb)
  have hne : p.1 1 ≠ b.1 1 → ∀ s, (Φ (s, p)).2.1 1 ≠ b.1 1 := fun hpne s hs => by
    have h2 : (Φ (s, p)).2 = b := by
      rw [eq_pt b le_rfl hb0 rfl]
      exact eq_pt _ le_rfl (hbd s) hs
    have h3 : Φ (s, p) = Φ (s, b) := by
      rw [hb s]
      exact Prod.ext (h1 _) h2
    have h4 : p = b := congrArg Prod.snd (Φ.injective h3)
    exact hpne (by rw [h4])
  have hf : Continuous fun s : ℝ => (Φ (s, p)).2.1 1 := by
    have h : Continuous fun s : ℝ => (Φ (s, p)).2 :=
      continuous_snd.comp (Φ.continuous.comp (Continuous.prodMk_left p))
    exact (continuous_halfPlane_apply 1).comp h
  have hf0 : (Φ (0, p)).2.1 1 = p.1 1 := by rw [h0]
  have hivt : ∀ u : ℝ, u ∈ uIcc ((Φ (0, p)).2.1 1) ((Φ (t, p)).2.1 1) →
      ∃ s, (Φ (s, p)).2.1 1 = u := fun u hu => by
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hf.continuousOn hu
    exact ⟨s, hs⟩
  refine ⟨hbd t, fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hge
    obtain ⟨s, hs⟩ := hivt (b.1 1) (by
      rw [hf0]
      exact ⟨by rw [min_eq_left (hlt.le.trans (not_lt.1 hge))]; exact hlt.le,
        le_max_of_le_right (not_lt.1 hge)⟩)
    exact hne hlt.ne s hs
  · by_contra hge
    obtain ⟨s, hs⟩ := hivt (b.1 1) (by
      rw [hf0]
      exact ⟨min_le_of_right_le (not_lt.1 hge), le_max_of_le_left hlt.le⟩)
    exact hne hlt.ne' s hs

/-! ### Interleaved arcs meet -/

/-- The parabola arc is connected. -/
theorem isPreconnected_arc (c : ℝ) : IsPreconnected (arc c) := by
  set γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨!₂[max 0 (1 - (t - c) ^ 2), t], le_max_left _ _⟩
      with hγ
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.max (by fun_prop)
    · exact continuous_id
  have harc : arc c = γ '' Icc (c - 1) (c + 1) := by
    ext x
    constructor
    · intro hx
      have hx' : x.1 0 = 1 - (x.1 1 - c) ^ 2 := hx
      have hx0 : (0 : ℝ) ≤ x.1 0 := x.2
      refine ⟨x.1 1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · show max 0 (1 - (x.1 1 - c) ^ 2) = x.1 0
        rw [← hx', max_eq_right hx0]
      · rfl
    · rintro ⟨t, ht, rfl⟩
      show max 0 (1 - (t - c) ^ 2) = 1 - (t - c) ^ 2
      exact max_eq_right (by nlinarith [ht.1, ht.2])
  rw [harc]
  exact isPreconnected_Icc.image γ hγc.continuousOn

/-- **Interleaved arcs meet.**  Let `ψ` be a homeomorphism of the half-plane and let the images
of the ends of the parabola arc `x₀ = 1 - (x₁ - c)²` be the boundary points `(0, m₁)` and
`(0, m₂)`.  A connected set that contains boundary points `(0, d₁)` and `(0, d₂)` with
`m₁ < d₁ < m₂ < d₂` meets the image of the arc. -/
theorem inter_image_arc_nonempty (ψ : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2)
    {c m₁ m₂ d₁ d₂ : ℝ}
    (h₁ : ψ (pt 0 (c + -1) le_rfl) = pt 0 m₁ le_rfl) (h₂ : ψ (pt 0 (c + 1) le_rfl) = pt 0 m₂ le_rfl)
    {K : Set (EuclideanHalfSpace 2)} (hK : IsPreconnected K) (hd₁ : pt 0 d₁ le_rfl ∈ K)
        (hd₂ : pt 0 d₂ le_rfl ∈ K)
    (h12 : m₁ < d₁) (h23 : d₁ < m₂) (h34 : m₂ < d₂) : (K ∩ ψ '' arc c).Nonempty := by
  have hbd : ∀ t : ℝ, (ψ (pt 0 t le_rfl)).1 0 = 0 := fun t =>
    (isBoundaryPoint_halfSpace_iff _).1
      ((isBoundaryPoint_homeomorph_iff ψ _).2 ((isBoundaryPoint_halfSpace_iff _).2 rfl))
  have hbd' : ∀ t : ℝ, (ψ.symm (pt 0 t le_rfl)).1 0 = 0 := fun t =>
    (isBoundaryPoint_halfSpace_iff _).1
      ((isBoundaryPoint_homeomorph_iff ψ.symm _).2 ((isBoundaryPoint_halfSpace_iff _).2 rfl))
  set θ : ℝ → ℝ := fun t => (ψ (pt 0 t le_rfl)).1 1 with hθ
  have hψθ : ∀ t : ℝ, ψ (pt 0 t le_rfl) = pt 0 (θ t) le_rfl := fun t =>
    eq_pt _ le_rfl (hbd t) rfl
  have hθc : Continuous θ :=
    (continuous_halfPlane_apply 1).comp (ψ.continuous.comp continuous_pt_zero)
  have hθi : Function.Injective θ := fun t t' h => by
    have h1 : ψ (pt 0 t le_rfl) = ψ (pt 0 t' le_rfl) := by
      rw [hψθ, hψθ]
      exact congrArg (fun u => pt 0 u le_rfl) h
    simpa using congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) (ψ.injective h1)
  have hθ₁ : θ (c + -1) = m₁ := by
    show (ψ (pt 0 (c + -1) le_rfl)).1 1 = m₁
    rw [h₁]
    rfl
  have hθ₂ : θ (c + 1) = m₂ := by
    show (ψ (pt 0 (c + 1) le_rfl)).1 1 = m₂
    rw [h₂]
    rfl
  have hmono : StrictMono θ := by
    rcases hθc.strictMono_of_inj hθi with h | h
    · exact h
    · exfalso
      have h3 : θ (c + 1) < θ (c + -1) := h (by linarith)
      rw [hθ₁, hθ₂] at h3
      linarith
  -- the points of the boundary that `ψ` sends to `(0, d₁)` and `(0, d₂)`
  have hpre : ∀ d : ℝ, θ ((ψ.symm (pt 0 d le_rfl)).1 1) = d := fun d => by
    have h1 : ψ.symm (pt 0 d le_rfl) = pt 0 ((ψ.symm (pt 0 d le_rfl)).1 1) le_rfl :=
      eq_pt _ le_rfl (hbd' d) rfl
    show (ψ (pt 0 ((ψ.symm (pt 0 d le_rfl)).1 1) le_rfl)).1 1 = d
    rw [← h1, ψ.apply_symm_apply]
    rfl
  set s₁ : ℝ := (ψ.symm (pt 0 d₁ le_rfl)).1 1 with hs₁
  set s₂ : ℝ := (ψ.symm (pt 0 d₂ le_rfl)).1 1 with hs₂
  have hs₁a : c + -1 < s₁ := hmono.lt_iff_lt.1 (by rw [hθ₁, hpre]; exact h12)
  have hs₁b : s₁ < c + 1 := hmono.lt_iff_lt.1 (by rw [hθ₂, hpre]; exact h23)
  have hs₂a : c + 1 < s₂ := hmono.lt_iff_lt.1 (by rw [hθ₂, hpre]; exact h34)
  set g : EuclideanHalfSpace 2 → ℝ := fun x => (ψ.symm x).1 0 - 1 + ((ψ.symm x).1 1 - c) ^ 2 with hg
  have hgc : Continuous g :=
    (((continuous_halfPlane_apply 0).comp ψ.symm.continuous).sub continuous_const).add
      ((((continuous_halfPlane_apply 1).comp ψ.symm.continuous).sub continuous_const).pow 2)
  have hg₁ : g (pt 0 d₁ le_rfl) ≤ 0 := by
    show (ψ.symm (pt 0 d₁ le_rfl)).1 0 - 1 + (s₁ - c) ^ 2 ≤ 0
    rw [hbd']
    nlinarith
  have hg₂ : 0 ≤ g (pt 0 d₂ le_rfl) := by
    show 0 ≤ (ψ.symm (pt 0 d₂ le_rfl)).1 0 - 1 + (s₂ - c) ^ 2
    rw [hbd']
    nlinarith
  obtain ⟨x, hxK, hx⟩ := hK.intermediate_value hd₁ hd₂ hgc.continuousOn ⟨hg₁, hg₂⟩
  refine ⟨x, hxK, ψ.symm x, ?_, ψ.apply_symm_apply x⟩
  show (ψ.symm x).1 0 = 1 - ((ψ.symm x).1 1 - c) ^ 2
  have hx' : (ψ.symm x).1 0 - 1 + ((ψ.symm x).1 1 - c) ^ 2 = 0 := hx
  linarith

/-! ### Intervals of the boundary between marked points -/

/-- Two boundary points of the half-plane lie on one interval of the boundary without marked
points if no boundary point between them is marked. -/
theorem mem_connectedComponentIn_boundary_diff {B : Set (EuclideanHalfSpace 2)}
    {p q : EuclideanHalfSpace 2} (hp : p.1 0 = 0)
    (hq : q.1 0 = 0) (h : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ uIcc (p.1 1) (q.1 1) →
        z ∉ B) :
    q ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B) p := by
  set S : Set (EuclideanHalfSpace 2) := (fun t : ℝ => pt 0 t le_rfl) '' uIcc (p.1 1) (q.1 1) with hS
  have hSc : IsPreconnected S := isPreconnected_uIcc.image _ continuous_pt_zero.continuousOn
  have hpS : p ∈ S := ⟨p.1 1, left_mem_uIcc, (eq_pt p le_rfl hp rfl).symm⟩
  have hqS : q ∈ S := ⟨q.1 1, right_mem_uIcc, (eq_pt q le_rfl hq rfl).symm⟩
  have hsub : S ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(isBoundaryPoint_halfSpace_iff _).2 rfl, h _ rfl ht⟩
  exact hSc.subset_connectedComponentIn hpS hsub hqS

/-- Two points on one interval of the boundary of the half-plane without marked points are
boundary points, and no boundary point between them is marked. -/
theorem notMem_of_mem_connectedComponentIn_boundary_diff {B : Set (EuclideanHalfSpace 2)}
    {p q : EuclideanHalfSpace 2}
    (h : q ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B) p) :
    p.1 0 = 0 ∧ q.1 0 = 0 ∧ ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ uIcc (p.1 1) (q.1 1) →
        z ∉ B := by
  have hpm : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B := by
    by_contra hp
    rw [connectedComponentIn_eq_empty hp] at h
    exact h
  have hCsub : connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B) p ⊆ (𝓡∂ 2).boundary
      (EuclideanHalfSpace 2) \ B :=
    connectedComponentIn_subset _ _
  have himg : IsPreconnected ((fun x : EuclideanHalfSpace 2 => x.1 1) ''
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2) \ B) p) :=
    isPreconnected_connectedComponentIn.image _ (continuous_halfPlane_apply 1).continuousOn
  refine ⟨(isBoundaryPoint_halfSpace_iff p).1 hpm.1,
    (isBoundaryPoint_halfSpace_iff q).1 (hCsub h).1, fun z hz0 hz => ?_⟩
  obtain ⟨w, hwC, hw⟩ := himg.ordConnected.uIcc_subset
    ⟨p, mem_connectedComponentIn hpm, rfl⟩ ⟨q, h, rfl⟩ hz
  have hw0 : w.1 0 = 0 := (isBoundaryPoint_halfSpace_iff w).1 (hCsub hwC).1
  have hwz : w = z := by
    rw [eq_pt z le_rfl hz0 rfl]
    exact eq_pt w le_rfl hw0 hw
  rw [← hwz]
  exact (hCsub hwC).2

/-! ### The order of boundary points in oriented coordinates -/

/-- **Later is lower.**  If oriented smooth coordinates of the half-plane send `p` and `q` to
the boundary, `q` below `p`, and the boundary segment between the images lies in their image and
comes from no point of `B`, then `p` and `q` are boundary points, `q` lies below `p`, and no
boundary point between them is in `B`. -/
theorem lt_and_notMem_of_chart {B : Set (EuclideanHalfSpace 2)} {p q : EuclideanHalfSpace 2}
    (h : ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2), IsSmoothChart
        (𝓡∂ 2) e ∧
      (∀ x ∈ e.source, halfPlaneOrientation.PreservesAt halfPlaneOrientation e x) ∧
      p ∈ e.source ∧ q ∈ e.source ∧ (e p).1 0 = 0 ∧ (e q).1 0 = 0 ∧ (e q).1 1 < (e p).1 1 ∧
      ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Icc ((e q).1 1) ((e p).1 1) → z ∈ e.target ∧
          e.symm z ∉ B) :
    p.1 0 = 0 ∧ q.1 0 = 0 ∧ q.1 1 < p.1 1 ∧
      ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Icc (q.1 1) (p.1 1) → z ∉ B := by
  obtain ⟨e, -, ho, hp, hq, hp0, hq0, hlt, hseg⟩ := h
  have hseg' : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → (e q).1 1 ≤ z.1 1 → z.1 1 ≤ (e p).1 1 → z ∈
      e.target :=
    fun z hz h1 h2 => (hseg z hz ⟨h1, h2⟩).1
  have hlt' : q.1 1 < p.1 1 := lt_of_preservesAt_chart e ho hp hq hp0 hq0 hlt hseg'
  obtain ⟨hp0', hq0', hz⟩ := exists_symm_pt_eq_of_chart e hp hq hp0 hq0 hlt.le hseg'
  refine ⟨hp0', hq0', hlt', fun z hz0 hzI => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hz z hz0 (by rwa [uIcc_of_le hlt'.le])
  exact (hseg (pt 0 t le_rfl) rfl ht).2

/-- Conversely, the identity coordinates of the half-plane show that a boundary point `q` below
a boundary point `p`, with no point of `B` on the boundary between them, comes later. -/
theorem exists_chart_of_lt {B : Set (EuclideanHalfSpace 2)} {p q : EuclideanHalfSpace 2} (hp : p.1 0
    = 0) (hq : q.1 0 = 0)
    (hlt : q.1 1 < p.1 1) (hB : ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Icc (q.1 1) (p.1 1)
        → z ∉ B) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2), IsSmoothChart
        (𝓡∂ 2) e ∧
      (∀ x ∈ e.source, halfPlaneOrientation.PreservesAt halfPlaneOrientation e x) ∧
      p ∈ e.source ∧ q ∈ e.source ∧ (e p).1 0 = 0 ∧ (e q).1 0 = 0 ∧ (e q).1 1 < (e p).1 1 ∧
      ∀ z : EuclideanHalfSpace 2, z.1 0 = 0 → z.1 1 ∈ Icc ((e q).1 1) ((e p).1 1) → z ∈ e.target ∧
          e.symm z ∉ B :=
  ⟨OpenPartialHomeomorph.refl (EuclideanHalfSpace 2), isSmoothChart_refl,
      fun x _ => preservesAt_refl x, mem_univ p,
    mem_univ q, hp, hq, hlt, fun z hz0 hz => ⟨mem_univ z, hB z hz0 hz⟩⟩

/-! ### Isotopic copies of the parabola arcs -/

/-- An isotopic copy of a parabola arc whose ends lie on either side of a marked boundary point
`b` is the image of the arc under a homeomorphism of the half-plane, and the images of the two
ends are boundary points on the same sides of `b`. -/
theorem exists_homeomorph_of_isotopicB {B : Set (EuclideanHalfSpace 2)} {D D' : SurfaceDiagram B}
    (h : D.IsotopicB D') {c : ℝ} (hD : D.carrier = arc c) {b : EuclideanHalfSpace 2} (hb : b ∈ B)
    (hb0 : b.1 0 = 0) (h₁ : c + -1 < b.1 1) (h₂ : b.1 1 < c + 1) :
    ∃ (ψ : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2) (s₁ s₂ : ℝ), D'.carrier = ψ '' arc c ∧
      ψ (pt 0 (c + -1) le_rfl) = pt 0 s₁ le_rfl ∧ ψ (pt 0 (c + 1) le_rfl) = pt 0 s₂ le_rfl ∧
      s₁ < b.1 1 ∧ b.1 1 < s₂ := by
  obtain ⟨Φ, h1, h0, hB, him, -⟩ := h
  obtain ⟨ha0, ha, -⟩ := isotopy_apply_side Φ h1 h0 hb0 (fun t => hB t b hb)
    (p := pt 0 (c + -1) le_rfl) rfl 1
  obtain ⟨hc0, -, hc⟩ := isotopy_apply_side Φ h1 h0 hb0 (fun t => hB t b hb)
    (p := pt 0 (c + 1) le_rfl) rfl 1
  refine ⟨timeMap Φ.toHomeomorph h1 1, _, _, ?_, eq_pt _ le_rfl ha0 rfl, eq_pt _ le_rfl hc0 rfl,
    ha h₁, hc h₂⟩
  rw [← him, hD]
  rfl

/-- **Isotopic copies of interleaved arcs meet.**  Let `D` and `M` be parabola arcs whose ends
lie on either side of a marked boundary point `b`, and let `D'` and `M'` be isotopic copies.  If
every end of `M'` lies below every end of `D'` on the same side of `b`, then `D'` and `M'`
meet. -/
theorem inter_nonempty_of_isotopicB {B : Set (EuclideanHalfSpace 2)} {D D' M M' : SurfaceDiagram B}
    (hD : D.IsotopicB D') (hM : M.IsotopicB M') {c c' : ℝ} (hDc : D.carrier = arc c)
    (hMc : M.carrier = arc c') {b : EuclideanHalfSpace 2} (hb : b ∈ B) (hb0 : b.1 0 = 0)
    (h₁ : c + -1 < b.1 1) (h₂ : b.1 1 < c + 1) (h₁' : c' + -1 < b.1 1) (h₂' : b.1 1 < c' + 1)
    (hord : ∀ d m : ℝ, pt 0 d le_rfl ∈ D'.carrier → pt 0 m le_rfl ∈ M'.carrier →
      (d < b.1 1 ↔ m < b.1 1) → m < d) :
    (D'.carrier ∩ M'.carrier).Nonempty := by
  obtain ⟨φ, d₁, d₂, hD', hφ₁, hφ₂, hd₁, hd₂⟩ :=
    exists_homeomorph_of_isotopicB hD hDc hb hb0 h₁ h₂
  obtain ⟨ψ, m₁, m₂, hM', hψ₁, hψ₂, hm₁, hm₂⟩ :=
    exists_homeomorph_of_isotopicB hM hMc hb hb0 h₁' h₂'
  have hmem : ∀ σ : ℝ, σ ^ 2 = 1 → pt 0 (c + σ) le_rfl ∈ arc c := fun σ hσ => by
    show (0 : ℝ) = 1 - (c + σ - c) ^ 2
    rw [add_sub_cancel_left, hσ, sub_self]
  have hmem' : ∀ σ : ℝ, σ ^ 2 = 1 → pt 0 (c' + σ) le_rfl ∈ arc c' := fun σ hσ => by
    show (0 : ℝ) = 1 - (c' + σ - c') ^ 2
    rw [add_sub_cancel_left, hσ, sub_self]
  have hd₁D : pt 0 d₁ le_rfl ∈ D'.carrier := by
    rw [hD', ← hφ₁]
    exact mem_image_of_mem _ (hmem (-1) (by norm_num))
  have hd₂D : pt 0 d₂ le_rfl ∈ D'.carrier := by
    rw [hD', ← hφ₂]
    exact mem_image_of_mem _ (hmem 1 (by norm_num))
  have hm₁M : pt 0 m₁ le_rfl ∈ M'.carrier := by
    rw [hM', ← hψ₁]
    exact mem_image_of_mem _ (hmem' (-1) (by norm_num))
  have hm₂M : pt 0 m₂ le_rfl ∈ M'.carrier := by
    rw [hM', ← hψ₂]
    exact mem_image_of_mem _ (hmem' 1 (by norm_num))
  have h12 : m₁ < d₁ := hord d₁ m₁ hd₁D hm₁M ⟨fun _ => hm₁, fun _ => hd₁⟩
  have h34 : m₂ < d₂ := hord d₂ m₂ hd₂D hm₂M
    ⟨fun h => absurd h (not_lt.2 hd₂.le), fun h => absurd h (not_lt.2 hm₂.le)⟩
  have hK : IsPreconnected D'.carrier := by
    rw [hD']
    exact (isPreconnected_arc c).image _ φ.continuous.continuousOn
  rw [hM']
  exact inter_image_arc_nonempty ψ hψ₁ hψ₂ hK hd₁D hd₂D h12 (hd₁.trans hm₂) h34

/-! ### Parabola arcs on the half-plane marked at `(0, 1/2)` -/

/-- The empty link diagram on a marked surface. -/
def emptyDiagram {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) : SurfaceDiagram B :=
  ofArcs B ∅ isCompact_empty fun _ h => absurd h (notMem_empty _)

/-- The empty link diagram has no curves. -/
@[simp]
theorem emptyDiagram_carrier {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) :
    (emptyDiagram B).carrier = ∅ :=
  rfl

namespace Parabolas

/-- The marked point `(0, 1/2)` on the boundary of the half-plane. -/
def b₁ : EuclideanHalfSpace 2 := pt 0 (1 / 2) le_rfl

/-- The set of marked points: the single boundary point `(0, 1/2)`. -/
def B₁ : Set (EuclideanHalfSpace 2) := {b₁}

/-- The marked point `(0, 1/2)` is not on the parabola arc `x₀ = 1 - (x₁ - c)²` unless
`(1/2 - c)² = 1`. -/
theorem b₁_notMem_arc {c : ℝ} (hc : (1 / 2 - c) ^ 2 ≠ 1) : b₁ ∉ arc c := by
  intro h
  have h' : (0 : ℝ) = 1 - (1 / 2 - c) ^ 2 := h
  exact hc (by linarith)

/-- The parabola arc `x₀ = 1 - (x₁ - c)²` as a link diagram on the half-plane marked at
`(0, 1/2)`, when the marked point is not an end of the arc. -/
def arcDiagram (c : ℝ) (hc : (1 / 2 - c) ^ 2 ≠ 1) : SurfaceDiagram B₁ where
  carrier := arc c
  mark p := ((fun _ => False : EuclideanHalfSpace 2 → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier := isCompact_arc c
  local_model _ hp := (isArcAt_or_isEndAt_arc hp).elim Or.inl fun h => Or.inr (Or.inr h)
  mark_eq _ _ := rfl
  end_mem p hp hb := by
    refine ⟨fun h => ?_, b₁, rfl, mem_connectedComponentIn_boundary_halfSpace hb
      ((isBoundaryPoint_halfSpace_iff b₁).2 rfl)⟩
    have h' : p = b₁ := h
    rw [h'] at hp
    exact b₁_notMem_arc hc hp

/-- The parabola arc `x₀ = 1 - x₁²` on the half-plane marked at `(0, 1/2)`: its ends `(0, -1)`
and `(0, 1)` lie on either side of the marked point. -/
def midArc : SurfaceDiagram B₁ := arcDiagram 0 (by norm_num)

/-- The parabola arc `x₀ = 1 - (x₁ - 1)²` on the half-plane marked at `(0, 1/2)`: its ends
`(0, 0)` and `(0, 2)` lie on either side of the marked point, and it crosses the arc
`x₀ = 1 - x₁²` once. -/
def nextArc : SurfaceDiagram B₁ := arcDiagram 1 (by norm_num)

/-- The parabola arc `x₀ = 1 - (x₁ - 3)²` on the half-plane marked at `(0, 1/2)`: its ends
`(0, 2)` and `(0, 4)` lie beyond the marked point, and it does not meet the arc
`x₀ = 1 - x₁²`. -/
def farArc : SurfaceDiagram B₁ := arcDiagram 3 (by norm_num)

/-- The curve of the first arc. -/
@[simp] theorem midArc_carrier : midArc.carrier = arc 0 := rfl

/-- The curve of the second arc. -/
@[simp] theorem nextArc_carrier : nextArc.carrier = arc 1 := rfl

/-- The curve of the third arc. -/
@[simp] theorem farArc_carrier : farArc.carrier = arc 3 := rfl

/-- The parabola arcs `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 1)²` meet exactly in the point
`(3/4, 1/2)`. -/
theorem arc_one_inter_arc_zero : arc 1 ∩ arc 0 = {c₀} := by
  ext x
  constructor
  · rintro ⟨h1, h0⟩
    exact eq_c₀_of_mem_arc h0 h1
  · rintro rfl
    exact ⟨c₀_mem_arc_one, c₀_mem_arc_zero⟩

/-- The parabola arcs `x₀ = 1 - x₁²` and `x₀ = 1 - (x₁ - 3)²` do not meet. -/
theorem arc_three_inter_arc_zero : arc 3 ∩ arc 0 = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro h3 h0
  have h3' : x.1 0 = 1 - (x.1 1 - 3) ^ 2 := h3
  have h0' : x.1 0 = 1 - (x.1 1 - 0) ^ 2 := h0
  have hx : (0 : ℝ) ≤ x.1 0 := x.2
  nlinarith

end Parabolas

/-! ### The reflection of the half-plane -/

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the plane in the first coordinate axis. -/
def flipPlane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- The reflection keeps the first coordinate. -/
@[simp]
theorem flipPlane_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : flipPlane x 0 = x 0 := by
  simp [flipPlane]

/-- The reflection changes the sign of the second coordinate. -/
@[simp]
theorem flipPlane_apply_one (x : EuclideanSpace ℝ (Fin 2)) : flipPlane x 1 = -x 1 := by
  simp [flipPlane]

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the half-plane, as smooth coordinates of the whole
half-plane.  It reverses the orientation and the direction of the boundary. -/
def flipChart : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
  boundaryChart flipPlane.toHomeomorph.toOpenPartialHomeomorph fun y _ => flipPlane_apply_zero y

/-- The reflection is a system of smooth local coordinates of the half-plane. -/
theorem isSmoothChart_flipChart : IsSmoothChart (𝓡∂ 2) flipChart :=
  isSmoothChart_boundaryChart _ _ flipPlane.contDiff.contDiffOn flipPlane.symm.contDiff.contDiffOn

/-- The reflection is defined on the whole half-plane. -/
theorem mem_flipChart_source (x : EuclideanHalfSpace 2) : x ∈ flipChart.source :=
  mem_univ _

/-- The reflection is onto the half-plane. -/
theorem mem_flipChart_target (x : EuclideanHalfSpace 2) : x ∈ flipChart.target :=
  mem_univ _

/-- The reflection sends `(a, b)` to `(a, -b)`. -/
theorem flipChart_pt (a b : ℝ) (ha : 0 ≤ a) : flipChart (pt a b ha) = pt a (-b) ha := by
  have h := coe_boundaryChart_apply flipPlane.toHomeomorph.toOpenPartialHomeomorph
    (fun y _ => flipPlane_apply_zero y) (x := pt a b ha) (mem_univ _)
  refine eq_pt _ ha ?_ ?_
  · show (flipChart (pt a b ha)).1 0 = a
    rw [show (flipChart (pt a b ha)).1 = flipPlane (pt a b ha).1 from h, flipPlane_apply_zero]
    rfl
  · show (flipChart (pt a b ha)).1 1 = -b
    rw [show (flipChart (pt a b ha)).1 = flipPlane (pt a b ha).1 from h, flipPlane_apply_one]
    rfl

/-- The inverse of the reflection sends `(a, b)` to `(a, -b)`. -/
theorem flipChart_symm_pt (a b : ℝ) (ha : 0 ≤ a) : flipChart.symm (pt a b ha) = pt a (-b) ha := by
  have h := flipChart_pt a (-b) ha
  rw [neg_neg] at h
  rw [← h, flipChart.left_inv (mem_flipChart_source _)]

namespace Parabolas

/-! ### The homotheties about the marked point `(0, 1/2)` -/

/-- The map of `ℝ × EuclideanHalfSpace 2` that at time `t` is the homothety of the half-plane
with centre `(0, 1/2)` and ratio `exp (t a)`: the point `(x₀, x₁)` goes to
`(exp (t a) x₀, 1/2 + exp (t a) (x₁ - 1/2))`. -/
def scaleMap (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) : ℝ × EuclideanHalfSpace 2 :=
  (q.1, ⟨!₂[Real.exp (q.1 * a) * q.2.1 0, 1 / 2 + Real.exp (q.1 * a) * (q.2.1 1 - 1 / 2)],
    mul_nonneg (Real.exp_pos _).le q.2.2⟩)

/-- The homotheties about `(0, 1/2)` are smooth in time and position together. -/
theorem contMDiff_scaleMap (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (scaleMap a) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (q.1, (q.2.1 : EuclideanSpace ℝ (Fin 2)))) :=
    contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (!₂[Real.exp (r.1 * a) * r.2 0, 1 / 2 + Real.exp (r.1 * a) * (r.2 1 - 1 / 2)] :
        EuclideanSpace ℝ (Fin 2))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => Real.exp (r.1 * a) * r.2 0
      fun_prop
    · show ContDiff ℝ ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
        1 / 2 + Real.exp (r.1 * a) * (r.2 1 - 1 / 2)
      fun_prop
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 =>
        (!₂[Real.exp (q.1 * a) * q.2.1 0, 1 / 2 + Real.exp (q.1 * a) * (q.2.1 1 - 1 / 2)] :
          EuclideanSpace ℝ (Fin 2))) :=
    h2.contMDiff.comp h1
  have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × EuclideanHalfSpace 2 => (scaleMap a q).2) := by
    refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h3 fun q => ?_).congr
      fun q => ?_
    · exact ⟨(scaleMap a q).2, rfl⟩
    · exact ((𝓡∂ 2).left_inv (scaleMap a q).2).symm
  exact contMDiff_fst.prodMk h4

/-- The homothety of ratio `exp (t a)` followed by that of ratio `exp (-t a)` is the identity. -/
theorem scaleMap_neg_scaleMap (a : ℝ) (q : ℝ × EuclideanHalfSpace 2) :
    scaleMap (-a) (scaleMap a q) = q := by
  refine Prod.ext rfl (Subtype.ext ?_)
  have h : Real.exp (q.1 * -a) * Real.exp (q.1 * a) = 1 := by
    rw [← Real.exp_add]
    simp
  ext i
  fin_cases i
  · show Real.exp (q.1 * -a) * (Real.exp (q.1 * a) * q.2.1 0) = q.2.1 0
    linear_combination q.2.1 0 * h
  · show 1 / 2 + Real.exp (q.1 * -a) * (1 / 2 + Real.exp (q.1 * a) * (q.2.1 1 - 1 / 2) - 1 / 2) =
      q.2.1 1
    linear_combination (q.2.1 1 - 1 / 2) * h

/-- The isotopy of the closed half-plane by homotheties about the boundary point `(0, 1/2)`: the
diffeomorphism of `ℝ × EuclideanHalfSpace 2` that at time `t` sends `(x₀, x₁)` to
`(exp (t a) x₀, 1/2 + exp (t a) (x₁ - 1/2))`.  It fixes the point `(0, 1/2)` at all times. -/
def scale (a : ℝ) :
    (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
      (ℝ × EuclideanHalfSpace 2) where
  toFun := scaleMap a
  invFun := scaleMap (-a)
  left_inv := scaleMap_neg_scaleMap a
  right_inv q := by simpa using scaleMap_neg_scaleMap (-a) q
  contMDiff_toFun := contMDiff_scaleMap a
  contMDiff_invFun := contMDiff_scaleMap (-a)

/-- The isotopy by homotheties fixes the marked point `(0, 1/2)` at all times. -/
theorem scale_apply_b₁ (a t : ℝ) : scale a (t, b₁) = (t, b₁) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i
  fin_cases i
  · show Real.exp (t * a) * (0 : ℝ) = 0
    rw [mul_zero]
  · show 1 / 2 + Real.exp (t * a) * ((1 / 2 : ℝ) - 1 / 2) = 1 / 2
    rw [sub_self, mul_zero, add_zero]

/-- At time `0` the isotopy by homotheties is the identity. -/
theorem scale_apply_zero (a : ℝ) (p : EuclideanHalfSpace 2) : scale a (0, p) = (0, p) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  ext i
  fin_cases i
  · show Real.exp (0 * a) * p.1 0 = p.1 0
    rw [zero_mul, Real.exp_zero, one_mul]
  · show 1 / 2 + Real.exp (0 * a) * (p.1 1 - 1 / 2) = p.1 1
    rw [zero_mul, Real.exp_zero, one_mul]
    ring

/-- The homothety of the half-plane with centre `(0, 1/2)` and ratio `s > 0`, the time-one map
of the isotopy by homotheties. -/
def scaleBy (s : ℝ) : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
  timeDiffeo (scale (Real.log s)) (fun _ => rfl) 1

/-- The homothety fixes the marked point. -/
theorem scaleBy_apply_of_mem (s : ℝ) {b : EuclideanHalfSpace 2} (hb : b ∈ B₁) :
    scaleBy s b = b := by
  rw [mem_singleton_iff.1 hb]
  exact congrArg Prod.snd (scale_apply_b₁ (Real.log s) 1)

/-- The first coordinate of the image of a point under the homothety of ratio `s`. -/
theorem scaleBy_apply_zero {s : ℝ} (hs : 0 < s) (x : EuclideanHalfSpace 2) :
    (scaleBy s x).1 0 = s * x.1 0 := by
  show Real.exp (1 * Real.log s) * x.1 0 = s * x.1 0
  rw [one_mul, Real.exp_log hs]

/-- The second coordinate of the image of a point under the homothety of ratio `s`. -/
theorem scaleBy_apply_one {s : ℝ} (hs : 0 < s) (x : EuclideanHalfSpace 2) :
    (scaleBy s x).1 1 = 1 / 2 + s * (x.1 1 - 1 / 2) := by
  show 1 / 2 + Real.exp (1 * Real.log s) * (x.1 1 - 1 / 2) = 1 / 2 + s * (x.1 1 - 1 / 2)
  rw [one_mul, Real.exp_log hs]

/-- The image of a diagram on the half-plane marked at `(0, 1/2)` under the homothety of ratio
`s` about the marked point. -/
def scaled (s : ℝ) (D : SurfaceDiagram B₁) : SurfaceDiagram B₁ :=
  map (scaleBy s) (fun _ hb => scaleBy_apply_of_mem s hb) D

/-- The curves of the scaled diagram are the images of the curves. -/
@[simp]
theorem scaled_carrier (s : ℝ) (D : SurfaceDiagram B₁) :
    (scaled s D).carrier = scaleBy s '' D.carrier :=
  rfl

/-- A diagram is isotopic to its image under a homothety about the marked point, by an isotopy
that fixes the marked point and moves the ends along the boundary. -/
theorem isotopic_scaled (s : ℝ) (D : SurfaceDiagram B₁) : D.IsotopicB (scaled s D) :=
  IsImage.isotopic (scale (Real.log s)) (fun _ => rfl) (scale_apply_zero (Real.log s))
    (fun t b hb => by
      rw [mem_singleton_iff.1 hb]
      exact scale_apply_b₁ (Real.log s) t)
    (isImage_map (scaleBy s) (fun _ hb => scaleBy_apply_of_mem s hb) D)

/-- The image of the arc `x₀ = 1 - (x₁ - 1)²` under the homothety of ratio `1/4` about
`(0, 1/2)` does not meet the arc `x₀ = 1 - x₁²`: it lies below it. -/
theorem disjoint_scaled_nextArc_midArc :
    (scaled (1 / 4) nextArc).carrier ∩ midArc.carrier = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨y, hy, rfl⟩ hx
  have hy' : y.1 0 = 1 - (y.1 1 - 1) ^ 2 := hy
  have hx' : (scaleBy (1 / 4) y).1 0 = 1 - ((scaleBy (1 / 4) y).1 1 - 0) ^ 2 := hx
  rw [scaleBy_apply_zero (by norm_num), scaleBy_apply_one (by norm_num)] at hx'
  nlinarith [sq_nonneg (y.1 1 - 2)]

/-- The image of the arc `x₀ = 1 - (x₁ - 3)²` under the homothety of ratio `1/8` about
`(0, 1/2)` does not meet the arc `x₀ = 1 - x₁²`: it lies below it. -/
theorem disjoint_midArc_scaled_farArc :
    midArc.carrier ∩ (scaled (1 / 8) farArc).carrier = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro hx ⟨y, hy, rfl⟩
  have hy' : y.1 0 = 1 - (y.1 1 - 3) ^ 2 := hy
  have hx' : (scaleBy (1 / 8) y).1 0 = 1 - ((scaleBy (1 / 8) y).1 1 - 0) ^ 2 := hx
  rw [scaleBy_apply_zero (by norm_num), scaleBy_apply_one (by norm_num)] at hx'
  nlinarith [sq_nonneg (y.1 1 - 4)]

/-- The points of the image of the arc `x₀ = 1 - (x₁ - 3)²` under the homothety of ratio `1/8`
about `(0, 1/2)` lie above the marked point `(0, 1/2)` and below the point `(0, 1)`. -/
theorem lt_one_of_mem_scaled_farArc {p : EuclideanHalfSpace 2}
    (hp : p ∈ (scaled (1 / 8) farArc).carrier) : 1 / 2 < p.1 1 ∧ p.1 1 < 1 := by
  obtain ⟨y, hy, rfl⟩ := hp
  have hy' : y.1 0 = 1 - (y.1 1 - 3) ^ 2 := hy
  have hy0 : (0 : ℝ) ≤ y.1 0 := y.2
  rw [scaleBy_apply_one (by norm_num)]
  constructor <;> nlinarith

end Parabolas

end Skein.SurfaceDiagram
