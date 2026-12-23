/-
The parametrisation of a smooth ideal triangle has a smooth inverse, up to the sides.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The plane coordinates of a smooth ideal triangle

A smooth ideal triangulation (`Surface.IdealTriangulation.IsSmooth`) asks that every face is
parametrised by the plane triangle through a map which is smooth up to the sides and has an
invertible differential.  When the triangulation has one face whose three sides lie on three
different edges, this parametrisation is a bijection onto the surface, and this file shows that
its inverse is smooth as well, also at the points of the sides: the surface carries global plane
coordinates.  At an interior point this is the inverse function theorem; at a point of a side
the parametrisation is only defined on one side of a line, and the inverse function theorem is
replaced by the direct computation of the derivative of an inverse within a set.

## Main statements

* `Surface.contDiffOn_of_leftInverse`: a continuous right inverse of a map which is smooth on a
  set with unique derivatives and has invertible derivatives within the set is smooth.
* `Surface.IdealTriangulation.isHomeomorph_faceMap_of_injective`: the characteristic map of the
  face of a triangulation with one unfolded face is a homeomorphism.
* `Surface.IdealTriangulation.IsSmooth.exists_contMDiff_planeChart`: the plane coordinates of a
  smooth triangle are smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Surface

section Vector

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [CompleteSpace V]

/-- **The inverse function theorem within a set.**  Let `f` be smooth on a set `s` and let `g` be
a continuous map of a set `t` into `s` with `f (g y) = y` on `t`, both sets having unique
derivatives (as closed half-spaces, convex sets with interior points, and their open pieces
have).  If the derivative of `f` within `s` is invertible at every point of `s`, then `g` is
smooth on `t`.  No extension of `f` beyond `s` is used. -/
theorem contDiffOn_of_leftInverse {f : V → W} {g : W → V} {s : Set V} {t : Set W}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContinuousOn g t) (hgt : MapsTo g t s) (hfg : ∀ y ∈ t, f (g y) = y)
    (hf' : ∀ x ∈ s, ∃ e : V ≃L[ℝ] W, (e : V →L[ℝ] W) = fderivWithin ℝ f s x) :
    ContDiffOn ℝ ∞ g t := by
  -- the derivative of `g` within `t`
  have hder : ∀ y ∈ t, HasFDerivWithinAt g
      (ContinuousLinearMap.inverse (fderivWithin ℝ f s (g y))) t y := by
    intro y hy
    obtain ⟨e, he⟩ := hf' (g y) (hgt hy)
    have h1 : HasFDerivWithinAt f (e : V →L[ℝ] W) s (g y) := by
      rw [he]
      exact ((hf.differentiableOn (by simp)) (g y) (hgt hy)).hasFDerivWithinAt
    have h2 := HasFDerivWithinAt.of_local_left_inverse
      ((hg y hy).tendsto_nhdsWithin hgt) h1 hy (eventually_nhdsWithin_of_forall hfg)
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact h2
  have hdiff : DifferentiableOn ℝ g t := fun y hy => (hder y hy).differentiableWithinAt
  have hfd : ∀ y ∈ t, fderivWithin ℝ g t y =
      ContinuousLinearMap.inverse (fderivWithin ℝ f s (g y)) := fun y hy =>
    (hder y hy).fderivWithin (ht y hy)
  have key : ∀ n : ℕ, ContDiffOn ℝ n g t := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hg
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin ht]
      refine ⟨hdiff, by simp, ?_⟩
      have h3 : ContDiffOn ℝ n (fun y => fderivWithin ℝ f s (g y)) t :=
        (hf.fderivWithin hs (m := n) (by exact_mod_cast le_top)).comp ih hgt
      have h4 : ContDiffOn ℝ n
          (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f s (g y))) t := by
        intro y hy
        obtain ⟨e, he⟩ := hf' (g y) (hgt hy)
        have h5 : ContDiffAt ℝ n ContinuousLinearMap.inverse (fderivWithin ℝ f s (g y)) := by
          rw [← he]
          exact contDiffAt_map_inverse e
        exact h5.comp_contDiffWithinAt y (h3 y hy)
      exact h4.congr hfd
  exact contDiffOn_infty.2 key

end Vector

/-- The plane coordinates of a point given by barycentric coordinates: the inverse of
`Surface.planeToTriangle` on the plane of points whose coordinates add up to one. -/
def triangleToPlane (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 1, x 2]

@[simp] theorem triangleToPlane_apply_zero (x : Fin 3 → ℝ) : triangleToPlane x 0 = x 1 := rfl

@[simp] theorem triangleToPlane_apply_one (x : Fin 3 → ℝ) : triangleToPlane x 1 = x 2 := rfl

/-- The plane coordinates are continuous. -/
theorem continuous_triangleToPlane : Continuous triangleToPlane := by
  unfold triangleToPlane
  fun_prop

/-- The plane coordinates of the point with plane coordinates `p` are `p`. -/
theorem triangleToPlane_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    triangleToPlane (planeToTriangle p) = p := by
  ext i
  fin_cases i <;> rfl

/-- A point of the ideal triangle is the point with its plane coordinates. -/
theorem planeToTriangle_triangleToPlane {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    planeToTriangle (triangleToPlane x) = x := by
  have hs := idealTriangle_sum hx 0
  funext i
  fin_cases i
  · change 1 - x 1 - x 2 = x 0
    simp only [zero_add] at hs
    linarith
  · rfl
  · rfl

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- In a triangulation with one face whose three sides lie on three different edges, the
characteristic map of the face is a homeomorphism from the ideal triangle onto the space. -/
theorem isHomeomorph_faceMap_of_injective [Subsingleton F] (T : IdealTriangulation S F E) (f : F)
    (hf : Function.Injective (T.side f)) : IsHomeomorph (T.faceMap f) := by
  have hinj : Function.Injective (T.faceMap f) := (T.faceMap_injective_iff f).2 hf
  refine ⟨T.continuous_faceMap f, fun U hU => ?_, hinj, fun s => ?_⟩
  · rw [T.isOpen_iff_faceMap]
    intro f'
    obtain rfl := Subsingleton.elim f f'
    convert hU using 1
    ext x
    exact ⟨fun ⟨x', hx', h⟩ => hinj h ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩
  · obtain ⟨f', x, h⟩ := T.exists_faceMap_eq s
    exact ⟨x, by rw [Subsingleton.elim f f']; exact h⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The plane coordinates of a smooth triangle are smooth.**  Let `T` be a smooth ideal
triangulation of a surface with one face whose three sides lie on three different edges.  Then
there is a smooth map from the surface to the plane which sends every point of the face to its
plane coordinates `Surface.triangleToPlane`: the inverse of the parametrisation of the surface
by the plane triangle, which is therefore a diffeomorphism up to the sides. -/
theorem IsSmooth.exists_contMDiff_planeChart [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (T.side f)) :
    ∃ pl : S → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ pl ∧
        ∀ x : idealTriangle, pl (T.faceMap f x) = triangleToPlane x := by
  obtain ⟨hdim, hsm⟩ := h
  obtain ⟨g, hg, hgs, hgb⟩ := hsm f
  have hhom := T.isHomeomorph_faceMap_of_injective f hf
  set Φ : idealTriangle ≃ₜ S := IsHomeomorph.homeomorph (T.faceMap f) hhom with hΦ
  have hΦ' : ∀ x, Φ x = T.faceMap f x := fun x => rfl
  set pl : S → EuclideanSpace ℝ (Fin 2) := fun y => triangleToPlane (Φ.symm y : Fin 3 → ℝ)
    with hpl_def
  have hpl : ∀ x : idealTriangle, pl (T.faceMap f x) = triangleToPlane x := fun x => by
    change triangleToPlane (Φ.symm (T.faceMap f x) : Fin 3 → ℝ) = _
    rw [← hΦ' x, Φ.symm_apply_apply]
  have hplc : Continuous pl :=
    continuous_triangleToPlane.comp (continuous_subtype_val.comp Φ.symm.continuous)
  have hplmem : ∀ y, pl y ∈ planeToTriangle ⁻¹' idealTriangle := fun y => by
    change planeToTriangle (triangleToPlane _) ∈ idealTriangle
    rw [planeToTriangle_triangleToPlane (Φ.symm y).2]
    exact (Φ.symm y).2
  have hgpl : ∀ y, g (pl y) = y := fun y => by
    rw [hg _ (hplmem y)]
    have e : (⟨planeToTriangle (pl y), hplmem y⟩ : idealTriangle) = Φ.symm y :=
      Subtype.ext (planeToTriangle_triangleToPlane (Φ.symm y).2)
    rw [e, ← hΦ', Φ.apply_symm_apply]
  refine ⟨pl, fun y₀ => ?_, hpl⟩
  rw [contMDiffAt_iff]
  refine ⟨hplc.continuousAt, ?_⟩
  set φ := extChartAt (𝓡∂ 2) y₀ with hφ
  -- the piece of the plane triangle which goes into the chart
  obtain ⟨U, hU, hUeq⟩ := (continuousOn_iff'.1 hgs.continuousOn) φ.source
    (isOpen_extChartAt_source y₀)
  set s : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle ∩ U with hs_def
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_planeTriangle.inter hU
  have ht : UniqueDiffOn ℝ φ.target := uniqueDiffOn_extChartAt_target y₀
  have hs_eq : s = planeToTriangle ⁻¹' idealTriangle ∩ g ⁻¹' φ.source := by
    rw [hs_def, inter_comm, ← hUeq, inter_comm]
  have hsmem : ∀ x ∈ s, g x ∈ φ.source := fun x hx => by
    rw [hs_eq] at hx
    exact hx.2
  have hf1 : ContDiffOn ℝ ∞ (φ ∘ g) s := by
    have h1 := (contMDiffOn_iff.1 hgs).2 (0 : EuclideanSpace ℝ (Fin 2)) y₀
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      PartialEquiv.refl_target, univ_inter, preimage_id, Function.comp_id] at h1
    rw [hs_eq]
    exact h1
  have hcont : ContinuousOn (pl ∘ φ.symm) φ.target :=
    hplc.comp_continuousOn (continuousOn_extChartAt_symm y₀)
  have hmaps : MapsTo (pl ∘ φ.symm) φ.target s := fun z hz => by
    rw [hs_eq]
    refine ⟨hplmem _, ?_⟩
    change g (pl (φ.symm z)) ∈ φ.source
    rw [hgpl]
    exact φ.map_target hz
  have hfg : ∀ z ∈ φ.target, (φ ∘ g) ((pl ∘ φ.symm) z) = z := fun z hz => by
    change φ (g (pl (φ.symm z))) = z
    rw [hgpl]
    exact φ.right_inv hz
  have hinv : ∀ x ∈ s, ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        fderivWithin ℝ (φ ∘ g) s x := by
    intro x hx
    have hxT : x ∈ planeToTriangle ⁻¹' idealTriangle := hx.1
    obtain ⟨b, hb, -⟩ := hgb x hxT
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g s x :=
      ((hgs x hxT).mdifferentiableWithinAt (by simp)).mono inter_subset_left
    have hφd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (g x) :=
      mdifferentiableAt_extChartAt (by
        rw [← extChartAt_source (𝓡∂ 2)]
        exact hsmem x hx)
    have h1 := mfderiv_comp_mfderivWithin x hφd hmd
      ((uniqueMDiffOn_iff_uniqueDiffOn.2 hs) x hx)
    rw [mfderivWithin_eq_fderivWithin] at h1
    have h2 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g s x =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
          (planeToTriangle ⁻¹' idealTriangle) x :=
      mfderivWithin_inter (hU.mem_nhds hx.2)
    -- the differential of the parametrisation is bijective
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
        (planeToTriangle ⁻¹' idealTriangle) x with hL
    have hsurj : Function.Surjective L := by
      intro v
      set c : Fin 2 → ℝ := fun i => b.repr v i with hc
      have hsum : ∑ i, c i • L (EuclideanSpace.single i (1 : ℝ)) = v := by
        have h3 := b.sum_repr v
        simp only [hb] at h3
        exact h3
      refine ⟨∑ i, c i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)), ?_⟩
      rw [map_sum]
      simp only [map_smul]
      exact hsum
    have hinj : Function.Injective L :=
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hsurj
    have hLinv : L.IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hinj)
        (LinearMap.range_eq_top.2 hsurj), ContinuousLinearEquiv.coe_ofBijective L _ _⟩
    have hM := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (x := y₀) (hsmem x hx)
    obtain ⟨e, he⟩ := hM.comp hLinv
    refine ⟨e, ?_⟩
    rw [h1, h2]
    exact he
  have key := contDiffOn_of_leftInverse hs ht hf1 hcont hmaps hfg hinv
  have h3 : ContDiffWithinAt ℝ ∞ (pl ∘ φ.symm) (range (𝓡∂ 2)) (φ y₀) :=
    (key (φ y₀) (mem_extChartAt_target y₀)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin y₀)
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using h3

end IdealTriangulation

end Surface
