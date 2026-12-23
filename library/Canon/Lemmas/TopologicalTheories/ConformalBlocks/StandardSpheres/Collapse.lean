/-
The collapse of the sphere onto two spheres glued at a pair of poles.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Fold
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The collapse of a sphere onto two spheres

The lower open hemisphere is folded onto the first of two spheres without its north pole, the
upper one onto the second without its south pole, and the equator goes to the north pole of the
first.  Around the equator, colatitude and longitude are polar coordinates at the two poles.

## Main definitions and results

* `FarTopology.ConformalBlocks.StandardSpheres.collapse`: the collapse.
* `FarTopology.ConformalBlocks.StandardSpheres.bijOn_collapse`,
  `FarTopology.ConformalBlocks.StandardSpheres.preservesAt_collapse`: off the equator it is an
  oriented diffeomorphism onto the two spheres without the two poles.
* `FarTopology.ConformalBlocks.StandardSpheres.seamPolar`: the polar coordinates at the equator.
-/

open scoped Manifold ContDiff Topology
open Manifold Filter BordismB BordismB.SphereTorus BordismB.MarkedSurface

noncomputable section

namespace FarTopology.ConformalBlocks.StandardSpheres

/-- The folding of the upper hemisphere. -/
def upperFold : Sphere2 → Sphere2 :=
  fold (e := 1) (Or.inl rfl)

/-- The folding of the lower hemisphere. -/
def lowerFold : Sphere2 → Sphere2 :=
  fold (e := -1) (Or.inr rfl)

/-- **The collapse** of the sphere onto two spheres: the two foldings, the equator going to the
north pole of the first sphere. -/
def collapse (x : Sphere2) : Sphere2 ⊕ Sphere2 :=
  if 0 < height x then Sum.inr (upperFold x) else Sum.inl (lowerFold x)

/-- The collapse above the equator. -/
theorem collapse_of_pos {x : Sphere2} (h : 0 < height x) :
    collapse x = Sum.inr (upperFold x) :=
  if_pos h

/-- The collapse on and below the equator. -/
theorem collapse_of_nonpos {x : Sphere2} (h : height x ≤ 0) :
    collapse x = Sum.inl (lowerFold x) :=
  if_neg (not_lt.2 h)

/-- The height of the north pole. -/
theorem height_north : height north = 1 := by
  simp [height, north]

/-- The height of the south pole. -/
theorem height_south : height south = -1 := by
  simp [height, south]

/-- A point of height `1` is the north pole. -/
theorem eq_north_of_height {x : Sphere2} (h : height x = 1) : x = north := by
  have hs := sum_sq_eq_one x
  unfold height at h
  have h0 : (x : E3) 0 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  have h1 : (x : E3) 1 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [north, h, h0, h1]

/-- A point of height `-1` is the south pole. -/
theorem eq_south_of_height {x : Sphere2} (h : height x = -1) : x = south := by
  have hs := sum_sq_eq_one x
  unfold height at h
  have h0 : (x : E3) 0 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  have h1 : (x : E3) 1 = 0 := by nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [south, h, h0, h1]

/-- The folding of sign `e` takes the equator to the point of height `-e`. -/
theorem height_fold_of_height_eq_zero {e : ℝ} (he : e = 1 ∨ e = -1) {x : Sphere2}
    (h : height x = 0) : height (fold he x) = -e := by
  unfold height at h ⊢
  simp [coe_fold, foldVec, h]

/-- The lower folding takes the equator to the north pole. -/
theorem lowerFold_of_height_eq_zero {x : Sphere2} (h : height x = 0) : lowerFold x = north :=
  eq_north_of_height ((height_fold_of_height_eq_zero _ h).trans (neg_neg 1))

/-- The upper folding takes the equator to the south pole. -/
theorem upperFold_of_height_eq_zero {x : Sphere2} (h : height x = 0) : upperFold x = south :=
  eq_south_of_height (height_fold_of_height_eq_zero _ h)

/-- The collapse takes the equator to the north pole of the first sphere. -/
theorem collapse_of_height_eq_zero {x : Sphere2} (h : height x = 0) :
    collapse x = Sum.inl north := by
  rw [collapse_of_nonpos h.le, lowerFold_of_height_eq_zero h]

/-- **Off the equator** the collapse is a bijection onto the complement of the two poles. -/
theorem bijOn_collapse :
    Set.BijOn collapse {x | height x = 0}ᶜ {Sum.inl north, Sum.inr south}ᶜ := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases lt_or_gt_of_ne (α := ℝ) hx with h | h
    · rw [collapse_of_nonpos h.le]
      rintro (h' | h')
      · exact height_fold_ne (Or.inr rfl) hx
          (((congrArg height (Sum.inl_injective h'))).trans (height_north.trans (neg_neg 1).symm))
      · exact Sum.inl_ne_inr h'
    · rw [collapse_of_pos h]
      rintro (h' | h')
      · exact Sum.inr_ne_inl h'
      · exact height_fold_ne (Or.inl rfl) hx
          (((congrArg height (Sum.inr_injective h'))).trans height_south)
  · rcases lt_or_gt_of_ne (α := ℝ) hx with hx' | hx' <;>
      rcases lt_or_gt_of_ne (α := ℝ) hy with hy' | hy'
    · rw [collapse_of_nonpos hx'.le, collapse_of_nonpos hy'.le] at h
      exact injOn_fold (Or.inr rfl) (show 0 < -1 * height x by linarith)
        (show 0 < -1 * height y by linarith) (Sum.inl_injective h)
    · rw [collapse_of_nonpos hx'.le, collapse_of_pos hy'] at h
      exact absurd h Sum.inl_ne_inr
    · rw [collapse_of_pos hx', collapse_of_nonpos hy'.le] at h
      exact absurd h Sum.inr_ne_inl
    · rw [collapse_of_pos hx', collapse_of_pos hy'] at h
      exact injOn_fold (Or.inl rfl) (show 0 < 1 * height x by linarith)
        (show 0 < 1 * height y by linarith) (Sum.inr_injective h)
  · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    rcases y with y | y
    · obtain ⟨x, hx, hxy⟩ := exists_fold_eq (e := -1) (Or.inr rfl) (y := y) fun h =>
        hy.1 (congrArg Sum.inl (eq_north_of_height (h.trans (neg_neg 1))))
      have hlt : height x < 0 := by linarith
      exact ⟨x, hlt.ne, (collapse_of_nonpos hlt.le).trans (congrArg Sum.inl hxy)⟩
    · obtain ⟨x, hx, hxy⟩ := exists_fold_eq (e := 1) (Or.inl rfl) (y := y) fun h =>
        hy.2 (congrArg Sum.inr (eq_south_of_height h))
      have hlt : 0 < height x := by linarith
      exact ⟨x, hlt.ne', (collapse_of_pos hlt).trans (congrArg Sum.inr hxy)⟩

/-- Above the equator the collapse is the upper folding. -/
theorem collapse_eventuallyEq_of_pos {x : Sphere2} (h : 0 < height x) :
    collapse =ᶠ[𝓝 x] Sum.inr ∘ upperFold := by
  filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds h] with y hy
  exact collapse_of_pos hy

/-- Below the equator the collapse is the lower folding. -/
theorem collapse_eventuallyEq_of_neg {x : Sphere2} (h : height x < 0) :
    collapse =ᶠ[𝓝 x] Sum.inl ∘ lowerFold := by
  filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds h] with y hy
  exact collapse_of_nonpos (le_of_lt hy)

/-- Off the equator the collapse is smooth. -/
theorem contMDiffAt_collapse {x : Sphere2} (hx : height x ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ collapse x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ((ContMDiff.inl.comp (contMDiff_fold _)) x).congr_of_eventuallyEq
      (collapse_eventuallyEq_of_neg h)
  · exact ((ContMDiff.inr.comp (contMDiff_fold _)) x).congr_of_eventuallyEq
      (collapse_eventuallyEq_of_pos h)

/-- Off the equator the collapse preserves the orientation. -/
theorem preservesAt_collapse {x : Sphere2} (hx : height x ≠ 0) :
    (sphereOrientation 2).PreservesAt ((sphereOrientation 2).sum (sphereOrientation 2))
      collapse x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ((Orientation.preservesAt_inl_comp_iff _ _ _ _ x).2
      (preservesAt_fold (Or.inr rfl) (show 0 < -1 * height x by linarith))).congr_of_eventuallyEq
        (collapse_eventuallyEq_of_neg h).symm
  · exact ((Orientation.preservesAt_inr_comp_iff _ _ _ _ x).2
      (preservesAt_fold (Or.inl rfl) (show 0 < 1 * height x by linarith))).congr_of_eventuallyEq
        (collapse_eventuallyEq_of_pos h).symm

/-- A continuous map of the two spheres which has one value at the two poles is continuous after
the collapse. -/
theorem continuous_comp_collapse {X : Type*} [TopologicalSpace X] {h : Sphere2 ⊕ Sphere2 → X}
    (hh : Continuous h) (hN : h (Sum.inl north) = h (Sum.inr south)) :
    Continuous fun x => h (collapse x) := by
  have e : (fun x => h (collapse x)) = fun x =>
      if 0 < height x then h (Sum.inr (upperFold x)) else h (Sum.inl (lowerFold x)) := by
    funext x
    unfold collapse
    split_ifs <;> rfl
  rw [e]
  refine Continuous.if (fun x hx => ?_)
    (hh.comp (continuous_inr.comp (contMDiff_fold _).continuous))
    (hh.comp (continuous_inl.comp (contMDiff_fold _).continuous))
  have h0 : height x = 0 := (frontier_lt_subset_eq continuous_const continuous_height hx).symm
  rw [upperFold_of_height_eq_zero h0, lowerFold_of_height_eq_zero h0, hN]

/-- The shift of the colatitude onto the equator. -/
def seamShift (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0 / 2 + 1 / 2, v 1]

/-- **Polar coordinates across the equator**: radius and direction. -/
def seamPolar (w : ℝ × ℝ) : Sphere2 :=
  sphPt (seamShift (polarPlane w))

/-- The shifted coordinates of a point near the equator lie in the strip. -/
theorem seamShift_polarPlane_mem (w : ℝ × ℝ) :
    0 < seamShift (polarPlane w) 0 ∧ seamShift (polarPlane w) 0 < 1 := by
  obtain ⟨h1, h2⟩ := abs_two_div_pi_mul_arctan_lt w.1
  have e : seamShift (polarPlane w) 0 = 2 / Real.pi * Real.arctan (w.1 / 2) / 2 + 1 / 2 := rfl
  rw [e]
  constructor <;> linarith

/-- The polar coordinates across the equator are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_seamPolar (θ : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ seamPolar (0, θ) := by
  have hS : ContDiff ℝ ∞ seamShift := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact ((contDiff_euclidean.1 contDiff_id 0).div_const 2).add contDiff_const
    · exact contDiff_euclidean.1 contDiff_id 1
  set v := polarPlane (0, θ)
  obtain ⟨h0, h1⟩ := seamShift_polarPlane_mem (0, θ)
  have hSv : (Orientation.euclidean 2).PreservesAt (Orientation.euclidean 2) seamShift v := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        (LinearEquiv.ofPlaneMatrix (1 / 2) 0 0 1 (by norm_num)).toLinearMap
    have hd : fderiv ℝ seamShift v = L := by
      have e : seamShift = fun w => L w + !₂[1 / 2, 0] := by
        funext w
        ext i
        fin_cases i <;> simp [seamShift, L, LinearEquiv.ofPlaneMatrix_apply]; ring
      rw [e]
      exact (L.hasFDerivAt.add_const _).fderiv
    rw [Orientation.euclidean_preservesAt_iff_det_pos, hd, Module.Basis.det_apply,
      Matrix.det_fin_two]
    simp [L, Module.Basis.toMatrix_apply, LinearEquiv.ofPlaneMatrix_apply]
  have hc := contMDiff_sphPt.comp hS.contMDiff
  obtain ⟨A, hA, -⟩ := (preservesAt_sphPt h0 h1).comp hSv
    ((contMDiff_sphPt _).mdifferentiableAt (by simp))
    (hS.contMDiff.mdifferentiableAt (by simp))
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (sphPt ∘ seamShift) v :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hc y)
      (by rw [← show ⇑A = ⇑(mfderiv (𝓡 2) (𝓡 2) (sphPt ∘ seamShift) v) from funext hA]
          exact A.bijective)
  exact (isLocalDiffeomorphAt_polarPlane (0, θ)).comp (𝓡 2) Sphere2 hloc

/-- The polar coordinates at radius zero. -/
theorem seamPolar_zero (θ : ℝ) : seamPolar (0, θ) = sphPt !₂[1 / 2, θ / (2 * Real.pi)] := by
  refine congrArg sphPt ?_
  ext i
  fin_cases i <;> simp [seamShift, polarPlane]

/-- The seam of the model is the equator. -/
theorem height_seamPolar_zero (θ : ℝ) : height (seamPolar (0, θ)) = 0 := by
  rw [seamPolar_zero, height_sphPt]
  simp [← div_eq_mul_inv]

/-- Every point of the equator has a direction. -/
theorem exists_seamPolar_zero_eq {x : Sphere2} (h : height x = 0) :
    ∃ θ, seamPolar (0, θ) = x := by
  obtain ⟨z, h0, h1, rfl⟩ := exists_sphPt_eq x
    (fun hx => by rw [hx, height_north] at h; norm_num at h)
    (fun hx => by rw [hx, height_south] at h; norm_num at h)
  rw [height_sphPt] at h
  have hz : Real.pi * z 0 = Real.pi * (1 / 2) := Real.injOn_cos
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by rw [h]; simp [← div_eq_mul_inv])
  refine ⟨2 * Real.pi * z 1, (seamPolar_zero _).trans (sphPt_eq_of_sub_eq_intCast ?_ 0 ?_)⟩
  · simpa using (mul_left_cancel₀ Real.pi_ne_zero hz).symm
  · simp

/-- Two directions give one point of the equator exactly when their rays agree. -/
theorem seamPolar_zero_eq_iff (θ θ' : ℝ) :
    seamPolar (0, θ) = seamPolar (0, θ') ↔ planeRay θ = planeRay θ' := by
  rw [planeRay_eq_iff, seamPolar_zero, seamPolar_zero]
  constructor
  · intro h
    obtain ⟨-, n, hn⟩ := eq_of_sphPt_eq (z := !₂[1 / 2, θ / (2 * Real.pi)])
      (w := !₂[1 / 2, θ' / (2 * Real.pi)]) (by simp) (by norm_num) (by simp) (by norm_num) h
    refine ⟨n, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hn
    field_simp at hn
    linarith
  · rintro ⟨n, hn⟩
    refine (sphPt_eq_of_sub_eq_intCast (z := !₂[1 / 2, θ / (2 * Real.pi)])
      (w := !₂[1 / 2, θ' / (2 * Real.pi)]) rfl n ?_).symm
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    linarith

/-- For small positive radius the collapse gives the coordinates at the north pole of the first
sphere. -/
theorem collapse_seamPolar_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    collapse (seamPolar (r, θ)) = Sum.inl (northChart (polar r θ)) := by
  have hp : 0 < Real.arctan (r / 2) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (half_pos hr)
  have hlt := (abs_two_div_pi_mul_arctan_lt r).2
  have hh : height (seamPolar (r, θ)) ≤ 0 := by
    rw [seamPolar, height_sphPt]
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    all_goals
      simp only [seamShift, polarPlane, Matrix.cons_val_zero]
      have : 0 < 2 / Real.pi * Real.arctan (r / 2) := by positivity
      nlinarith [Real.pi_pos]
  rw [collapse_of_nonpos hh, lowerFold, seamPolar, fold_sphPt, northChart_polar]
  refine congrArg Sum.inl (congrArg sphPt ?_)
  ext i
  fin_cases i
  · simp [seamShift, polarPlane]
    ring
  · simp [seamShift, polarPlane]

/-- For small negative radius the collapse gives the coordinates at the south pole of the second
sphere. -/
theorem collapse_seamPolar_of_neg {r : ℝ} (hr : r < 0) (θ : ℝ) :
    collapse (seamPolar (r, θ)) = Sum.inr (southChart (polar (-r) (-θ))) := by
  have hp : Real.arctan (r / 2) < 0 := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (by linarith)
  have hlt := (abs_two_div_pi_mul_arctan_lt r).1
  have hn : 2 / Real.pi * Real.arctan (r / 2) < 0 :=
    mul_neg_of_pos_of_neg (div_pos two_pos Real.pi_pos) hp
  have hh : 0 < height (seamPolar (r, θ)) := by
    rw [seamPolar, height_sphPt]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    all_goals
      simp only [seamShift, polarPlane, Matrix.cons_val_zero]
      nlinarith [Real.pi_pos]
  rw [collapse_of_pos hh, upperFold, seamPolar, fold_sphPt, southChart_polar]
  refine congrArg Sum.inr (congrArg sphPt ?_)
  ext i
  fin_cases i
  · simp [seamShift, polarPlane, neg_div, Real.arctan_neg]
    ring
  · simp [seamShift, polarPlane]

/-- The point of the seam of a ray at the first point, read in a frame `A` there. -/
def seamAt (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : Sphere2 :=
  seamPolar (0, Classical.choose (exists_planeRay_eq (Module.Ray.map A.symm u)))

/-- The seam in directions. -/
theorem seamAt_map (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    seamAt A (Module.Ray.map A (planeRay θ)) = seamPolar (0, θ) :=
  (seamPolar_zero_eq_iff _ _).2 ((Classical.choose_spec
    (exists_planeRay_eq (Module.Ray.map A.symm (Module.Ray.map A (planeRay θ))))).trans
      ((Module.Ray.map A).symm_apply_apply _))

/-- The seam is injective. -/
theorem injective_seamAt (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (seamAt A) := fun u u' h => by
  have h1 := (seamPolar_zero_eq_iff _ _).1 h
  rw [Classical.choose_spec (exists_planeRay_eq (Module.Ray.map A.symm u)),
    Classical.choose_spec (exists_planeRay_eq (Module.Ray.map A.symm u'))] at h1
  exact (Module.Ray.map A.symm).injective h1

/-- The seam is the equator. -/
theorem range_seamAt (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Set.range (seamAt A) = {x | height x = 0} := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨u, rfl⟩
    exact height_seamPolar_zero _
  · obtain ⟨θ, rfl⟩ := exists_seamPolar_zero_eq hx
    exact ⟨_, seamAt_map A θ⟩

end FarTopology.ConformalBlocks.StandardSpheres

end
