/-
A chart at a boundary puncture of a glued space of ideal triangles lies deep in the half-disc of
one cusp on the boundary.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.ThreeEdgesCorner
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Surface.IdealRealization.BoundaryCuspChartSmooth

/-!
# Charts at a boundary puncture in the chart around the cusps

Let `ψ` be an orientation-preserving chart at a boundary puncture (`Skein.IsOrientedCorner`) of
the space `Surface.IdealRealization side` glued from ideal triangles.  The points near the origin
of the half-plane leave every compact part of the glued space, so they go near the vertices of
the triangles, into the domain of the chart around the cusps `Surface.IdealRealization.bCuspMapC`;
a small half-square without the origin is connected, so its image lies in the disc of one cusp;
it has boundary points, so this cusp is on the boundary.  In the chart around the cusps the
boundary of the glued space is the imaginary axis and `ψ` preserves the orientation, so the
imaginary part increases along the two boundary rays of the half-square; it tends to that of the
centre of the half-disc at the origin, so the lower ray lies below the centre and the upper ray
above it.

## Main statements

* `Skein.HalfPlaneBoundary.exists_hasDerivAt_pos_of_preservesAt`: a self-map of the half-plane
  that preserves the orientation at a boundary point and sends it to the boundary has there a
  positive derivative of the boundary coordinate along the boundary.
* `Skein.PuncturedHalfPlane.isPreconnected_setOf_ne_zero_and_lt`: a half-square without the
  origin is connected.
* `Surface.IdealRealization.exists_cusp_of_isOrientedCorner`: a chart at a boundary puncture lies
  deep in the half-disc of one cusp on the boundary, the lower boundary ray below the centre and
  the upper one above it.
-/

open scoped Manifold Topology ContDiff
open Module Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A self-map of a model space which preserves a constant orientation at a point has there a
differential of positive determinant. -/
theorem Orientation.PreservesAt.det_pos_of_mfderiv_eq [FiniteDimensional ℝ E]
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {f : H → H} {x : H}
    (h : (Orientation.ofModel I w).PreservesAt (Orientation.ofModel I w) f x)
    {D : E →L[ℝ] E} (hD : mfderiv I I f x = D) :
    0 < LinearMap.det (D : E →ₗ[ℝ] E) := by
  obtain ⟨A, hA, hAo⟩ := h
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  let A' : E ≃ₗ[ℝ] E := A
  have hA' : (A' : E →ₗ[ℝ] E) = (D : E →ₗ[ℝ] E) := by
    ext v
    exact (hA v).trans (congrArg (fun L : E →L[ℝ] E => L v) hD)
  rw [← hA']
  exact (_root_.Orientation.map_eq_iff_det_pos w A' hcard).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)

end Manifold

namespace Skein.HalfPlaneBoundary

/-- **The boundary coordinate increases under an orientation-preserving map.**  Let `G` be a
self-map of the closed half-plane which is differentiable and preserves the orientation at the
boundary point `(0, u)`, and sends it to a boundary point.  Then the second coordinate of the
image of the boundary point `(0, t)` has a positive derivative at `t = u`. -/
theorem exists_hasDerivAt_pos_of_preservesAt {G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {u : ℝ} (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) G (bpt u))
    (hp : halfPlaneOrientation.PreservesAt halfPlaneOrientation G (bpt u))
    (hb : (G (bpt u)).1 0 = 0) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t : ℝ => (G (bpt t)).1 1) d u := by
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) ∘ G ∘ (𝓡∂ 2).symm
    with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt u) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a := by
    have h := ((mdifferentiableAt_iff G (bpt u)).1 hd).2
    rw [Manifold.writtenInExtChartAt_modelSpace, extChartAt_self_apply ℝ] at h
    exact h.hasFDerivWithinAt
  -- the first coordinate of `F` has a minimum at `a`
  have hF0 : ∀ z, 0 ≤ F z 0 := fun z => (G ((𝓡∂ 2).symm z)).2
  have ha0 : a 0 = 0 := bpt_val_zero u
  have hFa : F a 0 = 0 := by
    have h1 : (𝓡∂ 2).symm a = bpt u := (𝓡∂ 2).left_inv (bpt u)
    change (G ((𝓡∂ 2).symm a)).1 0 = 0
    rw [h1]
    exact hb
  have hmin : IsLocalMinOn (fun z => F z 0) (range (𝓡∂ 2)) a :=
    Filter.Eventually.of_forall fun z => by
      change F a 0 ≤ F z 0
      rw [hFa]
      exact hF0 z
  have hD0 : HasFDerivWithinAt (fun z => F z 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a hD
  have hcone : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 →
      y ∈ posTangentConeAt (range (𝓡∂ 2)) a := by
    intro y hy
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine mem_range_model ?_
    have : (a + θ • (a + y - a)) 0 = a 0 + θ * y 0 := by simp
    rw [this, ha0]
    have := mul_nonneg hθ.1 hy
    linarith
  have h00 : 0 ≤ D (EuclideanSpace.single 0 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  have h10 : 0 ≤ D (EuclideanSpace.single 1 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  have h10' : 0 ≤ D (-EuclideanSpace.single 1 1) 0 :=
    hmin.hasFDerivWithinAt_nonneg hD0 (hcone _ (by simp))
  have h10'' : D (EuclideanSpace.single 1 1) 0 = 0 := by
    rw [map_neg] at h10'
    have : (-(D (EuclideanSpace.single 1 1))) 0 = -(D (EuclideanSpace.single 1 1) 0) := rfl
    rw [this] at h10'
    linarith
  -- the determinant is positive
  have hdet : 0 < LinearMap.det
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    Manifold.Orientation.PreservesAt.det_pos_of_mfderiv_eq hp
      (Manifold.mfderiv_modelSpace_eq_fderivWithin hd)
  have hpos : 0 < D (EuclideanSpace.single 1 1) 1 := by
    rw [det_eq, h10'', zero_mul, sub_zero] at hdet
    by_contra hneg
    exact absurd hdet (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h00 (not_lt.mp hneg)))
  refine ⟨_, hpos, ?_⟩
  -- the derivative along the boundary line
  have hc : HasDerivAt (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) u := by
    have h1 : (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) =
        fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
    rw [h1]
    simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcomp := hasDerivWithinAt_univ.1
    (hD.comp_hasDerivWithinAt u hc.hasDerivWithinAt (s := univ) fun t _ => mem_range_self _)
  have hF' : (F ∘ fun t : ℝ => ((𝓡∂ 2) (bpt t))) = fun t => (G (bpt t)).1 := by
    funext t
    change (𝓡∂ 2) (G ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt t)))) = _
    rw [(𝓡∂ 2).left_inv]
    rfl
  rw [hF'] at hcomp
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (G (bpt u)).1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (G (bpt t)).1) u hp1 hcomp

end Skein.HalfPlaneBoundary

namespace Skein.PuncturedHalfPlane

open Skein.TwoPunctures

/-- A small half-square of the half-plane without the origin is connected: every point of it is
joined to the point `(δ / 2, 0)` by a segment that misses the origin. -/
theorem isPreconnected_setOf_ne_zero_and_lt {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} := by
  have hδ2 : (0 : ℝ) ≤ δ / 2 := by positivity
  refine isPreconnected_of_forall (pt (δ / 2) 0 hδ2) fun y hy => ?_
  obtain ⟨hy, hy0, hy1⟩ := hy
  have hy0' : 0 ≤ y.val 0 := y.2
  have hcont : Continuous fun τ : ℝ =>
      pt (max ((1 - τ) * (δ / 2) + τ * y.val 0) 0) (τ * y.val 1) (le_max_right _ _) :=
    continuous_pt ((by fun_prop : Continuous fun τ : ℝ => (1 - τ) * (δ / 2) + τ * y.val 0).max
      continuous_const) (by fun_prop) _
  refine ⟨(fun τ : ℝ => pt (max ((1 - τ) * (δ / 2) + τ * y.val 0) 0) (τ * y.val 1)
    (le_max_right _ _)) '' Icc (0 : ℝ) 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩,
    ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩, isPreconnected_Icc.image _ hcont.continuousOn⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    have hnn : 0 ≤ (1 - τ) * (δ / 2) + τ * y.val 0 := by
      have h1 : 0 ≤ (1 - τ) * (δ / 2) := mul_nonneg (by linarith [hτ.2]) hδ2
      have h2 : 0 ≤ τ * y.val 0 := mul_nonneg hτ.1 hy0'
      linarith
    refine ⟨?_, ?_, ?_⟩
    · by_cases h1 : τ = 1
      · subst h1
        rcases val_ne_zero_of_ne hy with h | h
        · exact ne_zero_of_val (Or.inl (by
            rw [pt_val_zero, max_eq_left hnn]
            simpa using h))
        · exact ne_zero_of_val (Or.inr (by
            rw [pt_val_one]
            simpa using h))
      · refine ne_zero_of_val (Or.inl ?_)
        rw [pt_val_zero, max_eq_left hnn]
        have hlt : τ < 1 := lt_of_le_of_ne hτ.2 h1
        have h1 : 0 < (1 - τ) * (δ / 2) := mul_pos (by linarith) (by positivity)
        have h2 : 0 ≤ τ * y.val 0 := mul_nonneg hτ.1 hy0'
        linarith
    · change (pt _ _ _).val 0 < δ
      rw [pt_val_zero, max_eq_left hnn]
      nlinarith [hτ.1, hτ.2]
    · change |(pt _ _ _).val 1| < δ
      rw [pt_val_one, abs_mul, abs_of_nonneg hτ.1]
      have := abs_nonneg (y.val 1)
      nlinarith [hτ.1, hτ.2]
  · exact ext_val (by simp [hδ2]) (by simp)
  · exact ext_val (by simp [hy0']) (by simp)

end Skein.PuncturedHalfPlane

namespace Skein

/-- The standard orientation of the half-plane is the orientation of the model given by the
standard orientation of the plane. -/
theorem halfPlaneOrientation_eq_ofModel :
    halfPlaneOrientation = Manifold.Orientation.ofModel (𝓡∂ 2) Surface.planeOrientation := by
  unfold halfPlaneOrientation Surface.planeOrientation
  rw [Module.Basis.orientation_reindex]

end Skein

namespace Surface.IdealRealization

open Skein Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary

universe u v

variable {ι : Type u} [Finite ι] [Nonempty ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {ψ : EuclideanHalfSpace 2 → IdealRealization side}

omit [Nonempty ι] in
/-- A chart at a boundary puncture of a glued space of ideal triangles sends the points near the
origin near the vertices of the triangles. -/
theorem exists_pos_forall_cuspRadius_lt (hψ : IsOrientedCorner (orientation (side := side)) ψ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
      cuspRadius side (ψ x) < ρ := by
  obtain ⟨δ, hδ, h⟩ := hψ.exists_pos_forall_notMem (isCompact_le_cuspRadius (side := side) hρ)
  exact ⟨δ, hδ, fun x hx h0 h1 => not_le.1 (h x hx h0 h1)⟩

/-- A chart at a boundary puncture of a glued space of ideal triangles sends a small half-square
without the origin into the disc of one cusp of the chart around the cusps. -/
theorem exists_forall_norm_bCuspMapC_sub_lt
    (hψ : IsOrientedCorner (orientation (side := side)) ψ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → ψ x ∈ cuspDomain side) :
    ∃ c : ι × Fin 3, ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
      ‖bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4 := by
  have hT1 : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set D : Set (EuclideanHalfSpace 2) := {x | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} with hD
  have hc0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hc1 : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hDopen : IsOpen D := by
    have h1 : D = {(0 : EuclideanHalfSpace 2)}ᶜ ∩ {x | x.1 0 < δ} ∩ {x | |x.1 1| < δ} := by
      ext x
      simp only [hD, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff, and_assoc]
    rw [h1]
    exact (isOpen_compl_singleton.inter (isOpen_lt hc0 continuous_const)).inter
      (isOpen_lt hc1.abs continuous_const)
  have hcont : ContinuousOn (fun x => bCuspMapC hs.out (ψ x)) D := fun x hx =>
    (ContinuousAt.comp (f := ψ) (continuousAt_bCuspMapC (h x hx.1 hx.2.1 hx.2.2))
      ((hψ.1 x hx.1).continuousWithinAt.continuousAt
        (isOpen_compl_singleton.mem_nhds hx.1))).continuousWithinAt
  -- the cusp of an inner point
  have hx₀ : pt (δ / 2) 0 (by positivity) ∈ D := by
    refine ⟨ne_zero_of_val (Or.inl ?_), ?_, ?_⟩
    · rw [pt_val_zero]
      positivity
    · rw [pt_val_zero]
      linarith
    · rw [pt_val_one, abs_zero]
      exact hδ
  obtain ⟨c, hc⟩ := exists_norm_bCuspMapC_sub hs.out (h _ hx₀.1 hx₀.2.1 hx₀.2.2)
  have hlt : ∀ x ∈ D, cuspRadius side (ψ x) < 1 / 4 := fun x hx => h x hx.1 hx.2.1 hx.2.2
  refine ⟨c, fun x hx h0 h1 => ?_⟩
  by_contra hcon
  have hpre := isPreconnected_setOf_ne_zero_and_lt hδ
  have hu := hcont.isOpen_inter_preimage hDopen
    (t := {w : ℂ | ‖w - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4})
    (isOpen_lt (by fun_prop) continuous_const)
  have hv := hcont.isOpen_inter_preimage hDopen
    (t := {w : ℂ | 1 < ‖w - bCuspCentre hs.out (Sum.inl c.1, c.2)‖})
    (isOpen_lt continuous_const (by fun_prop))
  have hcase : ∀ y ∈ D, ‖bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4 ∨
      1 < ‖bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ := by
    intro y hy
    obtain ⟨c', hc'⟩ := exists_norm_bCuspMapC_sub hs.out (h y hy.1 hy.2.1 hy.2.2)
    have hr := hlt y hy
    by_cases hl : CuspCycle.label (doublePerm hs.out) (Sum.inl c'.1, c'.2) =
        CuspCycle.label (doublePerm hs.out) (Sum.inl c.1, c.2)
    · left
      rw [← bCuspCentre_congr ((CuspCycle.label_eq_iff_base_eq _).1 hl), hc']
      exact hr
    · right
      have h3 := three_le_norm_bCuspCentre_sub hs.out hl
      have h4 := norm_sub_le (bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c.1, c.2))
        (bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c'.1, c'.2))
      rw [sub_sub_sub_cancel_left] at h4
      linarith
  obtain ⟨y, hyD, hyu, hyv⟩ := hpre _ _ hu hv
    (fun y hy => (hcase y hy).imp (fun h' => ⟨hy, h'⟩) (fun h' => ⟨hy, h'⟩))
    ⟨_, hx₀, hx₀, by
      change ‖_‖ < 1 / 4
      rw [hc]
      exact hlt _ hx₀⟩
    ⟨x, ⟨hx, h0, h1⟩, ⟨hx, h0, h1⟩, ((hcase x ⟨hx, h0, h1⟩).resolve_left hcon)⟩
  have h5 : ‖bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ < 1 / 4 := hyu.2
  have h6 : 1 < ‖bCuspMapC hs.out (ψ y) - bCuspCentre hs.out (Sum.inl c.1, c.2)‖ := hyv.2
  linarith

/-- **The boundary coordinate of the chart around the cusps increases along a chart at a boundary
puncture.**  On the two boundary rays of a small half-square on which a chart `ψ` at a boundary
puncture stays in the domain of the chart around the cusps, the imaginary part of the chart
around the cusps has a positive derivative in the second coordinate of the half-plane. -/
theorem exists_hasDerivAt_im_bCuspMapC_pos
    (hψ : IsOrientedCorner (orientation (side := side)) ψ) {δ : ℝ}
    (h : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → ψ x ∈ cuspDomain side)
    {t : ℝ} (ht : t ≠ 0) (htδ : |t| < δ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => (bCuspMapC hs.out (ψ (bpt s))).im) d t := by
  have hT1 : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hδ : 0 < δ := (abs_nonneg t).trans_lt htδ
  have hmem : ∀ s : ℝ, s ≠ 0 → |s| < δ → bpt s ≠ 0 ∧ ψ (bpt s) ∈ cuspDomain side := by
    intro s hs hsδ
    have hne : bpt s ≠ 0 := ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
    exact ⟨hne, h _ hne (by rwa [bpt_val_zero]) (by rwa [bpt_val_one])⟩
  obtain ⟨hne, hz⟩ := hmem t ht htδ
  have hgd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (bCuspMap (side := side)) (ψ (bpt t)) :=
    (contMDiffAt_bCuspMap hz).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (bpt t) :=
    ((hψ.1 _ hne).contMDiffAt (isOpen_compl_singleton.mem_nhds hne)).mdifferentiableAt (by simp)
  have hp : halfPlaneOrientation.PreservesAt halfPlaneOrientation
      (bCuspMap (side := side) ∘ ψ) (bpt t) := by
    have h1 := Manifold.Orientation.PreservesAt.comp (preservesAt_bCuspMap hz) (hψ.2.1 _ hne)
      hgd hfd
    rwa [← halfPlaneOrientation_eq_ofModel] at h1
  have hb : ((bCuspMap (side := side) ∘ ψ) (bpt t)).1 0 = 0 := by
    change (bCuspMap (ψ (bpt t))).1 0 = 0
    rw [coe_bCuspMap hz, Complex.orthonormalBasisOneI_repr_apply]
    exact re_bCuspMapC_eq_zero hz ((hψ.2.2.2.1 _ hne).2 (bpt_val_zero t))
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_pos_of_preservesAt (hgd.comp _ hfd) hp hb
  refine ⟨d, hd, hder.congr_of_eventuallyEq ?_⟩
  have hopen : IsOpen {s : ℝ | s ≠ 0 ∧ |s| < δ} :=
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
  filter_upwards [hopen.mem_nhds ⟨ht, htδ⟩] with s hsδ
  change (bCuspMapC hs.out (ψ (bpt s))).im = (bCuspMap (ψ (bpt s))).1 1
  rw [coe_bCuspMap (hmem s hsδ.1 hsδ.2).2, Complex.orthonormalBasisOneI_repr_apply]
  rfl

/-- **A chart at a boundary puncture lies deep in one cusp on the boundary.**  For a chart `ψ` at a
boundary puncture of a glued space of ideal triangles there is a cusp on the boundary such that
`ψ` sends the points near the origin into the domain of the chart around the cusps and as close
as we wish, in this chart, to the centre of the half-disc of the cusp; the lower boundary ray
goes below the centre and the upper boundary ray above it. -/
theorem exists_cusp_of_isOrientedCorner {ψ : EuclideanHalfSpace 2 → IdealRealization side}
    (hψ : Skein.IsOrientedCorner IdealRealization.orientation ψ) :
    ∃ (f : ι) (i : Fin 3),
      CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ ≤ δ →
        ψ x ∈ cuspDomain side ∧
        ‖bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl f, i)‖ < ρ ∧
        (x.1 0 = 0 → x.1 1 < 0 →
          (bCuspMapC hs.out (ψ x)).im < (bCuspCentre hs.out (Sum.inl f, i)).im) ∧
        (x.1 0 = 0 → 0 < x.1 1 →
          (bCuspCentre hs.out (Sum.inl f, i)).im < (bCuspMapC hs.out (ψ x)).im) := by
  obtain ⟨δ₀, hδ₀, hdom⟩ := exists_pos_forall_cuspRadius_lt hψ (ρ := 1 / 4) (by norm_num)
  have hdom' : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ₀ → |x.1 1| < δ₀ →
      ψ x ∈ cuspDomain side := hdom
  obtain ⟨c, hc⟩ := exists_forall_norm_bCuspMapC_sub_lt hψ hδ₀ hdom'
  set C : ℂ := bCuspCentre hs.out (Sum.inl c.1, c.2) with hC
  have hrad : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ₀ → |x.1 1| < δ₀ →
      ‖bCuspMapC hs.out (ψ x) - C‖ = cuspRadius side (ψ x) := fun x hx h0 h1 =>
    norm_bCuspMapC_sub_eq hs.out (hdom' x hx h0 h1) (by linarith [hc x hx h0 h1])
  have hbne : ∀ s : ℝ, s ≠ 0 → bpt s ≠ 0 := fun s hs =>
    ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
  -- the cusp is on the boundary
  have hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι)
      (Sum.inl c.1, c.2) := by
    by_contra hm
    have hx : bpt (δ₀ / 2) ≠ 0 := hbne _ (by positivity)
    have h0 : (bpt (δ₀ / 2)).1 0 < δ₀ := by rwa [bpt_val_zero]
    have h1 : |(bpt (δ₀ / 2)).1 1| < δ₀ := by
      rw [bpt_val_one, abs_of_pos (by positivity)]
      linarith
    have hre := re_bCuspMapC_eq_zero (hdom' _ hx h0 h1) ((hψ.2.2.2.1 _ hx).2 (bpt_val_zero _))
    have hCre : C.re = 1 := by
      rw [hC]
      unfold bCuspCentre
      rw [if_neg hm]
      exact cuspCentre_re _
    have h2 := (Complex.abs_re_le_norm _).trans_lt (hc _ hx h0 h1)
    rw [Complex.sub_re, hre, hCre] at h2
    norm_num at h2
  -- the boundary coordinate along the two boundary rays
  set g : ℝ → ℝ := fun s => (bCuspMapC hs.out (ψ (bpt s))).im with hg
  have hder : ∀ t : ℝ, t ≠ 0 → |t| < δ₀ → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t := fun t ht htδ =>
    exists_hasDerivAt_im_bCuspMapC_pos hψ hdom' ht htδ
  have hmono₁ : StrictMonoOn g (Ioo 0 δ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 δ₀) (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨d, -, hd⟩ := hder t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨d, hd0, hd⟩ := hder t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2)
      rwa [hd.deriv]
  have hmono₂ : StrictMonoOn g (Ioo (-δ₀) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₀) 0) (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨d, -, hd⟩ := hder t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨d, hd0, hd⟩ := hder t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])
      rwa [hd.deriv]
  -- the boundary coordinate tends to that of the centre
  have hlim : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 →
      x.1 0 < δ → |x.1 1| < δ → ‖bCuspMapC hs.out (ψ x) - C‖ < ρ := by
    intro ρ hρ
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_cuspRadius_lt hψ hρ
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, fun x hx h0 h1 => ?_⟩
    rw [hrad x hx (h0.trans_le (min_le_left _ _)) (h1.trans_le (min_le_left _ _))]
    exact h₁ x hx (h0.trans_le (min_le_right _ _)) (h1.trans_le (min_le_right _ _))
  have hlim' : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |g s - C.im| < ρ := by
    intro ρ hρ
    obtain ⟨δ, hδ, hle, h⟩ := hlim ρ hρ
    refine ⟨δ, hδ, hle, fun s hs0 hsδ => ?_⟩
    have h1 := h (bpt s) (hbne s hs0) (by rwa [bpt_val_zero]) (by rwa [bpt_val_one])
    have h2 := Complex.abs_im_le_norm (bCuspMapC hs.out (ψ (bpt s)) - C)
    rw [Complex.sub_im] at h2
    exact h2.trans_lt h1
  have hpos : ∀ t : ℝ, 0 < t → t < δ₀ → C.im < g t := by
    intro t ht htδ
    by_contra hcon
    have hs : g (t / 2) < g t := hmono₁ ⟨by positivity, by linarith⟩ ⟨ht, htδ⟩ (by linarith)
    obtain ⟨δ, hδ, hle, h⟩ := hlim' (C.im - g (t / 2)) (by linarith)
    have hs'pos : 0 < min (t / 4) (δ / 2) := lt_min (by positivity) (by positivity)
    have hs't : min (t / 4) (δ / 2) < t / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hs'δ : min (t / 4) (δ / 2) < δ := (min_le_right _ _).trans_lt (by linarith)
    have h1 := h _ hs'pos.ne' (by rwa [abs_of_pos hs'pos])
    have h2 : g (min (t / 4) (δ / 2)) < g (t / 2) :=
      hmono₁ ⟨hs'pos, by linarith⟩ ⟨by positivity, by linarith⟩ hs't
    have h3 := (abs_lt.1 h1).1
    linarith
  have hneg : ∀ t : ℝ, t < 0 → -δ₀ < t → g t < C.im := by
    intro t ht htδ
    by_contra hcon
    have hs : g t < g (t / 2) := hmono₂ ⟨htδ, ht⟩ ⟨by linarith, by linarith⟩ (by linarith)
    obtain ⟨δ, hδ, hle, h⟩ := hlim' (g (t / 2) - C.im) (by linarith)
    have hs'pos : 0 < min (-t / 4) (δ / 2) := lt_min (by linarith) (by positivity)
    have hs't : min (-t / 4) (δ / 2) < -t / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hs'δ : min (-t / 4) (δ / 2) < δ := (min_le_right _ _).trans_lt (by linarith)
    have h1 := h (-min (-t / 4) (δ / 2)) (neg_ne_zero.2 hs'pos.ne')
      (by rwa [abs_neg, abs_of_pos hs'pos])
    have h2 : g (t / 2) < g (-min (-t / 4) (δ / 2)) :=
      hmono₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h3 := (abs_lt.1 h1).2
    linarith
  refine ⟨c.1, c.2, hm, fun ρ hρ => ?_⟩
  obtain ⟨δ, hδ, hle, h⟩ := hlim ρ hρ
  refine ⟨δ / 2, by positivity, fun x hx hxδ => ?_⟩
  have h0 : x.1 0 < δ := by
    have := (le_abs_self _).trans ((PiLp.norm_apply_le x.1 0).trans hxδ)
    linarith
  have h1 : |x.1 1| < δ := by
    have := (PiLp.norm_apply_le x.1 1).trans hxδ
    rw [Real.norm_eq_abs] at this
    linarith
  refine ⟨hdom' x hx (h0.trans_le hle) (h1.trans_le hle), h x hx h0 h1, fun hx0 hx1 => ?_,
    fun hx0 hx1 => ?_⟩
  · have h2 : (bCuspMapC hs.out (ψ (bpt (x.1 1)))).im < C.im :=
      hneg (x.1 1) hx1 (by linarith [(abs_lt.1 h1).1])
    rwa [← eq_bpt hx0] at h2
  · have h2 : C.im < (bCuspMapC hs.out (ψ (bpt (x.1 1)))).im :=
      hpos (x.1 1) hx1 (by linarith [(abs_lt.1 h1).2])
    rwa [← eq_bpt hx0] at h2

end Surface.IdealRealization
