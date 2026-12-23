/-
The lift of a piece of an edge-transverse curve leaves the sides of the triangle with nonzero
speed.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A lifted piece of an edge-transverse curve is transverse to the sides

Let a piece of a curve of a surface with a smooth ideal triangulation be lifted to the triangle
of a face, smoothly up to its two ends, and let one end lie on the side `k` of the triangle.  If
the curve crosses the edges transversally, the barycentric coordinate which vanishes on that
side has a nonzero derivative at this end: a local equation `φ` of the edge, read in the plane of
the triangle through the face map, vanishes along the side, so its differential kills the
direction of the side; if the derivative of the coordinate vanished, the velocity of the lift
would be parallel to the side and `φ` would have derivative zero along the curve.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.derivWithin_ne_zero_of_isEdgeTransverse`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Surface

/-- The plane coordinates `Surface.triangleToPlane` of a point given by barycentric coordinates,
as a continuous linear map. -/
private def triangleToPlaneL : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.succ)

/-- The linear map `triangleToPlaneL` is the map `Surface.triangleToPlane`. -/
private theorem triangleToPlaneL_apply (x : Fin 3 → ℝ) :
    triangleToPlaneL x = triangleToPlane x := by
  ext i
  fin_cases i <;> rfl

/-- A point of the ideal triangle is the point with its plane coordinates. -/
private theorem planeToTriangle_triangleToPlaneL {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    planeToTriangle (triangleToPlaneL x) = x := by
  rw [triangleToPlaneL_apply]
  exact planeToTriangle_triangleToPlane hx

/-- A vector of barycentric velocities, of sum zero, whose coordinate transverse to the side `k`
vanishes is a multiple of the direction of that side. -/
private theorem eq_smul_sideDirection {z : Fin 3 → ℝ} (k : Fin 3) (hs : z 0 + z 1 + z 2 = 0)
    (hk : z (k + 2) = 0) : z = z (k + 1) • (Pi.single (k + 1) 1 - Pi.single k 1) := by
  ext i
  fin_cases k <;> fin_cases i <;> simp at hk ⊢ <;> linarith

/-- Moving a point of the side `k` of the ideal triangle a little in the direction of that side
keeps it on the side. -/
private theorem add_smul_sideDirection_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3}
    (hk : x (k + 2) = 0) {r : ℝ} (hr : |r| < min (x k) (x (k + 1))) :
    x + r • (Pi.single (k + 1) 1 - Pi.single k 1) ∈ idealTriangle ∧
      (x + r • (Pi.single (k + 1) 1 - Pi.single k 1) : Fin 3 → ℝ) (k + 2) = 0 := by
  have hs := hx.1.2
  rw [Fin.sum_univ_three] at hs
  have h1 := abs_lt.1 (lt_of_lt_of_le hr (min_le_left _ _))
  have h2 := abs_lt.1 (lt_of_lt_of_le hr (min_le_right _ _))
  refine ⟨⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, ?_⟩
  · fin_cases k <;> fin_cases i <;> simp at hk h1 h2 ⊢ <;> linarith
  · rw [Fin.sum_univ_three]
    fin_cases k <;> simp at hk h1 h2 ⊢ <;> linarith
  · apply ne_of_lt
    fin_cases k <;> fin_cases i <;> simp at hk h1 h2 ⊢ <;> linarith
  · fin_cases k <;> simp at hk ⊢ <;> linarith

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- At an end of a lifted piece of an edge-transverse curve which lies on the side `k` of the
triangle, the barycentric coordinate which vanishes on that side has a nonzero derivative: the
lift is not tangent to the side. -/
theorem IsSmooth.derivWithin_ne_zero_of_isEdgeTransverse
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S}
    (ht : lam.IsEdgeTransverse γ) {u v : ℝ} (huv : u < v) {f : F}
    {y : ℝ → Fin 3 → ℝ} (hy : ContDiffOn ℝ ∞ y (Icc u v))
    (hl : ∀ s ∈ Icc u v, ∃ h : y s ∈ idealTriangle, lam.faceMap f ⟨y s, h⟩ = γ s)
    {τ : ℝ} (hτ : τ = u ∨ τ = v) {k : Fin 3} (hk : y τ (k + 2) = 0) :
    derivWithin (fun s => y s (k + 2)) (Icc u v) τ ≠ 0 := by
  intro h0
  have hτm : τ ∈ Icc u v := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 huv.le, right_mem_Icc.2 huv.le]
  have hud : UniqueDiffWithinAt ℝ (Icc u v) τ := uniqueDiffOn_Icc huv τ hτm
  obtain ⟨hyτ, hγτ⟩ := hl τ hτm
  -- the plane face map and a local equation of the edge
  obtain ⟨_, hg⟩ := h
  obtain ⟨g, hg1, hg2, -⟩ := hg f
  have hmem : γ τ ∈ lam.edgeSet (lam.side f k) := ⟨f, k, ⟨y τ, hyτ⟩, rfl, hk, hγτ⟩
  obtain ⟨U, hU, φ, hφ, hUφ, d, hd0, hd⟩ := ht τ _ hmem
  set T : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hT
  -- the lift, read in the plane
  have hsum : ∀ s ∈ Icc u v, y s 0 + y s 1 + y s 2 = 1 := fun s hs => by
    obtain ⟨hys, -⟩ := hl s hs
    have := hys.1.2
    rwa [Fin.sum_univ_three] at this
  have hpl : ∀ s ∈ Icc u v, planeToTriangle (triangleToPlaneL (y s)) = y s := fun s hs =>
    planeToTriangle_triangleToPlaneL (hl s hs).1
  have hpT : ∀ s ∈ Icc u v, triangleToPlaneL (y s) ∈ T := fun s hs => by
    obtain ⟨hys, -⟩ := hl s hs
    show planeToTriangle (triangleToPlaneL (y s)) ∈ idealTriangle
    rw [hpl s hs]
    exact hys
  have hgγ : ∀ s ∈ Icc u v, g (triangleToPlaneL (y s)) = γ s := fun s hs => by
    obtain ⟨hys, hγs⟩ := hl s hs
    rw [hg1 _ (hpT s hs), ← hγs]
    exact congrArg (lam.faceMap f) (Subtype.ext (hpl s hs))
  -- the equation of the edge, read in the plane, is differentiable within the triangle
  have hgc : ContinuousWithinAt g T (triangleToPlaneL (y τ)) :=
    hg2.continuousOn.continuousWithinAt (hpT τ hτm)
  have hU' : U ∈ 𝓝 (g (triangleToPlaneL (y τ))) := by
    rw [hgγ τ hτm]
    exact hU
  have hψd : DifferentiableWithinAt ℝ (φ ∘ g) T (triangleToPlaneL (y τ)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (φ ∘ g) (T ∩ g ⁻¹' U) :=
      hφ.comp' hg2
    have h2 : DifferentiableWithinAt ℝ (φ ∘ g) (T ∩ g ⁻¹' U) (triangleToPlaneL (y τ)) :=
      (h1.contDiffOn.differentiableOn (by simp)) _
        ⟨hpT τ hτm, (mem_of_mem_nhds hU' : g (triangleToPlaneL (y τ)) ∈ U)⟩
    exact h2.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hgc.preimage_mem_nhdsWithin hU'))
  set L := fderivWithin ℝ (φ ∘ g) T (triangleToPlaneL (y τ)) with hL
  have hψ : HasFDerivWithinAt (φ ∘ g) L T (triangleToPlaneL (y τ)) := hψd.hasFDerivWithinAt
  -- the velocity of the lift
  set y' := derivWithin y (Icc u v) τ with hy'
  have hyd : HasDerivWithinAt y y' (Icc u v) τ :=
    ((hy.differentiableOn (by simp)) τ hτm).hasDerivWithinAt
  have hyi : ∀ i, HasDerivWithinAt (fun s => y s i) (y' i) (Icc u v) τ :=
    hasDerivWithinAt_pi.1 hyd
  have hsum' : y' 0 + y' 1 + y' 2 = 0 := by
    have h1 : HasDerivWithinAt (fun s => y s 0 + y s 1 + y s 2) (y' 0 + y' 1 + y' 2)
        (Icc u v) τ := ((hyi 0).add (hyi 1)).add (hyi 2)
    have h2 : HasDerivWithinAt (fun s => y s 0 + y s 1 + y s 2) 0 (Icc u v) τ :=
      (hasDerivWithinAt_const τ (Icc u v) (1 : ℝ)).congr (fun s hs => hsum s hs) (hsum τ hτm)
    exact hud.eq_deriv _ h1 h2
  have hk0 : y' (k + 2) = 0 := by
    rw [← h0]
    exact ((hyi (k + 2)).derivWithin hud).symm
  -- the chain rule along the lift
  have hpd : HasDerivWithinAt (fun s => triangleToPlaneL (y s)) (triangleToPlaneL y') (Icc u v) τ :=
    triangleToPlaneL.hasFDerivAt.comp_hasDerivWithinAt τ hyd
  have hcomp : HasDerivWithinAt (φ ∘ γ) (L (triangleToPlaneL y')) (Icc u v) τ :=
    (hψ.comp_hasDerivWithinAt τ hpd fun s hs => hpT s hs).congr
      (fun s hs => by simp only [Function.comp_apply, hgγ s hs])
      (by simp only [Function.comp_apply, hgγ τ hτm])
  have hdL : d = L (triangleToPlaneL y') := hud.eq_deriv _ hd.hasDerivWithinAt hcomp
  -- the differential of the equation kills the direction of the side
  set δ : Fin 3 → ℝ := Pi.single (k + 1) 1 - Pi.single k 1 with hδ
  have hLδ : L (triangleToPlaneL δ) = 0 := by
    obtain ⟨hpk, hpk1⟩ := idealTriangle_pos_of_side hyτ hk
    set line : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => triangleToPlaneL (y τ + r • δ) with hline
    have hline0 : line 0 = triangleToPlaneL (y τ) := by simp [hline]
    have hball : {r : ℝ | |r| < min (y τ k) (y τ (k + 1))} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp [hpk, hpk1])
    have hplr : ∀ r : ℝ, |r| < min (y τ k) (y τ (k + 1)) →
        planeToTriangle (line r) = y τ + r • δ := fun r hr =>
      planeToTriangle_triangleToPlaneL (add_smul_sideDirection_mem hyτ hk hr).1
    have hlineT : line ⁻¹' T ∈ 𝓝 (0 : ℝ) := by
      filter_upwards [hball] with r hr
      show planeToTriangle (line r) ∈ idealTriangle
      rw [hplr r hr]
      exact (add_smul_sideDirection_mem hyτ hk hr).1
    have hlined : HasDerivAt line (triangleToPlaneL δ) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => y τ + r • δ) δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add (y τ)
      exact triangleToPlaneL.hasFDerivAt.comp_hasDerivAt 0 h1
    have h1 : HasDerivAt ((φ ∘ g) ∘ line) (L (triangleToPlaneL δ)) 0 := by
      have hψ0 : HasFDerivWithinAt (φ ∘ g) L T (line 0) := by
        rw [hline0]
        exact hψ
      exact (hψ0.comp_hasDerivWithinAt 0 hlined.hasDerivWithinAt
        (mapsTo_preimage line T)).hasDerivAt hlineT
    have hcont : ContinuousAt (g ∘ line) 0 := by
      have hgc0 : ContinuousWithinAt g T (line 0) := by
        rw [hline0]
        exact hgc
      exact (hgc0.comp hlined.continuousAt.continuousWithinAt
        (mapsTo_preimage line T)).continuousAt hlineT
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), g (line r) ∈ U :=
      hcont.preimage_mem_nhds (by simpa only [Function.comp_apply, hline0] using hU')
    have h2 : (φ ∘ g) ∘ line =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hev, hball] with r hrU hr
      have hTr : planeToTriangle (line r) ∈ idealTriangle := by
        rw [hplr r hr]
        exact (add_smul_sideDirection_mem hyτ hk hr).1
      have hedge : g (line r) ∈ lam.edgeSet (lam.side f k) := by
        refine ⟨f, k, ⟨planeToTriangle (line r), hTr⟩, rfl, ?_, (hg1 _ hTr).symm⟩
        show planeToTriangle (line r) (k + 2) = 0
        rw [hplr r hr]
        exact (add_smul_sideDirection_mem hyτ hk hr).2
      have hz : g (line r) ∈ {z ∈ U | φ z = 0} := by
        rw [← hUφ]
        exact ⟨hedge, hrU⟩
      exact hz.2
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  -- the velocity of the lift is parallel to the side
  apply hd0
  rw [hdL, eq_smul_sideDirection k hsum' hk0, map_smul, map_smul, hLδ, smul_zero]

end IdealTriangulation

end Surface
