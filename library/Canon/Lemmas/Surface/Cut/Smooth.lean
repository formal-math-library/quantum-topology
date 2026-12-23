/-
The projection of a surface cut open along edges of a smooth ideal triangulation, its
orientation and its triangulation.
-/
import Canon.Lemmas.Surface.Cut.Atlas
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.LinearAlgebra.Orientation.Congr

/-!
# The cut surface of an ungluing: projection, orientation, triangulation

Let `lam` be a smooth ideal triangulation of an oriented surface `S` over the half-plane and `U`
an ungluing of `lam`.  With the charts of `Surface.IdealTriangulation.Ungluing.chartedSpace` the
glued space of `U` is a smooth surface (`Surface.IdealTriangulation.Ungluing.isManifold`).  This
file shows that its projection onto `S` is smooth with bijective differential at every point,
the points of the new boundary included, gives it the orientation pulled back from `S`, and shows
that its faces form a smooth ideal triangulation for that orientation.

## Main definitions

* `Surface.IdealTriangulation.Ungluing.orientation`: the orientation of the cut surface for
  which the projection preserves orientation.
* `Surface.IdealTriangulation.Ungluing.triangulation`: the ideal triangulation of the cut
  surface by the faces of `lam`, with the labels of the ungluing.

## Main statements

* `Surface.IdealTriangulation.Ungluing.contMDiff_proj`,
  `Surface.IdealTriangulation.Ungluing.bijective_mfderiv_proj`,
  `Surface.IdealTriangulation.Ungluing.preserves_proj`: the projection is smooth, its differential
  is bijective everywhere, and it preserves orientation.
* `Surface.IdealTriangulation.Ungluing.contMDiffOn_planeFace`: the faces of the cut surface are
  smooth up to their sides.
* `Surface.IdealTriangulation.Ungluing.isSmooth_triangulation`: the triangulation of the cut
  surface is smooth and compatible with its orientation.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

/-- Transporting the orientation of a basis backwards along a linear equivalence gives the
orientation of the basis transported backwards, for bases indexed by `Fin n`. -/
theorem Orientation.congr_symm_reindex_orientation {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V ≃ₗ[ℝ] W) {n : ℕ} (hV : finrank ℝ V = n)
    (hW : finrank ℝ W = n) (b : Basis (Fin n) ℝ W) :
    (Orientation.congr A).symm (b.reindex (finCongr hW.symm)).orientation =
      ((b.map A.symm).reindex (finCongr hV.symm)).orientation := by
  rw [Orientation.congr_symm, Orientation.congr_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro i
  simp

namespace Surface

namespace IdealTriangulation

namespace Ungluing

open IdealRealization

attribute [local instance] chartedSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {F E : Type*} {lam : IdealTriangulation S F E} {F₁ E₁ : Type*} (U : Ungluing lam F₁ E₁)

/-- The projection of the surface of an ungluing of a smooth ideal triangulation is smooth. -/
theorem contMDiff_proj (h : lam.IsSmooth (𝓡∂ 2) o) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ U.proj := by
  intro z
  rw [contMDiffAt_iff_source]
  exact U.contMDiffWithinAt_proj_symm h (chart_mem_atlas (EuclideanHalfSpace 2) z)
    (mem_chart_target (EuclideanHalfSpace 2) z)

/-- The differential of the projection of the surface of an ungluing of a smooth ideal
triangulation is bijective at every point, the points of the new boundary included. -/
theorem bijective_mfderiv_proj (h : lam.IsSmooth (𝓡∂ 2) o) (z : IdealRealization U.side) :
    Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) U.proj z) := by
  have hman : IsManifold (𝓡∂ 2) ∞ (IdealRealization U.side) := U.isManifold h
  set c := chartAt (EuclideanHalfSpace 2) z with hc
  set Γ : EuclideanSpace ℝ (Fin 2) → S := fun v => U.proj (c.symm ((𝓡∂ 2).symm v)) with hΓ_def
  have hΓ : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Γ (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) z z) :=
    U.contMDiffWithinAt_proj_symm h (chart_mem_atlas (EuclideanHalfSpace 2) z)
      (mem_chart_target (EuclideanHalfSpace 2) z)
  have hΓb : Function.Bijective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Γ
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) z z)) :=
    U.bijective_mfderivWithin_proj_symm h (chart_mem_atlas (EuclideanHalfSpace 2) z)
      (mem_chart_target (EuclideanHalfSpace 2) z)
  have heq : U.proj =ᶠ[𝓝 z] Γ ∘ extChartAt (𝓡∂ 2) z := by
    filter_upwards [c.open_source.mem_nhds (mem_chart_source (EuclideanHalfSpace 2) z)]
      with x hx
    change U.proj x = U.proj (c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c x))))
    rw [(𝓡∂ 2).left_inv, c.left_inv hx]
  have hchain : mfderiv (𝓡∂ 2) (𝓡∂ 2) (Γ ∘ extChartAt (𝓡∂ 2) z) z =
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Γ (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) z z)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) z) z) := by
    rw [← mfderivWithin_univ, ← mfderivWithin_univ]
    exact mfderivWithin_comp z (hΓ.mdifferentiableWithinAt (by simp))
      ((mdifferentiableAt_extChartAt (mem_chart_source (EuclideanHalfSpace 2) z)
        ).mdifferentiableWithinAt)
      (fun x _ => mem_range_self _) (uniqueMDiffWithinAt_univ _)
  rw [heq.mfderiv_eq, hchain]
  exact hΓb.comp (isInvertible_mfderiv_extChartAt (mem_extChartAt_source z)).bijective

/-- The orientation of the surface of an ungluing of a smooth ideal triangulation of an oriented
surface: the orientation pulled back along the projection. -/
def orientation [IsManifold (𝓡∂ 2) ∞ (IdealRealization U.side)] (h : lam.IsSmooth (𝓡∂ 2) o) :
    Manifold.Orientation (𝓡∂ 2) (IdealRealization U.side) :=
  o.comap U.proj ((U.contMDiff_proj h).of_le (by simp)) (U.bijective_mfderiv_proj h)

/-- The projection of the surface of an ungluing preserves orientation. -/
theorem preserves_proj [IsManifold (𝓡∂ 2) ∞ (IdealRealization U.side)]
    (h : lam.IsSmooth (𝓡∂ 2) o) : (U.orientation h).Preserves o U.proj :=
  Manifold.Orientation.preserves_comap _ _ _ _

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The projection carries a face of the surface of an ungluing, read in the plane, to the face
of the triangulation. -/
theorem proj_planeFace (f : F₁) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    U.proj (planeFace U.side f p) = lam.faceMap (U.face f) ⟨planeToTriangle p, hp⟩ := by
  rw [planeFace_of_mem f hp, proj_mk]

/-- The faces of the surface of an ungluing of a smooth ideal triangulation, read in the plane,
are smooth on the plane triangle minus its vertices, sides included. -/
theorem contMDiffOn_planeFace (h : lam.IsSmooth (𝓡∂ 2) o) (f : F₁) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (planeFace U.side f)
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p₀ hp₀
  rw [contMDiffWithinAt_iff_target]
  refine ⟨continuousOn_planeFace U.side f p₀ hp₀, ?_⟩
  by_cases hz : planeFace U.side f p₀ ∈ U.newBoundary
  · obtain ⟨f', k', hn', hchart⟩ := U.chartAt_of_mem hz
    have hz' : planeFace U.side f p₀ ∈ (edgeChart U.sideLeTwo f' k').source := by
      rw [← hchart]
      exact mem_chart_source _ _
    obtain ⟨c, hc, hzc, Φ, hΦ, hev⟩ := exists_isPosAffine_planeFace_aux U.sideLeTwo f hp₀
    obtain ⟨φ, hφ, hev'⟩ :=
      exists_isPosAffine_chart U.sideLeTwo hc (Or.inr ⟨f', k', rfl⟩) hzc hz'
    have hcont : Filter.Tendsto (planeFace U.side f)
        (𝓝[planeToTriangle ⁻¹' idealTriangle] p₀) (𝓝 (planeFace U.side f p₀)) :=
      continuousOn_planeFace U.side f p₀ hp₀
    have hEq : (extChartAt (𝓡∂ 2) (planeFace U.side f p₀) ∘ planeFace U.side f)
        =ᶠ[𝓝[planeToTriangle ⁻¹' idealTriangle] p₀] fun p => φ (Φ p) := by
      filter_upwards [hcont.eventually hev', hev] with p h1 h2
      change (chartAt (EuclideanHalfSpace 2) (planeFace U.side f p₀) (planeFace U.side f p)).1 = _
      rw [hchart, h1, h2]
    rw [contMDiffWithinAt_iff_contDiffWithinAt]
    exact ((hφ.comp hΦ).contDiff ∞).contDiffWithinAt.congr_of_eventuallyEq hEq
      (hEq.self_of_nhdsWithin hp₀)
  · obtain ⟨hdim, hf⟩ := h
    obtain ⟨g, hg, hsm, -⟩ := hf (U.face f)
    have hproj : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, U.proj (planeFace U.side f p) = g p :=
      fun p hp => by rw [U.proj_planeFace f hp, hg p hp]
    have h1 := (contMDiffWithinAt_iff_target.1 (hsm p₀ hp₀)).2
    have key : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
        (extChartAt (𝓡∂ 2) (planeFace U.side f p₀) ∘ planeFace U.side f) p =
          (extChartAt (𝓡∂ 2) (g p₀) ∘ g) p := by
      intro p hp
      change (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (planeFace U.side f p₀)
        (planeFace U.side f p)) = (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) (g p₀) (g p))
      rw [U.chartAt_of_notMem hz, ← hproj p hp, ← hproj p₀ hp₀]
      rfl
    exact h1.congr key (key p₀ hp₀)

/-- The ideal triangulation of the surface of an ungluing by the faces of `lam`, with the labels
of the ungluing; every label has to be carried by a side. -/
def triangulation (hsurj : ∀ e : E₁, ∃ f k, U.side f k = e) :
    IdealTriangulation (IdealRealization U.side) F E₁ where
  side f k := U.side (U.face.symm f) k
  finite_faces := lam.finite_faces
  side_surjective e := by
    obtain ⟨f, k, he⟩ := hsurj e
    exact ⟨U.face f, k, by rw [Equiv.symm_apply_apply]; exact he⟩
  side_le_two p q r hpq hqr := by
    have key : ∀ a b : F × Fin 3,
        ((U.face.symm a.1, a.2) : F₁ × Fin 3) = (U.face.symm b.1, b.2) → a = b := by
      rintro ⟨a, i⟩ ⟨b, j⟩ hab
      simp only [Prod.mk.injEq] at hab
      rw [U.face.symm.injective hab.1, hab.2]
    rcases U.sideLeTwo (U.face.symm p.1, p.2) (U.face.symm q.1, q.2) (U.face.symm r.1, r.2)
      hpq hqr with e | e | e
    · exact Or.inl (key _ _ e)
    · exact Or.inr (Or.inl (key _ _ e))
    · exact Or.inr (Or.inr (key _ _ e))
  toHomeomorph := IdealRealization.mapHomeomorph U.face.symm (Equiv.refl E₁) fun _ _ => rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The faces of the triangulation of the surface of an ungluing. -/
@[simp]
theorem triangulation_faceMap (hsurj : ∀ e : E₁, ∃ f k, U.side f k = e) (f : F)
    (x : idealTriangle) :
    (U.triangulation hsurj).faceMap f x = IdealRealization.mk U.side (U.face.symm f) x :=
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The projection carries every face of the surface of an ungluing onto the face of `lam` with
the same index, keeping the barycentric coordinates. -/
theorem proj_triangulation_faceMap (hsurj : ∀ e : E₁, ∃ f k, U.side f k = e) (f : F)
    (x : idealTriangle) : U.proj ((U.triangulation hsurj).faceMap f x) = lam.faceMap f x := by
  rw [triangulation_faceMap, proj_mk, Equiv.apply_symm_apply]

/-- The triangulation of the surface of an ungluing of a smooth ideal triangulation is smooth,
and compatible with the orientation pulled back along the projection. -/
theorem isSmooth_triangulation [IsManifold (𝓡∂ 2) ∞ (IdealRealization U.side)]
    (h : lam.IsSmooth (𝓡∂ 2) o) (hsurj : ∀ e : E₁, ∃ f k, U.side f k = e) :
    (U.triangulation hsurj).IsSmooth (𝓡∂ 2) (U.orientation h) := by
  have hcopy := h
  obtain ⟨hdim, hf⟩ := hcopy
  refine ⟨hdim, fun f => ⟨planeFace U.side (U.face.symm f), fun p hp => ?_,
    U.contMDiffOn_planeFace h _, fun p hp => ?_⟩⟩
  · rw [planeFace_of_mem _ hp]
    rfl
  · obtain ⟨g, hg, hsm, hb⟩ := hf f
    obtain ⟨b, hb1, hb2⟩ := hb p hp
    set g₁ := planeFace U.side (U.face.symm f) with hg₁
    have hproj : ∀ q ∈ planeToTriangle ⁻¹' idealTriangle, g q = (U.proj ∘ g₁) q := by
      intro q hq
      rw [Function.comp_apply, U.proj_planeFace _ hq, Equiv.apply_symm_apply, hg q hq]
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) U.proj (g₁ p)).comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
            (planeToTriangle ⁻¹' idealTriangle) p) := by
      rw [mfderivWithin_congr hproj (hproj p hp)]
      exact mfderiv_comp_mfderivWithin p
        ((U.contMDiff_proj h).mdifferentiableAt (by simp))
        ((U.contMDiffOn_planeFace h _ p hp).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
    let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofBijective
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) U.proj (g₁ p)).toLinearMap (U.bijective_mfderiv_proj h (g₁ p))
    let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
    refine ⟨b'.map A.symm, fun i => ?_, ?_⟩
    · have hA : b' i = A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
          (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) := by
        change b i = mfderiv (𝓡∂ 2) (𝓡∂ 2) U.proj (g₁ p)
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
            (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ)))
        rw [hb1 i, hchain]
        rfl
      exact (Basis.map_apply b' A.symm i).trans (A.symm_apply_eq.2 hA)
    · have e1 : (U.orientation h).toFun (g₁ p) =
          (Orientation.congr A).symm (o.toFun (U.proj (g₁ p))) := rfl
      have e2 : U.proj (g₁ p) = g p := (hproj p hp).symm
      rw [e1, e2, ← hb2]
      exact (Orientation.congr_symm_reindex_orientation A hdim hdim b').symm

end Ungluing

end IdealTriangulation

end Surface
