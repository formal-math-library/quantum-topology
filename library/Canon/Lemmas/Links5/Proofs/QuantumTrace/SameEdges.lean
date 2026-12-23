/-
Smooth ideal triangulations with the same edges.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.PieceTriangulation
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic

/-!
# Triangulations with the same edges

Two smooth triangulations of a punctured surface by ideal triangles with the same edges have the
same faces; the characteristic maps of a face differ by a homeomorphism of the ideal triangle that
turns the corners round.

## Main results

* `Links5.exists_isFaceHomotopic`: the identity is a homotopy that carries the faces of one to those
  of the other.
-/

open Set Function Canon Topology
open scoped Manifold ContDiff
open Surface (idealTriangle planeToTriangle triangleToPlane planeSide)

noncomputable section

namespace Links5

/-- A marked surface that is not cut. -/
abbrev uncut (S : MarkedSurface) : SurfaceGluing S where
  numPieces := 1
  piece _ := S
  numCuts := 0
  cutArc c := c.elim0
  cutArc_isInterior c := c.elim0
  cutArc_disjoint c := c.elim0
  proj _ := id
  proj_contMDiff _ := contMDiff_id
  proj_orientation _ := isOrientationPreserving_id _
  isQuotientMap := .of_inverse (f := Sigma.mk (0 : Fin 1)) continuous_sigmaMk
    (continuous_sigma fun _ => continuous_id) fun _ => rfl
  injective_off_cut := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h -
    obtain rfl := Subsingleton.elim k l
    exact congrArg _ h
  fibre_cut _ := fun ⟨c, _⟩ => c.elim0

variable {S : MarkedSurface}

/-- **Triangulations with the same edges.**  Two smooth triangulations of a punctured surface with
the same edges have the same faces, with the sides in the same cyclic order, and the identity
carries each closed face of the first to one of the second. -/
theorem exists_isFaceHomotopic {F E F' : Type*} [Fintype F] [Fintype E] [Fintype F']
    {lam : Surface.IdealTriangulation S.punctured F E}
    {lam' : Surface.IdealTriangulation S.punctured F' E}
    (h : lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther S.puncturedOrientation))
    (h' : lam'.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther S.puncturedOrientation))
    (he : ∀ e, lam.edgeSet e = lam'.edgeSet e) :
    ∃ (τ : F ≃ F') (r : F → Fin 3), (∀ f k, lam'.side (τ f) (k + r f) = lam.side f k) ∧
      lam.IsFaceHomotopic lam' τ r := by
  have hpr := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (S.orientation.isOrientationPreserving_restrict S.punctured)
  obtain ⟨T, eE, eF, hside, hface, hedge⟩ := lam.exists_other hpr h
  obtain ⟨T', eE', eF', hside', hface', hedge'⟩ := lam'.exists_other hpr h'
  have hc : (uncut S).IsCompatible T (fun _ => T') fun _ e => eE.symm (eE' e) := by
    refine ⟨fun k e => ?_, fun i => ⟨(0 : Fin 1), eE'.symm (eE i), by simp⟩, fun c => c.elim0⟩
    rw [hedge, eE.apply_symm_apply, he, ← hedge']
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · obtain ⟨x, -, rfl⟩ := (hedge' e).subset hy
      exact ⟨x, hy, rfl⟩
  obtain ⟨φ, hφ⟩ := hc.exists_face_equiv
  let φ₁ : Fin T'.numFaces ≃ Fin T.numFaces :=
    (Equiv.uniqueSigma fun _ : Fin 1 => Fin T'.numFaces).symm.trans φ
  choose Φ d hΦ hi hv hs hd hm hΦe using fun g : Fin T'.numFaces =>
    exists_transition (G := uncut S) (Tp := fun _ => T') hc (0 : Fin 1) g (hφ 0 g).1
  have hx : ∀ x : idealTriangle, triangleToPlane x ∈ stdTriangle \ range stdTriangleVertex :=
    fun x => ⟨triangleToPlane_mem (Surface.toSimplex x), fun hv => by
      obtain ⟨i, hi⟩ := (triangleToPlane_mem_range_vertex_iff (Surface.toSimplex x)).1 hv
      exact x.2.2 i hi⟩
  refine ⟨eF.symm.trans (φ₁.symm.trans eF'), fun f => d (φ₁.symm (eF.symm f)), fun f k => ?_,
    ⟨.snd, fun _ => rfl, fun _ _ _ => mapsTo_id _, fun f => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := (φ₁.trans eF).surjective f
    have h1 := congrArg eE (hd g k)
    rw [eE.apply_symm_apply] at h1
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← hside', h1, hside]
    rfl
  · obtain ⟨g, rfl⟩ := (φ₁.trans eF).surjective f
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hψ : ∀ x : idealTriangle, planeToTriangle (Φ g (triangleToPlane x)) ∈ idealTriangle :=
      fun x => (Surface.planeToTriangle_mem_or_eq_vertex (hm g (hx x)).1).resolve_right
        fun ⟨k, hk⟩ => (hm g (hx x)).2 ⟨k, hk.symm⟩
    refine ⟨fun x => ⟨_, hψ x⟩, ?_, fun x => Subtype.ext ?_, fun k x hk => ?_⟩
    · refine Continuous.subtype_mk (Surface.continuous_planeToTriangle.comp ?_) _
      exact (hΦ g).comp_continuous (Surface.continuous_triangleToPlane.comp continuous_subtype_val)
        fun x => (hx x).1
    · have h1 : T'.face g (Φ g (triangleToPlane x)) = T.face (φ₁ g) (triangleToPlane x) :=
        (SurfaceGluing.coe_faceLift (G := uncut S) (Tp := fun _ => T') (0 : Fin 1) g
          (hm g (hx x))).symm.trans (hΦe g (hx x))
      have h2 : planeToTriangle (triangleToPlane x) = x :=
        Surface.planeToTriangle_triangleToPlane x.2
      rw [hface', hface, lam'.markedFace_of_mem _ (hψ x),
        lam.markedFace_of_mem _ (h2.symm ▸ x.2 : planeToTriangle (triangleToPlane x) ∈ _)] at h1
      exact (congrArg (fun y => (lam.faceMap _ y : S.carrier)) (Subtype.ext h2.symm)).trans h1.symm
    · have h3 : ∀ l : Fin 3, l + 1 + 2 = l := by decide
      have hk' : (x : Fin 3 → ℝ) (k + 1 + 2) = 0 := (h3 k).symm ▸ hk
      have h4 := Surface.eq_sideAt x.2 hk'
      have h5 := congrFun h4 (k + 1)
      rw [Surface.sideAt_self] at h5
      have h1 : triangleToPlane x ∈ stdTriangleSide (k + 1) := by
        rw [← Surface.image_planeSide, h4, ← Surface.planeToTriangle_planeSide,
          Surface.triangleToPlane_planeToTriangle]
        exact mem_image_of_mem _ ⟨by linarith [Surface.idealTriangle_lt_one x.2 (k + 1)],
          Surface.idealTriangle_lt_one x.2 _⟩
      obtain ⟨t, -, e⟩ := (Surface.image_planeSide _).symm.subset (hs g _ h1)
      change planeToTriangle (Φ g (triangleToPlane x)) (k + d g) = 0
      rw [← e, Surface.planeToTriangle_planeSide, ← h3 (k + d g),
        show k + d g + 1 + 2 = k + 1 + d g + 2 by abel, Surface.sideAt_add_two]

end Links5
