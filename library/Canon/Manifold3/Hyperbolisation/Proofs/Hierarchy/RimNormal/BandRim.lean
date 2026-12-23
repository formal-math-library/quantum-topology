/-
The rim circles of a polyhedral band.
-/
import Canon.Lemmas.Port.Manifold.Hierarchy.DiscExtension
import Canon.Lemmas.Port.Topology.CircleInjective
import Canon.Lemmas.Port.Topology.OneManifoldCircle
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.RimmedCut
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve

/-!
# The rim of a band

The collar of a polyhedral band is a two-sided cut of the polyhedron that keeps the boundary, and
its rim is a closed 1-manifold, so it consists of circles. When none of these lies in a disc of
the boundary the cut is rimmed: a null-homotopic one would bound such a disc.

## Main results

* `Manifold3.Hyperbolisation.IsPolyhedralBand.exists_cut`: the collar as a cut.
* `Manifold3.Hyperbolisation.collar_mem_boundary_iff`: collars keep the boundary.
* `Manifold3.Hyperbolisation.exists_rim_circle_open`: the circles.
* `Manifold3.Hyperbolisation.isRimmedCut_boundary`: the cut is rimmed.
-/

noncomputable section

open Set Metric Function Topology TopManifold
open scoped Real

namespace Manifold3.Hyperbolisation

/-- Each point of the boundary of a surface lies in an open arc of it. -/
theorem hasArcs_boundary {X : Type*} [TopologicalSpace X] :
    Port.HasArcs (boundary 2 X) := fun x => by
  obtain ⟨Ψ, hx⟩ := exists_chart_boundary (n := 1) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hx)
  let L : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) := ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).symm
  set Φ := OpenPartialHomeomorph.univBall (Ψ x) r
  have hΦs : Φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hΦt : Φ.target = ball (Ψ x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hsrc : (Φ.trans Ψ.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, hΦs, univ_inter]
    exact eq_univ_of_forall fun y => hball (hΦt ▸ Φ.map_source (hΦs ▸ mem_univ y))
  refine ⟨Φ.trans Ψ.symm ∘ L,
    ((Φ.trans Ψ.symm).isOpenEmbedding hsrc).comp L.isOpenEmbedding, L.symm 0, ?_⟩
  simp [Φ, OpenPartialHomeomorph.univBall_apply_zero, Ψ.left_inv hx]

/-- **Collars keep the boundary.** -/
theorem collar_mem_boundary_iff {X : Type} [TopologicalSpace X] (T : Canon.TwoSidedCut X)
    (y : T.surface) (t : ℝ) : T.collar (y, t) ∈ boundary 3 X ↔ (y : X) ∈ boundary 3 X := by
  let e : (T.surface × ℝ) ≃ₜ (T.surface × ℝ) :=
    (Homeomorph.refl _).prodCongr (Homeomorph.addRight t)
  have h1 := mem_boundary_iff_of_isOpenEmbedding (n := 3)
    (T.isOpenEmbedding.comp e.isOpenEmbedding) (y, 0)
  have h2 := mem_boundary_iff_of_isOpenEmbedding (n := 3) T.isOpenEmbedding (y, 0)
  rw [show (T.collar ∘ e) (y, 0) = T.collar (y, t) by simp [e]] at h1
  rw [h1, ← h2, T.collar_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S H : Set E}

/-- The surface of a band is compact in the polyhedron. -/
theorem IsPolyhedralBand.isCompact_preimage (hb : IsPolyhedralBand A S H) :
    IsCompact (Subtype.val ⁻¹' S : Set A) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 (hb.surface_subset.trans hb.subset)]
  exact Canon.GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron

/-- **The collar of a band as a cut**, with the half band over the heights from `0` to `1`. -/
theorem IsPolyhedralBand.exists_cut (hb : IsPolyhedralBand A S H) :
    ∃ T : Canon.TwoSidedCut A, T.surface = Subtype.val ⁻¹' S ∧
      Subtype.val '' (T.collar '' {p | p.2 ∈ Icc (0 : ℝ) 1}) = H := by
  obtain ⟨c, hc, hc0, hcH⟩ := hb.exists_collar
  exact ⟨⟨Subtype.val ⁻¹' S, c, hb.isCompact_preimage, hc, hc0⟩, rfl, hcH⟩

/-- **The rim consists of circles**, each open in it. -/
theorem exists_rim_circle_open (hb : IsPolyhedralBand A S H) {z : A}
    (hz : z ∈ (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A) :
    ∃ e : C(Circle, A), IsEmbedding e ∧
      range e = connectedComponentIn ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A) z ∧
      ∃ U, IsOpen U ∧ range e = (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A ∩ U := by
  set S₁ : Set A := Subtype.val ⁻¹' S
  have hS : IsTopologicalManifold 2 S₁ := hb.witness.2.2.2.1
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 hb.isCompact_preimage
  have : CompactSpace (boundary 2 S₁) :=
    isCompact_iff_compactSpace.1
      (isClosed_boundary_of_forall_exists_chart hS.toOther.exists_chart).isCompact
  set R : Set A := S₁ ∩ boundary 3 A
  let φ : boundary 2 S₁ ≃ₜ R :=
    { toFun := fun w => ⟨w.1.1, w.1.2, (hb.witness.1.mem_boundary_subtype_iff _).1 w.2⟩
      invFun := fun w => ⟨⟨w.1, w.2.1⟩, (hb.witness.1.mem_boundary_subtype_iff _).2 w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : CompactSpace R := φ.compactSpace
  obtain ⟨hopen, ⟨h⟩⟩ :=
    (hasArcs_boundary.of_homeomorph φ).connectedComponent_circle (⟨z, hz⟩ : R)
  obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1 hopen.2
  have hr : range (fun u => ((h.symm u : R) : A)) =
      Subtype.val '' connectedComponent (⟨z, hz⟩ : R) := by
    refine (h.symm.surjective.range_comp
      fun w : connectedComponent (⟨z, hz⟩ : R) => ((w : R) : A)).trans ?_
    exact (range_comp _ _).trans (congrArg (image Subtype.val) Subtype.range_coe)
  refine ⟨⟨fun u => ((h.symm u : R) : A), by fun_prop⟩,
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp h.symm.isEmbedding), ?_, U, hU, ?_⟩
  · rw [connectedComponentIn_eq_image hz]
    exact hr
  · refine hr.trans ?_
    rw [← hUc, Subtype.image_preimage_coe]

/-- A rim circle that is null-homotopic in the boundary lies in a disc of it, so if none does the
cut is rimmed. -/
theorem isRimmedCut_boundary (hA : IsTopologicalManifold 3 A) (hb : IsPolyhedralBand A S H)
    (T : Canon.TwoSidedCut A) (hT : T.surface = Subtype.val ⁻¹' S)
    (hdisc : ∀ G : ℂ → boundary 3 A, Canon.IsDiscMap G → ∀ z : boundary 3 A, (z : E) ∈ S →
      ¬ connectedComponentIn {w : boundary 3 A | (w : E) ∈ S} z ⊆ G '' closedBall 0 1) :
    IsRimmedCut T (boundary 3 A) where
  collar_mem := collar_mem_boundary_iff T
  circle z hz := by
    rw [hT] at hz ⊢
    exact exists_rim_circle_open hb hz
  essential e he heS hnull := by
    have hX : Canon.HasPlaneCharts (boundary 3 A) := by
      rw [boundary_eq_other_of_other hA.toOther]
      exact Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hA.toOther
    let e' : C(Circle, (univ : Set (boundary 3 A))) := ⟨fun u => ⟨e u, mem_univ _⟩, by fun_prop⟩
    obtain ⟨F, hF, -, hFe⟩ := Port.Chartwise.exists_disc_of_nullhomotopic e'
      (hnull.comp_right (⟨fun w => ⟨w, mem_univ w⟩, by fun_prop⟩ :
        C(boundary 3 A, (univ : Set (boundary 3 A)))))
    obtain ⟨G, hG, hGs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hX hF fun u hu v hv h => by
      have hu' := hFe ⟨u, hu⟩
      have hv' := hFe ⟨v, hv⟩
      exact congrArg Subtype.val
        (he.injective (hu'.symm.trans (h.trans hv')))
    have heS' : ∀ u, (e u : E) ∈ S := fun u => hT.le (heS u)
    refine hdisc G hG (e 1) (heS' 1) fun w hw => ?_
    -- the component is the circle
    have hmem : ((e 1 : boundary 3 A) : A) ∈ (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A :=
      ⟨heS' 1, (e 1).2⟩
    obtain ⟨f, hf, hfr, -⟩ := exists_rim_circle_open hb hmem
    have hin : ∀ u, ((e u : boundary 3 A) : A) ∈ range f := fun u =>
      hfr.ge ((isPreconnected_range (by fun_prop :
        Continuous fun u => ((e u : boundary 3 A) : A))).subset_connectedComponentIn
        (F := (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A) ⟨1, rfl⟩
        (range_subset_iff.2 fun u => ⟨heS' u, (e u).2⟩) ⟨u, rfl⟩)
    have hwf : (w : A) ∈ range f := hfr.ge <|
      ((isPreconnected_connectedComponentIn (F := {w : boundary 3 A | (w : E) ∈ S})
        (x := e 1)).image Subtype.val continuous_subtype_val.continuousOn
        ).subset_connectedComponentIn (x := ((e 1 : boundary 3 A) : A))
        (F := (Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A)
        ⟨e 1, mem_connectedComponentIn (heS' 1), rfl⟩
        (by
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨connectedComponentIn_subset {w : boundary 3 A | (w : E) ∈ S} _ hv, v.2⟩)
        ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := hwf
    let k : Circle → Circle := fun u => hf.toHomeomorph.symm ⟨(e u : A), hin u⟩
    have hfk : ∀ u, f (k u) = (e u : A) := fun u =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨(e u : A), hin u⟩)
    obtain ⟨u, hu⟩ := Port.surjective_of_injective_circle
      (hf.toHomeomorph.symm.continuous.comp
        ((by fun_prop : Continuous fun u => (e u : A)).subtype_mk _))
      (fun u u' h => he.injective (Subtype.ext (by rw [← hfk u, ← hfk u']; exact congrArg f h))) v
    have hwe : w = e u := Subtype.ext (hv.symm.trans ((congrArg f hu).symm.trans (hfk u)))
    obtain ⟨x, hx, hxw⟩ := hGs.ge ⟨u, u.2, (hFe u).trans hwe.symm⟩
    exact ⟨x, sphere_subset_closedBall hx, hxw⟩

end Manifold3.Hyperbolisation

end
