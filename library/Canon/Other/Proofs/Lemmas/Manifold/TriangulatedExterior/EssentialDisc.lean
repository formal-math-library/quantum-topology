import Canon.Other.Proofs.Lemmas.Knot.Unknot.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveLine
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# A disc winding oddly in the exterior of an unknot

In a triangulated exterior of a tube about an unknot some curve once along the boundary torus
bounds a singular disc. The loop theorem, for the map of the torus to the line of the projective
plane, turns it into a piecewise-linear disc with rim essential for that map; on it the angle along
the torus has no continuous square root, that is, winds an odd number of times.

## Main results

* `Canon.Triangulation.exists_essential_disc`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

namespace Triangulation

/-- In a triangulated exterior of a tube about an unknot the rim of some properly embedded
piecewise-linear disc is essential for a map of the boundary to the projective plane which is
null-homotopic wherever a certain non-vanishing function has a square root; so this function has no
square root on the rim. -/
theorem exists_essential_disc {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hu : IsUnknotInSphere (tubeCore τ)) (T : Triangulation (knotExterior τ))
    (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hb : ∀ x : T.geometricComplex.space,
      (x : Fin T.numVertices → ℝ) ∈ plBoundary 3 T.geometricComplex.space ↔
        T.spaceHomeo x ∈ manifoldBoundary 3 (knotExterior τ)) :
    ∃ (θ : (Fin T.numVertices → ℝ) → ℂ)
      (ρ : C(plBoundary 3 T.geometricComplex.space, RealProjectivePlane))
      (j : (Fin 2 → ℝ) → Fin T.numVertices → ℝ),
      ContinuousOn θ (plBoundary 3 T.geometricComplex.space) ∧
      (∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0) ∧
      (∀ S, IsEssential (plBoundary 3 T.geometricComplex.space) ρ S →
        ¬ ∃ h, ContinuousOn h S ∧ ∀ x ∈ S, h x ^ 2 = θ x) ∧
      IsPLDiscIn T.geometricComplex.space (plBoundary 3 T.geometricComplex.space) j ∧
      IsEssential (plBoundary 3 T.geometricComplex.space) ρ (j '' plSphere 1) := by
  classical
  set X := T.geometricComplex.space
  set R := plBoundary 3 X
  let ψ := (hτ.exteriorTorusMap.continuous.isClosedEmbedding fun t u htu =>
    SolidTorus.boundaryMap_injective (hτ.isEmbedding.injective
      (congrArg Subtype.val htu))).isEmbedding.toHomeomorph
  have hM : manifoldBoundary 3 (knotExterior τ) = range hτ.exteriorTorusMap :=
    hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  let θc : C(R, Circle) :=
    ⟨fun x => (ψ.symm ⟨T.spaceHomeo ⟨x, x.2.1⟩, hM ▸ (hb ⟨x, x.2.1⟩).1 x.2⟩).1,
      (ψ.symm.continuous.comp ((T.spaceHomeo.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _)).fst⟩
  let θ : (Fin T.numVertices → ℝ) → ℂ := fun x => if h : x ∈ R then θc ⟨x, h⟩ else 1
  have hθ : ∀ x (h : x ∈ R), θ x = θc ⟨x, h⟩ := fun x h => dif_pos h
  have hθc : ContinuousOn θ R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp θc.continuous).congr fun x => (hθ x x.2).symm
  refine ⟨θ, RealProjectivePlane.line.comp θc, ?_⟩
  -- the singular disc
  obtain ⟨m, hm⟩ := hτ.exists_nullhomotopic_torusCurve hu
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hm
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  have hback : ∀ q ∈ plBall 2, e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := he.symm ▸ hq
      rwa [e.symm_apply_apply]
  let f : (Fin 2 → ℝ) → Fin T.numVertices → ℝ := fun q =>
    if h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      T.spaceHomeo.symm (F ⟨e.symm q, h⟩) else 0
  have hfeq : ∀ q (h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      f q = T.spaceHomeo.symm (F ⟨e.symm q, h⟩) := fun q h => dif_pos h
  have hf : ContinuousOn f (plBall 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (T.spaceHomeo.symm.continuous.comp (F.continuous.comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun q : plBall 2 => hback q q.2)))).congr fun q => (hfeq q (hback q q.2)).symm
  have hfX : MapsTo f (plBall 2) X := fun q hq => by
    rw [hfeq q (hback q hq)]
    exact Subtype.coe_prop _
  have hsph : ∀ z : Circle, e (Complex.orthonormalBasisOneI.repr (z : ℂ)) ∈ plSphere 1 :=
    fun z => hes ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z)))
  let c : C(Circle, plSphere 1) := ⟨fun z => ⟨_, hsph z⟩, by fun_prop⟩
  have hfc : ∀ z : Circle, ∃ hz : f (c z) ∈ R, θc ⟨f (c z), hz⟩ = z := fun z => by
    have hv : f (c z) = T.spaceHomeo.symm (hτ.exteriorTorusMap (torusCurve m 1 z)) := by
      rw [hfeq _ (hback _ (plSphere_subset_plBall 1 (c z).2))]
      simp only [c, ContinuousMap.coe_mk, e.symm_apply_apply]
      rw [hF]
      rfl
    have hz : f (c z) ∈ R := by
      rw [hv]
      refine (hb _).2 ?_
      rw [T.spaceHomeo.apply_symm_apply, hM]
      exact mem_range_self _
    refine ⟨hz, ?_⟩
    have he : (⟨T.spaceHomeo ⟨f (c z), hz.1⟩, hM ▸ (hb ⟨_, hz.1⟩).1 hz⟩ :
        range hτ.exteriorTorusMap) = ψ (torusCurve m 1 z) := by
      refine Subtype.ext (T.spaceHomeo.symm.injective ?_)
      rw [T.spaceHomeo.symm_apply_apply]
      exact Subtype.ext hv
    show (ψ.symm _).1 = z
    rw [he, ψ.symm_apply_apply]
    simp [torusCurve]
  have hfrim : MapsTo f (plSphere 1) (R ∩ univ) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hes.symm ▸ hq
    obtain ⟨z, rfl⟩ : ∃ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) = p :=
      ⟨⟨Complex.orthonormalBasisOneI.repr.symm p, mem_sphere_zero_iff_norm.2
          ((LinearIsometryEquiv.norm_map _ p).trans (mem_sphere_zero_iff_norm.1 hp))⟩,
        Complex.orthonormalBasisOneI.repr.apply_symm_apply p⟩
    exact ⟨(hfc z).1, mem_univ _⟩
  obtain ⟨g, hg, hgX, hseg⟩ := exists_piecewiseAffine_singular_disc
    T.finite_faces_geometricComplex hX isOpen_univ hf hfX hfrim
  have hgrim : ∀ w : plSphere 1, g w ∈ R ∩ univ := fun w =>
    hseg w w.2 (right_mem_segment ℝ _ _)
  -- the loop theorem
  let ρ : C((R ∩ univ : Set (Fin T.numVertices → ℝ)), RealProjectivePlane) :=
    (RealProjectivePlane.line.comp θc).comp
      ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential T.finite_faces_geometricComplex hX
    isOpen_univ ρ hg hgX hgrim fun δ hδ hnull => by
      refine RealProjectivePlane.not_nullhomotopic_line ?_
      obtain ⟨y, hy⟩ := hnull.comp_left c
      refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
      have hcseg : ∀ q : I × Circle,
          (1 - (q.1 : ℝ)) • f (c q.2) + (q.1 : ℝ) • g (c q.2) ∈ R ∩ univ := fun q =>
        hseg _ (c q.2).2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
      have hcf : Continuous fun q : I × Circle => f (c q.2) :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict.comp (c.continuous.comp continuous_snd)
      have hcg : Continuous fun q : I × Circle => g (c q.2) :=
        (hg.1.mono (plSphere_subset_plBall 1)).domRestrict.comp (c.continuous.comp continuous_snd)
      exact ⟨{
        toFun := fun q => ρ ⟨_, hcseg q⟩
        continuous_toFun := ρ.continuous.comp (Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hcf).add
            ((continuous_subtype_val.comp continuous_fst).smul hcg)) _)
        map_zero_left := fun z => by
          show RealProjectivePlane.line (θc ⟨_, _⟩) = _
          congr 1
          convert (hfc z).2 using 3
          simp
        map_one_left := fun z => by
          show ρ ⟨_, _⟩ = δ (c z)
          rw [hδ]
          congr 1
          ext1
          simp }⟩
  obtain ⟨hjR, hne⟩ := hess
  refine ⟨j, hθc, fun x hx => by rw [hθ x hx]; exact Circle.coe_ne_zero _, ?_,
    by simpa only [inter_univ] using hj, fun x hx => (hjR hx).1, hne⟩
  rintro S ⟨hS, hnS⟩ ⟨h, hh, hroot⟩
  have hval : ∀ x : S, h x ^ 2 = (θc ⟨x, hS x.2⟩ : ℂ) := fun x =>
    (hroot x x.2).trans (hθ _ (hS x.2))
  have hnorm : ∀ x : S, ‖h x‖ = 1 := fun x => by
    have := congrArg norm (hval x)
    rwa [norm_pow, Circle.norm_coe, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
  let r : C(S, Circle) := ⟨fun x => ⟨h x, mem_sphere_zero_iff_norm.2 (hnorm x)⟩,
    (continuousOn_iff_continuous_domRestrict.1 hh).subtype_mk _⟩
  refine hnS ?_
  convert RealProjectivePlane.nullhomotopic_line_comp_sq r using 1
  refine ContinuousMap.ext fun x => congrArg RealProjectivePlane.line (Subtype.ext ?_)
  exact (hval x).symm.trans (pow_two (h x))

end Triangulation

end Canon
