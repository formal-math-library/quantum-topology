/-
A compressible boundary gives a disc with essential rim.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# A compressible boundary and discs with essential rim

In a polyhedral three-manifold a closed curve of the boundary that is null-homotopic in the whole
and not in the boundary gives, by the loop theorem, a disc with essential rim.

## Main results

* `NormalSurfaces.Haken.exists_essentialDisc`.
-/

open Set Geometry Topology
open Canon
open scoped unitInterval

namespace NormalSurfaces.Haken

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A closed curve of the boundary in an open set, null-homotopic in the whole and not in the
boundary, gives a piecewise linear disc with rim in the open set, essential in the boundary. -/
theorem exists_essentialDisc (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {V : Set E}
    (hV : IsOpen V)
    {γ : C(Circle, plBoundary 3 K.space)} (hγV : ∀ z, (γ z : E) ∈ V) (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Set.inclusion fun _ hx => hx.1, continuous_inclusion _⟩ :
      C(plBoundary 3 K.space, K.space)).comp γ).Nullhomotopic) :
    ∃ j, IsPLDiscIn K.space (plBoundary 3 K.space) j ∧
      (∀ x ∈ j '' plSphere 1, x ∈ V) ∧
      IsEssential (plBoundary 3 K.space) (ContinuousMap.id _) (j '' plSphere 1) := by
  classical
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  have hback : ∀ q ∈ plBall 2, e.symm q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := he.symm ▸ hq
      rwa [e.symm_apply_apply]
  let f : (Fin 2 → ℝ) → E := fun q =>
    if h : e.symm q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      (F ⟨e.symm q, h⟩).1 else 0
  have hfeq : ∀ q (h : e.symm q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      f q = (F ⟨e.symm q, h⟩).1 := fun q h => dif_pos h
  have hf : ContinuousOn f (plBall 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (F.continuous.comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun q : plBall 2 => hback q q.2))).congr fun q => (hfeq q (hback q q.2)).symm
  have hfX : MapsTo f (plBall 2) K.space := fun q hq => by
    rw [hfeq q (hback q hq)]
    exact Subtype.coe_prop _
  have hsph : ∀ z : Circle, e (Complex.orthonormalBasisOneI.repr (z : ℂ)) ∈ plSphere 1 :=
    fun z => hes ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z)))
  let c : C(Circle, plSphere 1) := ⟨fun z => ⟨_, hsph z⟩, by fun_prop⟩
  have hfc : ∀ z : Circle, f (c z) = (γ z).1 := fun z => by
    rw [hfeq _ (hback _ (plSphere_subset_plBall 1 (c z).2))]
    simp only [c, ContinuousMap.coe_mk, e.symm_apply_apply]
    rw [hF]
    rfl
  have hfrim : MapsTo f (plSphere 1) (plBoundary 3 K.space ∩ V) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hes.symm ▸ hq
    obtain ⟨z, rfl⟩ : ∃ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) = p :=
      ⟨⟨Complex.orthonormalBasisOneI.repr.symm p, mem_sphere_zero_iff_norm.2
          ((LinearIsometryEquiv.norm_map _ p).trans (mem_sphere_zero_iff_norm.1 hp))⟩,
        Complex.orthonormalBasisOneI.repr.apply_symm_apply p⟩
    exact ⟨(hfc z).symm ▸ (γ z).2, (hfc z).symm ▸ hγV z⟩
  obtain ⟨g, hg, hgX, hseg⟩ := exists_piecewiseAffine_singular_disc hK hX hV hf hfX hfrim
  have hgrim : ∀ w : plSphere 1, g w ∈ plBoundary 3 K.space ∩ V := fun w =>
    hseg w w.2 (right_mem_segment ℝ _ _)
  let ρ : C((plBoundary 3 K.space ∩ V : Set E), plBoundary 3 K.space) :=
    ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  obtain ⟨j, hj, hjR, hess⟩ := exists_isPLDiscIn_isEssential hK hX hV ρ hg hgX hgrim
    fun δ hδ hδnull => by
      refine hγ ?_
      obtain ⟨y, hy⟩ := hδnull.comp_left c
      refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
      have hcseg : ∀ q : I × Circle,
          (1 - (q.1 : ℝ)) • f (c q.2) + (q.1 : ℝ) • g (c q.2) ∈
            plBoundary 3 K.space ∩ V := fun q =>
        hseg _ (c q.2).2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
      have hcf : Continuous fun q : I × Circle => f (c q.2) :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict.comp (c.continuous.comp continuous_snd)
      have hcg : Continuous fun q : I × Circle => g (c q.2) :=
        (hg.1.mono (plSphere_subset_plBall 1)).domRestrict.comp (c.continuous.comp continuous_snd)
      exact ⟨{
        toFun := fun q => ⟨_, (hcseg q).1⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hcf).add
            ((continuous_subtype_val.comp continuous_fst).smul hcg)) _
        map_zero_left := fun z => Subtype.ext (by simp [hfc z])
        map_one_left := fun z => by
          show _ = δ (c z)
          rw [hδ]
          exact Subtype.ext (by simp [ρ]) }⟩
  have hrimV : ∀ x ∈ j '' plSphere 1, x ∈ V := fun x hx => (hjR hx).2
  refine ⟨j, ⟨hj.isPiecewiseAffineOn, hj.injOn, hj.mapsTo, hj.inter_plBoundary,
    fun x hx => (hjR hx).1⟩, hrimV, fun x hx => (hjR hx).1, hess⟩

end NormalSurfaces.Haken
