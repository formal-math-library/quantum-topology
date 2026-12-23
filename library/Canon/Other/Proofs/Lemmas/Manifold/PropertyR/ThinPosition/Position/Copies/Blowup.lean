import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Basic

/-!
# The blown-up domain of a carried surgery sphere

Let a map of the three-sphere carry the trace of a surgery sphere onto that of another one with
the same tube, and in the tube carry each strip over a mark to the strip over another mark. Then
the blown-up domain of the first sphere, followed by the map, serves the second as well. So all
parallel copies of a sphere share one domain, on whose boundary circles their maps agree.

## Main definitions

* `Canon.PropertyR.SurgerySphere.Blowup.carried`
* `Canon.PropertyR.SurgerySphere.ParallelCopies.blowup`: the parallel copies on one domain

## Main results

* `Canon.PropertyR.SurgerySphere.Blowup.carried_toSphere`,
  `Canon.PropertyR.SurgerySphere.Blowup.carried_toSphere_frontier`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

namespace Blowup

variable {K : Knot} {S : SurgerySphere K} (B : S.Blowup)

/-- The blown-up domain carried to a sphere with the same tube whose trace is the image of the
trace: the domain and the holes are the same, the marks being renamed. -/
def carried (T : SurgerySphere K) (e : Circle ≃ Circle) (P : SphereThree → SphereThree)
    (htube : T.tube = S.tube) (hmarks : ∀ v, v ∈ T.marks ↔ e.symm v ∈ S.marks)
    (hPc : Continuous P) (hPi : Injective P)
    (hd : ∀ p ∉ coreCircle S.tube, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P p)
    (hP : ∀ u ∈ S.marks, ∀ z, ∀ r : ℝ, 0 ≤ r →
      P (S.tube (z, (r : ℂ) * u)) = S.tube (z, (r : ℂ) * (e u : Circle)))
    (hplanar : T.planar = P '' S.planar) : T.Blowup where
  domain := B.domain
  toSphere := P ∘ B.toSphere
  rim v := B.rim (e.symm v)
  hole v := B.hole (e.symm v)
  isCompact_domain := B.isCompact_domain
  exists_immersion := exists_immersion_comp S B
    (fun p hp => ⟨(hd p hp).contMDiffAt, (bijective_differential (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (hd p hp) (by simp)).1⟩)
    fun u hu => ⟨e u, hP u hu⟩
  mapsTo_trace w hw := hplanar ▸ mem_image_of_mem P (B.mapsTo_planar hw)
  isEmbedding_interior := by
    have : CompactSpace SphereThree :=
      isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
    exact (hPc.isClosedEmbedding hPi).isEmbedding.comp B.isEmbedding_interior
  surjOn_trace := by
    rw [hplanar]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, rfl⟩ := B.surjOn_planar hp
    exact ⟨w, hw, rfl⟩
  rim_isOpenEmbedding v hv := B.rim_isOpenEmbedding _ ((hmarks v).1 hv)
  rim_mem_iff v hv := B.rim_mem_iff _ ((hmarks v).1 hv)
  rim_mem_interior_iff v hv := B.rim_mem_interior_iff _ ((hmarks v).1 hv)
  toSphere_wrap v hv z r hr := by
    have hu := (hmarks v).1 hv
    rw [comp_apply, B.toSphere_rim _ hu z r hr, hP _ hu z r hr.1, e.apply_symm_apply, htube]
  frontier_eq := by
    rw [B.frontier_eq]
    ext w
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, hu, h⟩ => ⟨e u, (hmarks _).2 ((e.symm_apply_apply u).symm ▸ hu), ?_⟩,
      fun ⟨v, hv, h⟩ => ⟨_, (hmarks v).1 hv, h⟩⟩
    rwa [e.symm_apply_apply]
  rim_inj v hv v' hv' z z' h :=
    e.symm.injective (B.rim_inj _ ((hmarks v).1 hv) _ ((hmarks v').1 hv') z z' h)
  compl_domain := by
    rw [B.compl_domain]
    ext w
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, hu, h⟩ => ⟨e u, (hmarks _).2 ((e.symm_apply_apply u).symm ▸ hu), ?_⟩,
      fun ⟨v, hv, h⟩ => ⟨_, (hmarks v).1 hv, h⟩⟩
    rwa [e.symm_apply_apply]
  isPreconnected_hole v hv := B.isPreconnected_hole _ ((hmarks v).1 hv)

variable {T : SurgerySphere K} {e : Circle ≃ Circle} {P : SphereThree → SphereThree}
  {htube : T.tube = S.tube}
  {hmarks : ∀ v, v ∈ T.marks ↔ e.symm v ∈ S.marks} {hPc : Continuous P} {hPi : Injective P}
  {hd : ∀ p ∉ coreCircle S.tube, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P p}
  {hP : ∀ u ∈ S.marks, ∀ z, ∀ r : ℝ, 0 ≤ r →
    P (S.tube (z, (r : ℂ) * u)) = S.tube (z, (r : ℂ) * (e u : Circle))}
  {hplanar : T.planar = P '' S.planar}

theorem carried_toSphere :
    (B.carried T e P htube hmarks hPc hPi hd hP hplanar).toSphere = P ∘ B.toSphere :=
  rfl

/-- On the boundary circles the two maps agree. -/
theorem carried_toSphere_frontier {w : ℂ} (hw : w ∈ frontier B.domain) :
    (B.carried T e P htube hmarks hPc hPi hd hP hplanar).toSphere w = B.toSphere w := by
  obtain ⟨u, hu, z, rfl⟩ := mem_iUnion₂.1 (B.frontier_eq.subset hw)
  rw [carried_toSphere, comp_apply, B.toSphere_rim u hu z 0 ⟨le_rfl, one_pos⟩, hP u hu z 0 le_rfl]
  simp

end Blowup

namespace ParallelCopies

variable {K : Knot} {S : SurgerySphere K} (C : S.ParallelCopies) (B : S.Blowup) (t : ℝ)

/-- The blown-up domain of a sphere serves its copy at time `t`, followed by the push. -/
def blowup : (C.copy t).Blowup :=
  B.carried (C.copy t) (C.turn t).toEquiv (C.push t) rfl (fun _ => Finset.mem_map_equiv)
    (C.continuous_push_apply t) (C.injective_push t) (fun _ hp => C.isLocalDiffeomorphAt_push t hp)
    (fun u _ z _ hr => C.push_tube_ray t z u hr) (C.planar_copy t)

end ParallelCopies

end Canon.PropertyR.SurgerySphere
