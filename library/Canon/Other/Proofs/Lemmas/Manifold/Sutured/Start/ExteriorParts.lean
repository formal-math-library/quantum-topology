import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The parts of the exterior of a knot

The edge of the exterior of an adapted tube is a torus, all of it in `R₊`, so both parts have
Euler characteristic zero.

## Main results

* `Canon.Sutured.IsSurfaceExterior.rPlus_eq`
* `Canon.Sutured.IsSurfaceExterior.eulerCharacteristic_rPlus`
* `Canon.Sutured.IsSurfaceExterior.balanced`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The whole edge is `R₊`. -/
theorem rPlus_eq (hX : IsSurfaceExterior F τ E φ) : E.rPlus = E.edge :=
  subset_antisymm (fun _ h => h.1) fun x h => ⟨h, by rw [hX.sign_eq]; norm_num⟩

/-- The part `R₊`, a torus, has Euler characteristic zero. -/
theorem eulerCharacteristic_rPlus (hX : IsSurfaceExterior F τ E φ) :
    eulerCharacteristic E.rPlus = 0 := by
  let f : Circle × Circle → SphereThree := fun p => toSphereThree (τ (p.1, p.2))
  have hf : IsEmbedding f := ((isOpenEmbedding_toSphereThree.comp
    hX.isOpenEmbedding).isEmbedding.comp
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  have hrange : range f = E.rPlus := by
    rw [hX.rPlus_eq, hX.edge_eq]
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨z, u⟩, rfl⟩
      exact ⟨(z, u), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(z, ⟨w, hw⟩), rfl⟩
  have h := isSurfaceOfType_circle_prod.hasEulerChar_compl (∅ : Finset (Circle × Circle))
  have h' := h.of_homeomorph (((Homeomorph.setCongr (t := univ) (by simp)).trans
    (Homeomorph.Set.univ _)).trans (hf.toHomeomorph.trans (Homeomorph.setCongr hrange)))
  rw [h'.eulerCharacteristic_eq]
  simp

/-- The two parts of the edge have the same Euler characteristic. -/
theorem balanced (hX : IsSurfaceExterior F τ E φ) :
    eulerCharacteristic E.rPlus = eulerCharacteristic E.rMinus := by
  have : IsEmpty E.rMinus := ⟨fun ⟨x, _, h⟩ => by rw [hX.sign_eq] at h; norm_num at h⟩
  rw [hX.eulerCharacteristic_rPlus, hasEulerChar_of_isEmpty.eulerCharacteristic_eq]

end Canon.Sutured.IsSurfaceExterior

end
