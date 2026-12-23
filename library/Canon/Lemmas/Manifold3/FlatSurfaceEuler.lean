/-
The Euler characteristics of closed locally flat surfaces of simply connected 3-manifolds.
-/
import Canon.Lemmas.Manifold3.FlatSeparation
import Canon.Lemmas.TopManifold.EulerBoundary

/-!
# Closed surfaces of simply connected 3-manifolds

A closed locally flat surface of a compact simply connected orientable 3-manifold without boundary
bounds a compact 3-manifold, so its Euler characteristic is even.  So it is no projective plane.

## Main results

* `TopManifold.even_eulerCharacteristic_of_simplyConnected`
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace TopManifold

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **A closed locally flat surface of a simply connected closed 3-manifold has even Euler
characteristic.** -/
theorem even_eulerCharacteristic_of_simplyConnected
    (hM : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)
    (μ : ROrientation ℤ 3 M) {S : Set M} (hS : IsClosed S) (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) :
    Even (eulerCharacteristic ↥S) := by
  obtain ⟨P, hP, hfr, hflat⟩ := exists_flatSide_of_simplyConnected hM hS h
  have hflat' : ∀ x ∈ frontier P, IsFlatSideAt 2 P x := fun x hx => hflat x (hfr ▸ hx)
  have hb : boundary 3 P = Subtype.val ⁻¹' frontier P := boundary_of_flatSide hM hflat'
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have hι : IsOpenEmbedding (fun x : ↥(boundary 3 P)ᶜ => (x.1 : M)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior (s := P)
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      have hy : (y.1 : M) ∉ frontier P := fun hy => y.2 (hb.ge hy)
      by_contra hi
      exact hy ⟨subset_closure y.1.2, hi⟩
    · exact ⟨⟨⟨x, interior_subset hx⟩, fun hx' => (hb.le hx').2 hx⟩, rfl⟩
  obtain ⟨ν, -⟩ := ROrientation.exists_map_eq _ hι μ
  have hχ := eulerCharacteristic_boundary_eq_two_mul (d := 2) (by decide)
    (isTopologicalManifold_of_flatSide hM hflat') ν
  let e : ↥(boundary 3 P) ≃ₜ ↥S :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (by
      rw [hb, Subtype.image_preimage_coe, hfr, inter_eq_right, ← hfr]
      exact hP.frontier_subset))
  rw [eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv] at hχ
  exact ⟨eulerCharacteristic P, hχ.trans (two_mul _)⟩

end TopManifold
