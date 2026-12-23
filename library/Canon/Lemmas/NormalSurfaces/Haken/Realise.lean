/-
The surface of a two-sided candidate of the Haken test.
-/
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.NormalSurfaces.Crushing.FlatMainSlab
import Canon.Lemmas.NormalSurfaces.Haken.SurfaceTest
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Manifold3.TopologicalHaken

/-!
# The surface of a candidate

Connected coorientable coordinates without octagon are those of a connected two-sided surface
that is properly embedded in a closed space: the main part of the flat surface, whose collar is
given by the sides.  It is a sphere exactly when the Euler characteristic is two, which the test
on lists decides.

## Main results

* `NormalSurfaces.Haken.exists_surface_of_candidate`: the surface.
* `NormalSurfaces.Haken.nonempty_sphere_iff_of_candidate`: when it is a sphere.
* `NormalSurfaces.Haken.isWitness_of_injective`: an injective one is a witness.
-/

open Set Metric Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- **The surface of a candidate**: connected, properly embedded and two-sided, with the given
coordinates. -/
theorem exists_surface_of_candidate {τ : Type} [Finite τ] {g : TetrahedralGluing τ}
    (hb : TopManifold.boundary 3 g.space = ∅) {y : τ × Fin 10 → ℕ} (hy : IsFlatCoordinates g y)
    (hcon : g.IsConnectedCoordinates y) (hco : g.IsCoorientable y) :
    ∃ S : Set g.space, g.HasPieceCoordinates S y ∧ IsConnected S ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧ Manifold3.IsTwoSided S := by
  obtain ⟨ν, hν⟩ := hco
  have := g.t2Space_space
  have hS := hy.hasPieceCoordinates_flatMain
  have hconn : IsConnected (flatMain g y) :=
    isConnected_of_hasPieceCoordinates hS hcon fun t => by simp [hy.octagon]
  have := compactSpace_of_hasPieceCoordinates hS fun t => by simp [hy.octagon]
  obtain ⟨hc, -, h0, -⟩ := hy.isOpenEmbedding_mainCollar (η := 1 / 4) hν (by norm_num) (by norm_num)
  have hrange : (range fun z : flatMain g y => mainCollar g y ν (1 / 4) (z, 0)) = flatMain g y := by
    simp only [h0, Subtype.range_coe]
  choose e he using exists_planeChart_of_hasPieceCoordinates hS
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (flatMain g y) :=
    { atlas := univ
      chartAt := fun z => (e z).symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun z => ⟨he z, mem_univ _⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  refine ⟨flatMain g y, hS, hconn, ?_, ?_⟩
  · have h := TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
      (hrange.symm ▸ (isCompact_iff_compactSpace.2 inferInstance).isClosed)
    rwa [hrange] at h
  · have h := Manifold3.isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint
      (B := TopManifold.boundary 3 g.space) hc (by rw [hb]; exact disjoint_empty _)
    rwa [hrange] at h

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {y : Fin n × Fin 10 → ℕ} {S : Set g.space}

/-- **The surface of a candidate is a sphere exactly when its Euler characteristic is two.** -/
theorem nonempty_sphere_iff_of_candidate (hM : TopManifold.IsClosedManifold 3 g.space)
    (ho : octagonCount y = 0) (hcon : g.IsConnectedCoordinates y)
    (hS : g.HasPieceCoordinates S y) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ g.HasEulerCharacteristic y 2 :=
  (hS.nonempty_homeomorph_sphere_iff (g.hasNoReversedEdge_of_isClosedManifold hM)
    fun t => octagons_le_one (ho.le.trans zero_le_one) t).trans (and_iff_right hcon)

/-- **A surface of a passing list is a witness when it is injective**: in a closed space no
surface without boundary is a disc pushed into the boundary. -/
theorem isWitness_of_injective (hb : TopManifold.boundary 3 g.space = ∅) (h₁ : IsConnected S)
    (h₂ : TopManifold.IsProperSubmanifold 3 2 S) (h₃ : Manifold3.IsTwoSided S)
    (h₄ : ¬ Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h₅ : Manifold3.IsPi1Injective S) : Manifold3.IsPi1Haken.IsWitness S :=
  ⟨h₁, h₂, h₃, h₄, h₅, fun ⟨_, _, _, _, hend, _⟩ => by
    obtain ⟨z, hz⟩ := h₁.nonempty
    exact (eq_empty_iff_forall_notMem.1 hb) _ (hend ⟨z, hz⟩)⟩

end NormalSurfaces.Haken
