import Canon.Published3.ThreeDIndex.RegularIdealTriangulation
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Quadruples

/-!
# Triangulations of the canonical cells

The proof of the invariance of the 3D index triangulates a canonical cell by quadruples of cusps.
Such a family of quadruples is a regular ideal triangulation of the cell with a positive order of
the vertices of each tetrahedron.

## Main results

* `Published3.Links.QuadrupleTriangulation.isQuadrupleTriangulation_iff`
-/

open Set SpineCalculus SpineCalculus.EpsteinPenner Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups

namespace Published3.Links.QuadrupleTriangulation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- **Quadruple triangulations** of a cell are its regular ideal triangulations with a positive
order of the vertices of each tetrahedron. -/
theorem isQuadrupleTriangulation_iff (x : SiteCells.Space) (R : Finset (Fin 4 → CuspSite hΓ g)) :
    IsQuadrupleTriangulation h hk x R ↔
      IsRegularIdealTriangulation (cellPoints (hΓ := hΓ) h hk x)
          ((fun t : Fin 4 → CuspSite hΓ g => cuspPoint hΓ g '' range t) '' R) ∧
        (∀ t ∈ R, IsPositiveTetrahedron fun i => cuspPoint hΓ g (t i)) ∧
        InjOn (fun t : Fin 4 → CuspSite hΓ g => cuspPoint hΓ g '' range t) R := by
  have hpos (t : Fin 4 → CuspSite hΓ g) :
      IsPositiveTetrahedron (fun i => cuspPoint hΓ g (t i)) ↔ 0 < coneDet fun i => (t i).vec :=
    isPositiveTetrahedron_iff_coneDet_pos (fun i => (vec_cuspSite_mem _).1)
      (fun i => (vec_cuspSite_mem _).2.1) fun i => (vec_cuspSite_mem _).2.2
  have hset : image kleinPoint '' ((fun t : Fin 4 → CuspSite hΓ g => cuspPoint hΓ g '' range t) ''
      R) = {F | ∃ t ∈ R, F = kleinPoint '' range fun i => cuspPoint hΓ g (t i)} := by
    ext F
    simp [← range_comp, Function.comp_def, eq_comm]
  rw [IsRegularIdealTriangulation, hset]
  constructor
  · intro hR
    exact ⟨hR.regular, fun t ht => (hpos t).2 (hR.pos t ht), fun t ht t' ht' e =>
      hR.eq_of_range t ht t' ht' ((cuspPoint_injective h).image_injective e)⟩
  · rintro ⟨hreg, hR, hinj⟩
    refine ⟨fun t ht i => ?_, fun t ht => (hpos t).1 (hR t ht),
      fun t ht t' ht' e => hinj ht ht' (congrArg _ e), hreg⟩
    obtain ⟨-, ω, -, e⟩ := hreg
    obtain ⟨f, -, hF, -⟩ := e.subset ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvt⟩ : sitePoint (t i) ∈ kleinPoint '' cellPoints (hΓ := hΓ) h hk x :=
      (hF.subset (mem_image_of_mem _ (mem_range_self i))).1
    exact sitePoint_injective h hvt ▸ hv

end Published3.Links.QuadrupleTriangulation
