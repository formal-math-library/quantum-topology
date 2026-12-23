import Canon.Other.Proofs.Lemmas.Manifold.AnnulusDisc
import Canon.Other.Proofs.Manifold.HeegaardSplitting

/-!
# The solid torus as a handlebody

The disc with one hole is an annulus, so the solid torus is the handlebody of genus one.
-/

noncomputable section

open Metric Set Topology

namespace Canon.SolidTorus

theorem mem_discWithHoles_one {z : ℂ} : z ∈ discWithHoles 1 ↔ ‖z‖ ≤ 5 ∧ 1 ≤ ‖z - 3‖ := by
  simp [discWithHoles, dist_eq_norm]
  norm_num

/-- The solid torus is a handlebody of genus one. -/
theorem isHandlebody_one : IsHandlebody 1 SolidTorus := by
  obtain ⟨e⟩ := nonempty_homeomorph_annulus_prod
  have h : annulusRegion = discWithHoles 1 := Set.ext fun z => mem_discWithHoles_one.symm
  exact ⟨e.trans (Homeomorph.setCongr (by rw [standardHandlebody, h]))⟩

end Canon.SolidTorus

end
