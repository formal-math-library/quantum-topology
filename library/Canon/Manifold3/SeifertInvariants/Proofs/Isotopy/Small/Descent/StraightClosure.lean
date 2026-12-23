/-
A bottom circle carried onto a circle of fewer crossings.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Remap
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Switch

/-!
# A carried bottom circle

If an isotopy of the sides carries the bottom circle onto a loop homotopic to a circle with fewer
crossings, the blocks moved by the isotopy have a bottom circle with fewer crossings.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step_of_carried_bottom`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- **A carried bottom circle lowers the crossings.** If an isotopy of the sides carries a loop
once round the bottom circle to one homotopic to a simple circle with fewer crossings, then moved
blocks have a framed bottom disc with fewer crossings. -/
theorem exists_step_of_carried_bottom (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hL : ∃ g, Surface.IsOfType L g 0 0) (hDF : X.IsFramed D F) {g : M ≃ₜ M}
    (hg : IsSideIsotopy L A A' g) {θ : ℝ → L} (hθ : Continuous θ) (hθp : Periodic θ 1)
    (hθi : ∀ s t, θ s = θ t → ∃ j : ℤ, t = s + j) (hθD : D ∩ L = range fun t => (θ t : M))
    {γ' γ₁ : ℝ → L} (hγ' : Continuous γ') (hγ'p : Periodic γ' 1)
    (hγ'i : ∀ s t, γ' s = γ' t → ∃ j : ℤ, t = s + j) (hγ₁ : ∀ t, (γ₁ t : M) = g (θ t))
    (hhom : Surface.LoopHomotopic γ' γ₁)
    (hlt : (Subtype.val '' range γ' ∩ E).encard < (D ∩ E ∩ L).encard) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  have hc : Continuous γ₁ := continuous_induced_rng.2 <|
    (g.continuous.comp (continuous_subtype_val.comp hθ)).congr fun t => (hγ₁ t).symm
  have hD : g '' D ∩ L = range fun t => (γ₁ t : M) := by
    conv_lhs => rw [← hg.image_level, ← image_inter g.injective, hθD, ← range_comp]
    simp only [hγ₁, comp_def]
  obtain ⟨D', F', hfr, hsub⟩ := (X.remap g hg).exists_framed_of_loopHomotopic hL (hDF.remap hg) hc
    (fun t => Subtype.ext (by rw [hγ₁, hγ₁, hθp]))
    (fun s t h => hθi s t (Subtype.ext (g.injective (by rw [← hγ₁, ← hγ₁, h])))) hD
    hγ' hγ'p hγ'i hhom
  exact ⟨_, D', F', hX.remap hg, X.coresIn_remap hg, hfr, (encard_le_encard
    (s := D' ∩ E ∩ L) (t := Subtype.val '' range γ' ∩ E) fun y hy =>
    ⟨hsub ⟨hy.1.1, hy.2⟩, hy.1.2⟩).trans_lt hlt⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
