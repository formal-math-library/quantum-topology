/-
The spaces of stable curves are connected.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.Structures.EveryCurve

/-!
# Connectedness of the spaces of stable curves

The smooth curves of a stable type form a path connected dense set, so the space of stable curves
is connected, and so are the spaces of Deligne–Mumford data.

## Main results

* `StableMappingClass.Recon.connectedSpace_moduli`.
* `StableMappingClass.Recon.connectedSpace_space`.
-/

open Set ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **The space of stable curves of a stable type is connected.** -/
theorem connectedSpace_moduli {g n : ℕ} (h : 2 < 2 * g + n) :
    ConnectedSpace (StableNodalCurve.Moduli g n) := by
  have hset : (StableNodalCurve.compactificationDivisor g n)ᶜ =
      {x : StableNodalCurve.Moduli g n |
        ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} :=
    Set.ext fun _ => notMem_compactificationDivisor_iff
  have hc := (isPathConnected_compl_compactificationDivisor (G := g) (n := n) (by omega))
  rw [hset] at hc
  exact connectedSpace_iff_univ.2
    (((dense_smooth exists_modelFamily).closure_eq) ▸ hc.isConnected.closure)

/-- **The spaces of Deligne–Mumford data are connected.** -/
theorem connectedSpace_space {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    {g n : ℕ} (h : 2 < 2 * g + n) : ConnectedSpace (M.space g n) := by
  have := connectedSpace_moduli h
  obtain ⟨e, -⟩ := exists_moduliHomeomorph hM
  exact (e g n).symm.surjective.connectedSpace (e g n).symm.continuous

end StableMappingClass.Recon
