/-
The boundary lies in hyperplanes of the charts with node parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreSpanning
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus

/-!
# The boundary in charts

The charts with node parameters form an atlas of a space of Deligne–Mumford data which has its
integral and in which the boundary lies, chart by chart, in the hyperplanes where a parameter of a
node vanishes.

## Main results

* `exists_isOrbifoldAtlas_space_hyperplanes`.
-/

open Set Topology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **An atlas in which the boundary is covered by hyperplanes.** -/
theorem exists_isOrbifoldAtlas_space_hyperplanes {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n) (hd : 3 * g + n - 3 ≠ 0) :
    ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n)) (weight : M.space g n → ℕ)
      (chart : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n))
      (h : IsOrbifoldAtlas weight chart), M.integral g n = h.integral ∧
        IsHyperplaneCovered chart (M.toModularGluingData.boundary g n) := by
  obtain ⟨e, hrel, hsep, hnonsep, -, -, hint, -⟩ := hM
  obtain ⟨hT, hC, weight, chart, h, hi, hP⟩ := exists_isOrbifoldAtlas_space_of (e g n) hd
    (hint g n hs)
    (P := fun c => ∃ (m : ℕ) (l : Fin m → (Fin (3 * g + n - 3) → ℂ) →L[ℂ] ℂ), (∀ k, l k ≠ 0) ∧
      ∀ v ∈ c.source, (∀ k, l k v ≠ 0) → ∀ C, StableNodalCurve.Moduli.mk C = c.toFun v →
        C.nodes = 0)
    fun C => by
      obtain ⟨c, l, hc0, hcard, hfam, hlifts, hl, -, hnodes, -⟩ := exists_nodeChart hs C
      refine ⟨c, hc0, hcard, hfam, hlifts, C.nodes, l, fun k h0 => ?_, fun v hv hne C' hC' => ?_⟩
      · obtain ⟨v, hv⟩ := hl (Pi.single k 1)
        simpa [h0] using congrFun hv k
      · rw [hnodes v hv C' hC', Nat.card_eq_zero]
        exact Or.inl ⟨fun k => hne k.1 k.2⟩
  refine ⟨hT, hC, weight, chart, h, hi, fun p _ => ?_⟩
  obtain ⟨c, ⟨m, l, hl, hsm⟩, hpc⟩ := hP p
  rw [hpc]
  refine ⟨1, m, fun k => (l k).toLinearMap, one_pos,
    fun k h0 => hl k (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v),
    fun v hv _ hvb => ?_⟩
  by_contra hno
  obtain ⟨C, hC⟩ := exists_mk_eq (c.toFun v)
  refine nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep ?_ (hsm v hv (not_exists.1 hno) C hC)
  rw [hC]
  exact hvb

end StableMappingClass.Recon
