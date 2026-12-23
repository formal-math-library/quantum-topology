/-
Smooth families of complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Structure

/-!
# Smooth families of complex structures

A family of complex structures with parameters in a finite-dimensional space is smooth when
its Beltrami coefficient relative to a fixed structure is.  A family of pointed curves is
smooth when its structures and the coordinates at its points are.

## Main definitions

* `FarTopology.ConformalBlocks.ComplexStructure.IsSmoothFamily`: smooth families of structures.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.isSmoothFamily_of_coefficient`.
-/

open BordismB Complex Set Filter Topology Function
open StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- A family of complex structures is **smooth** when near every parameter and point some
coordinates of the structures depend smoothly on parameter and point. -/
def IsSmoothFamily (C : P → ComplexStructure S) : Prop :=
  ∀ p x, ∃ (z : P → S.carrier → ℂ), ∃ U ∈ 𝓝 (p, x),
    ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) U ∧
      (∀ q, (C q).IsHolomorphicOn (z q) {y | (q, y) ∈ U}) ∧
      Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z p) x)

/-- A constant family of structures is smooth. -/
theorem isSmoothFamily_const (C : ComplexStructure S) :
    IsSmoothFamily (fun _ : P => C) := fun p x => by
  refine ⟨fun _ => C.preferredChart x, univ ×ˢ (C.preferredChart x).source,
    prod_mem_nhds univ_mem ((C.preferredChart x).open_source.mem_nhds
      (C.mem_preferredChart_source x)), ?_, fun q y hy => ?_, ?_⟩
  · exact (C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) x)).comp contMDiffOn_snd
      fun q hq => hq.2
  · exact mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C.Curve) x) hy.2
  · exact bijective_coordinateDifferential_of_preservesAt
      (C.preservesAt_chart _ (chart_mem_atlas ℂ (M := C.Curve) x) x
        (C.mem_preferredChart_source x))

/-- Smooth families pull back along smooth maps of parameters. -/
theorem IsSmoothFamily.comp {C : P → ComplexStructure S} (hC : IsSmoothFamily C) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → P} (hg : ContDiff ℝ ∞ g) :
    IsSmoothFamily fun q => C (g q) := fun q x => by
  obtain ⟨z, U, hU, hs, hh, hb⟩ := hC (g q) x
  have hG : ContMDiff (𝓘(ℝ, Q).prod (𝓡 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      fun a : Q × S.carrier => (g a.1, a.2) :=
    (hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨fun a => z (g a), (fun a : Q × S.carrier => (g a.1, a.2)) ⁻¹' U,
    hG.continuous.continuousAt hU, hs.comp hG.contMDiffOn fun a ha => ha, fun a => hh (g a), hb⟩

/-- **Structures with smooth coefficient form a smooth family.** -/
theorem isSmoothFamily_of_coefficient [FiniteDimensional ℝ P] {C₀ : ComplexStructure S}
    {M : P → atlas ℂ C₀.Curve → ℂ → ℂ} (hM : ∀ p, IsBeltramiField (M p))
    (hs : Beltrami.IsSmoothFamilyOn M univ) {C : P → ComplexStructure S}
    (hC : ∀ p (e : atlas ℂ C₀.Curve),
      EqOn (coefficientOf (C₀.change (C p)) e) (M p e) (C₀.carrierChart e).target) :
    IsSmoothFamily C := fun p x => by
  obtain ⟨f, U, hUo, hpU, hsm, hU⟩ := exists_solvesBeltrami_family hM hs p x
  refine ⟨f, U, hUo.mem_nhds hpU, hsm, fun q y hy => ?_,
    bijective_coordinateDifferential_of_preservesAt (hU _ hpU).2.1⟩
  refine (mdifferentiableAt_iff_of_eqOn (hC q) ?_).2 (hU _ hy).1
  exact ((hsm.contMDiffAt (hUo.mem_nhds hy)).comp y
    (f := fun y' : S.carrier => (q, y'))
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)

end ComplexStructure

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The structures of a smooth family of pointed curves form a smooth family. -/
theorem IsSmoothFamily.structureFamily {c : P → PointedCurve S m} (hc : IsSmoothFamily c) :
    ComplexStructure.IsSmoothFamily fun p => (c p).complexStructure :=
  hc.1

/-- A family of pointed curves is smooth when its structures are and near each of the points its
coordinates are. -/
theorem isSmoothFamily_of_structureFamily {c : P → PointedCurve S m}
    (h : ComplexStructure.IsSmoothFamily fun p => (c p).complexStructure)
    (hi : ∀ p i, ∃ U ∈ 𝓝 (p, (c p).point i), (∀ q ∈ U, q.2 ∈ (c q.1).coordDomain i) ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : P × S.surface.carrier => (c q.1).coord i q.2) U) :
    IsSmoothFamily c :=
  ⟨h, hi⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
