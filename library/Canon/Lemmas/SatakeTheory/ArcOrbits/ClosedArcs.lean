import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OpenCell
import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits

/-!
# The arcs in the closure of an orbit

Let `l` and `m` be dominant cocharacters, and `n` an arc in the unipotent radical.  The class of
`t^(-m) n t^(m + l)` lies in the closure of the orbit of `t^l` under all arcs exactly when
`t^(-m) n t^m` is an arc.

## Main results

* `HopfAlgebra.BorelTorus.mem_range_of_mul_loopPoint_mem`
* `HopfAlgebra.BorelTorus.mem_closure_arcOrbit_iff_isDeep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PositiveGradedBialgebra
open Multiplicative (ofAdd)

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] (hH : IsReductive k H) [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {l : X →+ ℤ} (hl : P.IsDominant l)

include hH hl

omit [P.radical.IsHopfIdeal k] in
/-- A loop in the unipotent radical that keeps `t^l` in the closure of its orbit under all arcs is
an arc. -/
theorem mem_range_of_mul_loopPoint_mem {v : LoopGroup k H k}
    (hv : ∀ a ∈ P.radical, v.val.ofConv a = 0)
    (h : loopQuotientPoint k H (.of k k) (v * P.loopPoint l) ∈ closure (P.arcOrbit l)) :
    v ∈ (ArcGroup.toLoopGroup k H k).range := by
  have := hH.1
  have := hH.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, d, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hH
  have hdom := (isDominant_iff hev hpos).1 hl
  rw [arcOrbit_eq_image_arcCell hev htor, V.closure_image_arcCell b hsurj hdom hgen hμ,
    WeightRep.mem_image_loopQuotientPoint_iff (D.schubertUnion_mul_mem b l),
    loopPoint_eq_tpow hev htor] at h
  refine D.unipotentGE_zero_le_range b (V.mem_unipotentGE_zero_of_mul_tpow_mem b hsurj hdom ?_ h)
  have hv' : v ∈ {n : LoopGroup k H k | ∀ a ∈ F.radicalIdeal b, n.val.ofConv a = 0} :=
    fun a ha => hv a (hrad ▸ ha)
  rwa [D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos] at hv'

/-- **The part of the closure of the orbit of all arcs in the semi-infinite orbit.** -/
theorem mem_closure_arcOrbit_iff_isDeep {m : X →+ ℤ} (hm : P.IsDominant m)
    {n : Points k (H ⧸ P.radical) (PowerSeries k)} :
    loopQuotientPoint k H (.of k k) ((P.loopPoint m)⁻¹ * P.arcLoop (R := .of k k) (m + l) n) ∈
      closure (P.arcOrbit l) ↔ IsDeep P.radicalGrading m n := by
  have h₁ : P.arcLoop (R := .of k k) m 1 = P.loopPoint m := by
    rw [arcLoop_ground, map_one, map_one, one_mul]
  set v := (P.arcLoop (R := .of k k) m 1)⁻¹ * P.arcLoop (R := .of k k) m n with hv
  have h₂ : (P.loopPoint m)⁻¹ * P.arcLoop (R := .of k k) (m + l) n = v * P.loopPoint l := by
    rw [hv, h₁, arcLoop_ground, arcLoop_ground, loopPoint_add]
    simp only [mul_assoc]
  have h₃ : IsDeep P.radicalGrading m n ↔ v ∈ (ArcGroup.toLoopGroup k H k).range := by
    have h := loopTorsorClass_arcLoop_eq_iff (R := .of k k) hH hm (n := 1) (n' := n)
    rw [inv_one, one_mul] at h
    rw [← h, SatakeTheory.OneLabel.loopTorsorClass_eq_iff]
    exact exists_congr fun a => eq_inv_mul_iff_mul_eq.symm
  rw [h₂, h₃]
  constructor
  · refine mem_range_of_mul_loopPoint_mem hH hl fun a ha => ?_
    rw [hv, inv_arcLoop_mul]
    exact subgroupPoints_vanish P.radical _ ha
  · rintro ⟨a, ha⟩
    exact subset_closure
      ⟨a, congrArg (fun g => loopQuotientPoint k H (.of k k) (g * P.loopPoint l)) ha⟩

end HopfAlgebra.BorelTorus

end
