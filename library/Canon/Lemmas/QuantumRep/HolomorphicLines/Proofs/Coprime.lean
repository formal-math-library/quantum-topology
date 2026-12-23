/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Proofs.Coprime
import Canon.Lemmas.QuantumRep.HolomorphicLines.Proofs.Frames
import Canon.Lemmas.QuantumRep.HolomorphicPowers

/-!
# Holomorphic line bundles on the moduli space for coprime rank and degree

For coprime rank and degree the moduli space of flat connections is a closed complex manifold for
every point of Teichmüller space, and every holomorphic line bundle on it is a power of the
prequantum line bundle.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_isPowerFrame_of_coprime`
-/

open FlatConnection FurtherTheory.Faithful Disproofs
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {ι : Type*}

/-- **Every holomorphic line bundle on the moduli space is a power of the prequantum line bundle**,
for coprime rank and degree. -/
theorem exists_isPowerFrame_of_coprime (hd : Nat.Coprime d.val n)
    {E : VectorBundleCore ℂ (SpecialUnitaryModuli g n d) ℂ ι} (hE : Q.IsHolomorphicLine h hh E) :
    ∃ (k : ℤ) (w : ι → Q.Total → ℂ), (∀ i, Q.IsPowerFrame h hh k (E.baseSet i) (w i)) ∧
      ∀ i j p, Q.proj p ∈ E.baseSet i ∩ E.baseSet j →
        w i p = E.coordChange i j (Q.proj p) 1 * w j p := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  have hall (m : SpecialUnitaryModuli g n d) : m ∈ irreducibleModuli g n d := hirr ▸ trivial
  obtain ⟨L, hL, -, -⟩ := exists_isPrequantumLine_of_coprime (Q := Q) hd h hh
  have hproj : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
  -- the line bundle on the irreducible locus, which is everything
  let E' : VectorBundleCore ℂ (irreducibleModuli g n d) ℂ ι :=
    { baseSet i := Subtype.val ⁻¹' E.baseSet i
      isOpen_baseSet i := (E.isOpen_baseSet i).preimage continuous_subtype_val
      indexAt m := E.indexAt m.1
      mem_baseSet_at m := E.mem_baseSet_at m.1
      coordChange i j m := E.coordChange i j m.1
      coordChange_self i m hm := E.coordChange_self i m.1 hm
      continuousOn_coordChange i j := (E.continuousOn_coordChange i j).comp
        continuous_subtype_val.continuousOn fun m hm => hm
      coordChange_comp i j k m hm := E.coordChange_comp i j k m.1 hm }
  obtain ⟨k, w, hw, hw'⟩ := exists_isUnitAt_div_zpow (hh := hh) L
    (Equiv.subtypeUnivEquiv fun p : Q.Total => hall (Q.proj p)) (N := 1) (fun _ => one_ne_zero)
    (fun k f => by
      simpa using (hL.mem_globalSections_iff hirr (F := fun x => f ⟨x, hall _⟩)).symm) E'
    fun i j x z hz hi hj => by
      have h1 := (PositiveLine.IsLineOf.chart hL x).differentiableAt ((L.chart x).map_target hz)
        (hE i j _ ⟨hi, hj⟩)
      rwa [(L.chart x).right_inv hz] at h1
  refine ⟨k, fun i p => w i ⟨p, hall _⟩, fun i => isPowerFrame_of_isUnitAt hirr hL
    fun x hx => hw i x hx, fun i j p hp => ?_⟩
  have h1 := hw' i j ⟨p, hall _⟩ (by rw [hproj]; exact hp)
  rwa [hproj] at h1

end QuantumRep.SUn.QuantumModuli
