/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.AdjointRealisation
import Canon.Lemmas.LanglandsSatake.Weight.ComponentPoints
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion

/-!
# Semi-infinite orbits meet the open stratum

When `t^l` lies in the closure of the orbit `Gr^m` of a dominant `m`, the semi-infinite orbit `S_l`
meets `Gr^m` itself, and its intersection with the closure is pure of dimension `⟨ρ, l + m⟩`.

## Main results

* `SatakeTheory.semiInfiniteOrbit_inter_arcOrbit_nonempty`: the open stratum is met.
* `SatakeTheory.semiInfiniteOrbit_inter_closure_arcOrbit_pure`: that, with purity.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG in
/-- **`S_l` meets `Gr^m`** when `t^l` is in the closure of `Gr^m`: in any lattice model the generic
point of a component of `S_l ∩ Gr^{≤m}` lies over the open stratum, and so does a closed point
nearby. -/
theorem semiInfiniteOrbit_inter_arcOrbit_nonempty {l m : X →+ ℤ} (hm : P.IsDominant m)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) :
    (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty := by
  obtain ⟨ρ, -, -⟩ := LanglandsSatake.exists_isAdjointRepresentation_of_isReductive hG
  obtain ⟨N, hN⟩ := ρ.exists_isBounded (P.loopPoint m)
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hN
  have hcl := P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm
  obtain ⟨e, he, -⟩ := hcl.2 hl
  obtain ⟨t, ht, hcard⟩ :=
    LanglandsSatake.exists_finset_points_card_irreducibleComponents_le hG P ρ hm hne l he
  obtain ⟨p, hp⟩ := hcl.1.2 hl
  have := LanglandsSatake.finite_irreducibleComponents_semiInfiniteOrbit_inter hG P ρ hne l
  have : Nonempty (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
    ⟨⟨_, irreducibleComponent_mem_irreducibleComponents ⟨p, hp⟩⟩⟩
  obtain ⟨η, hη⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.card_pos hcard)
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨x, hx⟩ := nonempty_inter_closedPoints ⟨η, (ht η hη).1⟩
    (ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P l m)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    (ρ.semiInfiniteCell_inter_schubertCell_inter_closedPoints hG P l hm).subset hx
  exact ⟨_, hg⟩

include hG in
/-- **Mirković–Vilonen cycles.** When `t^l` is in the closure of `Gr^m`, the orbit `S_l` meets
`Gr^m` and every component of its intersection with the closure has dimension `⟨ρ, l + m⟩`. -/
theorem semiInfiniteOrbit_inter_closure_arcOrbit_pure {l m : X →+ ℤ} (hm : P.IsDominant m)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) :
    (P.semiInfiniteOrbit l ∩ P.arcOrbit m).Nonempty ∧
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d :=
  ⟨semiInfiniteOrbit_inter_arcOrbit_nonempty hG P hm hl,
    (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm).2 hl⟩

end SatakeTheory

end
