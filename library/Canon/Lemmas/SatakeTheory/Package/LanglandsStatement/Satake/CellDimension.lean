import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellOrder

/-!
# The dimension of a Schubert cell

A translation in the closure of the orbit of a dominant `ν` is below `ν`, so pairs with `2ρ` to at
most `⟨2ρ, ν⟩`. As semi-infinite cells cover the Schubert variety of `ν` and meet the cell of
`μ ≤ ν` in dimension at most `⟨ρ, l + μ⟩`, the Schubert variety has dimension at most `⟨2ρ, ν⟩`.

## Main results

* `HopfAlgebra.BorelTorus.dominanceLE_of_grassmannianPoint_mem`: the translations below `ν`.
* `LanglandsStatement.MatrixRealisation.topologicalKrullDim_schubertVariety_le`: the dimension.
-/

noncomputable section

open AlgebraicGeometry Topology

universe u

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)

include hG

/-- **A translation in the closure of the orbit of a dominant `m` is below `m`.** -/
theorem dominanceLE_of_grassmannianPoint_mem {l m : X →+ ℤ} (hm : P.IsDominant m)
    (h : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) : P.DominanceLE l m := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  have hdom := (BorelTorus.isDominant_iff hev hpos).1 hm
  rw [arcOrbit_eq_image_arcCell hev htor, V.closure_image_arcCell b hsurj hdom hgen hμ,
    grassmannianPoint, loopPoint_eq_tpow hev htor,
    WeightRep.mem_image_loopQuotientPoint_iff (D.schubertUnion_mul_mem b m)] at h
  refine (dominanceLE_iff hev hbrd hpos).2 ?_
  simpa using V.mem_saturation_of_tpow_mem b hsurj hdom h 1 (one_mem _)

/-- A translation in the closure of the orbit of a dominant `m` pairs with `2ρ` at most as `m`. -/
theorem twoRho_le_of_grassmannianPoint_mem {l m : X →+ ℤ} (hm : P.IsDominant m)
    (h : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) : l P.twoRho ≤ m P.twoRho := by
  obtain ⟨n, hn, -⟩ := P.exists_twoRho_eq_two_mul hG
    (P.dominanceLE_of_grassmannianPoint_mem hG hm h)
  rw [AddMonoidHom.sub_apply] at hn
  omega

end SatakePackage.HopfAlgebra.BorelTorus

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- **The Schubert variety of `ν` has dimension at most `⟨2ρ, ν⟩`.** -/
theorem topologicalKrullDim_schubertVariety_le {ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hne : (ρ.schubertPoints P N ν).Nonempty) {d : ℕ} (hd : (d : ℤ) = ν P.twoRho) :
    topologicalKrullDim ↥(ρ.schubertVariety P N ν) ≤ d := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨s, hs, hcells⟩ := ρ.exists_finset_schubertVariety_eq hG P hν hne
  have : Finite {l | (ρ.semiInfiniteCell P N l).Nonempty} :=
    (ρ.finite_setOf_semiInfiniteCell_nonempty hG P).to_subtype
  let I := ({l | (ρ.semiInfiniteCell P N l).Nonempty} : Set (X →+ ℤ)) × {μ // μ ∈ s}
  refine topologicalKrullDim_le_of_closedPoints_subset_iUnion (ρ.latticeAmbient N k).hom
    (ι := I) (fun i => ρ.semiInfiniteCell P N i.1.1 ∩ ρ.schubertCell P N i.2.1)
    (fun i => ρ.isLocallyClosed_semiInfiniteCell_inter_schubertCell P i.1.1 i.2.1)
    isClosed_closure (fun x hx => ?_) fun i => ?_
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (ρ.schubertVariety_subset_iUnion_cells hG P ν hx.1)
    obtain ⟨μ, hμ, hxμ⟩ := Set.mem_iUnion₂.1 (hcells.subset hx.1)
    exact Set.mem_iUnion.2 ⟨(⟨l, ⟨x, hl⟩⟩, ⟨μ, hμ⟩), hl, hxμ⟩
  · obtain ⟨⟨l, -⟩, μ, hμ⟩ := i
    obtain ⟨hμd, hμν⟩ := (hs μ).1 hμ
    rcases (ρ.semiInfiniteCell P N l ∩ ρ.schubertCell P N μ).eq_empty_or_nonempty with h | h
    · dsimp only
      rw [h]
      exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
        C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
    · refine ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hG P hμd ?_
      have h₁ := P.twoRho_le_of_grassmannianPoint_mem hG hμd
        (ρ.grassmannianPoint_mem_of_stratum_nonempty hG P hμd h)
      obtain ⟨n, hn, -⟩ := P.exists_twoRho_eq_two_mul hG hμν
      rw [AddMonoidHom.sub_apply] at hn
      rw [AddMonoidHom.add_apply]
      dsimp only at h₁ ⊢
      omega

end SatakePackage.LanglandsStatement.MatrixRealisation

end
