import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitBounds
import Canon.Lemmas.MainEquivalence.Hecke.SchubertLoops

/-!
# Schubert varieties and inverse loops

If the lattices of the inverse of a loop over a field lie in the Schubert variety of `-l`, those of
the loop lie in the Schubert variety of `l`.

## Main results

* `SatakeTheory.MainEquivalence.range_subset_schubertVariety_of_neg`: this statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement HopfAlgebra LanglandsTheory
  LanglandsSatake SatakeTheory.OneLabel FurtherNotions.SchubertVariety

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

include hG

/-- **The lattices of the inverse loop** lie in the opposite Schubert variety. -/
theorem range_subset_schubertVariety_of_neg (hl : P.IsDominant l) {K : Type u} [Field K]
    [Algebra k K] {g : LoopGroup k H (CommAlgCat.of k K)} (hg : OneLabel.HasLevel ρ N g)
    (hg' : OneLabel.HasLevel ρ N g⁻¹)
    (h : Set.range (loopPointOver hg').left ⊆ ρ.schubertVariety P N (-l)) :
    Set.range (loopPointOver hg).left ⊆ ρ.schubertVariety P N l := by
  have hp : windowPoint hg' (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety P N (-l) :=
    h ⟨IsLocalRing.closedPoint K, rfl⟩
  have hN := (ρ.schubertPoints_nonempty_iff P).1 (closure_nonempty_iff.1 ⟨_, hp⟩)
  have hN' : ρ.IsBounded N (P.loopPoint l) := by
    rw [isBounded_iff_hasLevel, P.loopPoint_neg] at hN
    exact isBounded_iff_hasLevel.2 (inv_inv (P.loopPoint l) ▸ hN.symm)
  obtain ⟨m, x, y, hm, -, e⟩ := exists_loopPoint_neg_eq_mul hG P hl
  have hlm : P.grassmannianPoint (-l) ∈ P.arcOrbit m :=
    ⟨x, loopQuotientPoint_ground_eq_iff.2 ⟨y, by rw [e]; group⟩⟩
  have hV : ρ.schubertVariety P N (-l) = ρ.schubertVariety P N m := by
    rw [MatrixRealisation.schubertVariety, MatrixRealisation.schubertVariety,
      MatrixRealisation.schubertPoints, MatrixRealisation.schubertPoints, arcOrbit_eq_of_mem P hlm]
  rw [hV] at hp
  obtain ⟨s, hs, hV'⟩ := ρ.exists_finset_schubertVariety_eq hG P hm (closure_nonempty_iff.1 ⟨_, hp⟩)
  rw [hV'] at hp
  obtain ⟨ν, hν, hp⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨hν, hle⟩ := (hs ν).1 hν
  obtain ⟨ν', x', y', hν', -, e'⟩ := exists_loopPoint_neg_eq_mul hG P hν
  have e₁ : P.loopPoint (-ν') = ArcGroup.toLoopGroup k H k y' * P.loopPoint ν *
      ArcGroup.toLoopGroup k H k x' := by
    rw [P.loopPoint_neg] at e' ⊢
    rw [← inv_inv (P.loopPoint ν), e']
    group
  have hp' := (windowPoint_mem_schubertCell_iff hG hν' hg).2 ((exists_inv_eq_mul_iff e₁ g).1
    ((windowPoint_mem_schubertCell_iff hG hν hg').1 hp))
  have hle' : P.DominanceLE ν' l := by
    refine BorelTorus.dominanceLE_of_neg_mem_closure hG hl hlm ?_
    rw [P.closure_arcOrbit_eq hG hm]
    exact Set.mem_iUnion₂.2 ⟨ν, ⟨hν, hle⟩, y', loopQuotientPoint_ground_eq_iff.2
      ⟨x', by rw [e₁]; group⟩⟩
  obtain ⟨s', hs', hV''⟩ := ρ.exists_finset_schubertVariety_eq hG P hl
    ((ρ.schubertPoints_nonempty_iff P).2 hN')
  rw [hV'']
  rintro _ ⟨p, rfl⟩
  obtain rfl := Subsingleton.elim (IsLocalRing.closedPoint K) p
  exact Set.mem_iUnion₂.2 ⟨ν', (hs' ν').2 ⟨hν', hle'⟩, hp'⟩

end SatakeTheory.MainEquivalence

end
