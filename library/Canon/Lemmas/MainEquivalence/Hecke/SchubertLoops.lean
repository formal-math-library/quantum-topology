import Canon.Lemmas.MainEquivalence.Exchange.InverseFamilies
import Canon.Lemmas.MainEquivalence.Hecke.FieldLoops
import Canon.Lemmas.MainEquivalence.Nilpotency.BoundedLoops
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition

/-!
# Loops with lattices in a Schubert variety

## Main results

* `SatakeTheory.MainEquivalence.mem_boundedLoops_of_range_subset`: a loop over a field with lattices
  in a Schubert variety is bounded by its coweight.
* `SatakeTheory.MainEquivalence.windowPoint_mem_schubertCell_iff`: the loops over a field with
  lattices in an orbit are a double coset of the arcs.
* `SatakeTheory.MainEquivalence.range_subset_schubertCell_neg_iff`: the lattices of a loop lie in an
  orbit if those of the inverse loop lie in the opposite orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement HopfAlgebra LanglandsTheory
  LanglandsSatake SatakeTheory.OneLabel FurtherNotions.SchubertVariety
open MainEquivalence (loopTranslation_eq_torusPoint loopTranslation_neg toLoopGroup_arcMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

/-- The powers of the coordinate in a cell datum are the translations. -/
theorem power_eq_loopTranslation_of_cell {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x) (K : Type u) [Field K]
    [Algebra k K] (m : Λ →+ ℤ) : D.power m = loopTranslation P m K := by
  rw [loopTranslation_eq_torusPoint, CellDatum.power, CellDatum.tor, hD]
  refine congrArg _ (MonoidHom.ext fun x => ?_)
  have h : LaurentSeries.unitT K = variableUnit K := Units.ext rfl
  simp [HopfAlgebra.cocharacterPoint, hev, h]

/-- Translations in one orbit have the same open part of their Schubert varieties. -/
theorem schubertCell_eq_of_mem_arcOrbit {m m' : Λ →+ ℤ}
    (h : P.grassmannianPoint m ∈ P.arcOrbit m') :
    ρ.schubertCell P N m = ρ.schubertCell P N m' := by
  rw [MatrixRealisation.schubertCell, MatrixRealisation.schubertCell,
    MatrixRealisation.schubertVariety, MatrixRealisation.schubertVariety,
    MatrixRealisation.schubertPoints, MatrixRealisation.schubertPoints, arcOrbit_eq_of_mem P h]

/-- If `t ^ (-l)` lies in the double coset of `t ^ m`, the inverses of loops in that of `t ^ m` are
the loops in the double coset of `t ^ l`. -/
theorem exists_inv_eq_mul_iff {m : Λ →+ ℤ} {x y : ArcGroup k H k}
    (e : P.loopPoint (-l) = ArcGroup.toLoopGroup k H k x * P.loopPoint m *
      ArcGroup.toLoopGroup k H k y) {K : Type u} [Field K] [Algebra k K] (g : LoopGroup k H K) :
    (∃ a c : ArcGroup k H K, g⁻¹ = ArcGroup.toLoopGroup k H K a * loopTranslation P m K *
        ArcGroup.toLoopGroup k H K c) ↔
      ∃ a c : ArcGroup k H K, g = ArcGroup.toLoopGroup k H K a * loopTranslation P l K *
        ArcGroup.toLoopGroup k H K c := by
  let X := ArcGroup.map k H (Algebra.ofId k K) x
  let Y := ArcGroup.map k H (Algebra.ofId k K) y
  have eK : loopTranslation P l K = (ArcGroup.toLoopGroup k H K X * loopTranslation P m K *
      ArcGroup.toLoopGroup k H K Y)⁻¹ := by
    rw [← inv_inj, inv_inv, ← loopTranslation_neg, loopTranslation_eq_map, e, map_mul, map_mul,
      toLoopGroup_arcMap, toLoopGroup_arcMap, loopTranslation_eq_map]
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨c⁻¹ * Y, X * a⁻¹, ?_⟩
    rw [← inv_inj, h, map_mul, map_mul, map_inv, map_inv, eK]
    group
  · rintro ⟨a, c, h⟩
    refine ⟨c⁻¹ * X, Y * a⁻¹, ?_⟩
    rw [h, map_mul, map_mul, map_inv, map_inv, eK]
    group

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **The loops over a field with lattices in a Schubert variety** are bounded by its coweight. -/
theorem mem_boundedLoops_of_range_subset {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    {b : D.P.Base} (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hb : P.HasBasedRootDatum D.P b) (hl : b.IsDominantCoweight l) {K : Type u} [Field K]
    [Algebra k K] {g : LoopGroup k H (CommAlgCat.of k K)} (hg : HasLevel ρ N g)
    (h : Set.range (loopPointOver hg).left ⊆ ρ.schubertVariety P N l) :
    g ∈ D.boundedLoops b l (K := K) := by
  have := hG.1
  obtain ⟨_, hpos⟩ := hb.isReduced_and_positiveRoots_eq hG
  obtain ⟨ν, hν, x, y, e⟩ := exists_cartan_extension P K hG g
  obtain ⟨-, hmem⟩ := loopPoint_mem_schubertCell hG P ρ hν (isBounded_iff_hasLevel.2 hg) e
  have hp : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety P N l :=
    h ⟨IsLocalRing.closedPoint K, congr($((loopPoint_left_eq_windowPoint hg).symm) _)⟩
  obtain ⟨s, hs, hV⟩ := ρ.exists_finset_schubertVariety_eq hG P
    ((BorelTorus.isDominant_iff hev hpos).2 hl) (closure_nonempty_iff.1 ⟨_, hp⟩)
  rw [hV] at hp
  obtain ⟨ν', hν', hp'⟩ := Set.mem_iUnion₂.1 hp
  obtain ⟨hν'', hle⟩ := (hs _).1 hν'
  obtain rfl : ν = ν' := by
    by_contra hne
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hν hν'' hne) hmem hp'
  refine ⟨ν, x, y, (BorelTorus.isDominant_iff hev hpos).1 hν,
    (BorelTorus.dominanceLE_iff hev hb hpos).1 hle, ?_⟩
  rw [power_eq_loopTranslation_of_cell hD hev]
  exact e

/-- **The loops over a field with lattices in an orbit** are a double coset of the arcs. -/
theorem windowPoint_mem_schubertCell_iff (hl : P.IsDominant l) {K : Type u} [Field K]
    [Algebra k K] {g : LoopGroup k H K} (hg : HasLevel ρ N g) :
    windowPoint hg (IsLocalRing.closedPoint K) ∈ ρ.schubertCell P N l ↔
      ∃ a c : ArcGroup k H K, g = ArcGroup.toLoopGroup k H K a * loopTranslation P l K *
        ArcGroup.toLoopGroup k H K c := by
  have hg' := isBounded_iff_hasLevel.2 hg
  rw [← loopPoint_left_eq_windowPoint hg]
  refine ⟨fun h => ?_, fun ⟨a, c, e⟩ => (loopPoint_mem_schubertCell hG P ρ hl hg' e).2⟩
  obtain ⟨ν, hν, x, y, e⟩ := exists_cartan_extension P K hG g
  obtain ⟨-, hmem⟩ := loopPoint_mem_schubertCell hG P ρ hν hg' e
  obtain rfl : l = ν := by
    by_contra hne
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hG P hl hν hne) h hmem
  exact ⟨x, y, e⟩

/-- **The lattices of the inverse loop** lie in the opposite orbit. -/
theorem range_subset_schubertCell_neg_iff (hl : P.IsDominant l) {B : CommAlgCat.{u} k}
    {g : LoopGroup k H B} (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g⁻¹) :
    Set.range (loopPointOver hg').left ⊆ ρ.schubertCell P N (-l) ↔
      Set.range (loopPointOver hg).left ⊆ ρ.schubertCell P N l := by
  obtain ⟨m, x, y, hm, -, e⟩ := exists_loopPoint_neg_eq_mul hG P hl
  have h : P.grassmannianPoint (-l) ∈ P.arcOrbit m :=
    ⟨x, loopQuotientPoint_ground_eq_iff.2 ⟨y, by rw [e]; group⟩⟩
  rw [schubertCell_eq_of_mem_arcOrbit h, range_loopPointOver_subset_iff,
    range_loopPointOver_subset_iff]
  refine forall_congr' fun p => ?_
  rw [windowPoint_mem_schubertCell_iff hG hm, windowPoint_mem_schubertCell_iff hG hl, map_inv]
  exact exists_inv_eq_mul_iff e _

end SatakeTheory.MainEquivalence

end
