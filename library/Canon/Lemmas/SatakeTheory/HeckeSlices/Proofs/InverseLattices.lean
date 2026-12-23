import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits
import Canon.Lemmas.SatakeTheory.PointWindow.FieldLoops

/-!
# The lattices of inverse loops

By the Cartan decomposition a loop over a field has its lattice in the cell of a cocharacter `l`
exactly when it is in the double coset of `t^l`. So it lies in the orbit of `l` exactly when its
inverse lies in that of `-l`, and the same holds for the closures of the orbits, as the dominance
order of the opposite Borel subgroup is the opposite order.

## Main results

* `SatakeTheory.HeckeSlices.range_windowPoint_subset_cell_iff`
* `SatakeTheory.HeckeSlices.range_windowPoint_inv_subset_cell`
* `SatakeTheory.HeckeSlices.range_windowPoint_inv_subset_variety`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra
open LanglandsTheory (loopTranslation)
open LanglandsSatake (arcOrbit_eq_of_mem mem_arcOrbit_neg_iff)
open FurtherNotions.SchubertVariety (loopPoint_mem_schubertCell loopTranslation_eq_map)
open SatakeTheory.OneLabel (windowPoint)

namespace SatakeTheory.HeckeSlices

/-- A map from the spectrum of a field has one value. -/
theorem range_subset_iff_of_field {K : Type u} [Field K] {X : Scheme.{u}} (f : Spec (.of K) ⟶ X)
    {s : Set X} : Set.range f ⊆ s ↔ f (IsLocalRing.closedPoint K) ∈ s := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact ⟨fun h => h ⟨_, rfl⟩, fun h => Set.range_subset_iff.2 fun y =>
    Subsingleton.elim (IsLocalRing.closedPoint K) y ▸ h⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) {l m : Λ →+ ℤ}
  {K : Type u} [Field K] [Algebra k K]

variable (K) in
/-- The translation of an opposite cocharacter. -/
theorem loopTranslation_neg : loopTranslation T (-l) K = (loopTranslation T l K)⁻¹ := by
  obtain ⟨τ, hτ⟩ := T.exists_translationHom
  rw [loopTranslation_eq_map, loopTranslation_eq_map, ← map_inv, ← hτ, ← hτ, ofAdd_neg, map_inv]

variable (K) in
/-- Translations in one orbit have the same double coset over all fields. -/
theorem exists_loopTranslation_eq (h : T.grassmannianPoint l ∈ T.arcOrbit m) :
    ∃ a b : ArcGroup k H K, loopTranslation T l K =
      ArcGroup.toLoopGroup k H K a * loopTranslation T m K * ArcGroup.toLoopGroup k H K b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := loopQuotientPoint_ground_eq_iff.1 hc
  have hmap (a : ArcGroup k H k) : LoopGroup.map k H (Algebra.ofId k K)
      (ArcGroup.toLoopGroup k H k a) =
        ArcGroup.toLoopGroup k H K (ArcGroup.map k H (Algebra.ofId k K) a) :=
    loopGroupFunctor_map_toLoopGroup k H (CommAlgCat.ofHom (Algebra.ofId k K)) a
  have e : T.loopPoint l =
      ArcGroup.toLoopGroup k H k c * T.loopPoint m * ArcGroup.toLoopGroup k H k d := by
    rw [hd, mul_inv_cancel_left]
  exact ⟨_, _, by rw [loopTranslation_eq_map, e, map_mul, map_mul, hmap, hmap,
    ← loopTranslation_eq_map]⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {N : ℕ}
  {g : LoopGroup k H K} (hg : OneLabel.HasLevel ρ N g) (hg' : OneLabel.HasLevel ρ N g⁻¹)
  (hH : IsReductive k H)

include hH

/-- **The loops over a field in an orbit.** -/
theorem range_windowPoint_subset_cell_iff : Set.range (windowPoint hg) ⊆ ρ.schubertCell T N l ↔
    ∃ a b : ArcGroup k H K, g = ArcGroup.toLoopGroup k H K a * loopTranslation T l K *
      ArcGroup.toLoopGroup k H K b := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint l)
  have hcell : ρ.schubertCell T N l = ρ.schubertCell T N m := by
    simp only [MatrixRealisation.schubertCell, MatrixRealisation.schubertVariety,
      MatrixRealisation.schubertPoints, arcOrbit_eq_of_mem T hlm]
  obtain ⟨c, d, hcd⟩ := exists_loopTranslation_eq T K hlm
  rw [range_subset_iff_of_field, OneLabel.windowPoint_eq_loopPoint_of_field, hcell]
  constructor
  · intro h
    obtain ⟨ν, hν, a, b, e⟩ := LanglandsTheory.exists_cartan_extension T K hH g
    obtain rfl : ν = m := by
      by_contra hne
      exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hH T hν hm hne)
        (loopPoint_mem_schubertCell hH T ρ hν hg.isBounded e).2 h
    refine ⟨a * c⁻¹, d⁻¹ * b, ?_⟩
    rw [e, hcd, map_mul, map_mul, map_inv, map_inv]
    group
  · rintro ⟨a, b, e⟩
    refine (loopPoint_mem_schubertCell hH T ρ hm hg.isBounded (a := a * c) (b := d * b) ?_).2
    rw [e, hcd, map_mul, map_mul]
    group

/-- **Inverse loops lie in opposite orbits.** -/
theorem range_windowPoint_inv_subset_cell :
    Set.range (windowPoint hg') ⊆ ρ.schubertCell T N l ↔
      Set.range (windowPoint hg) ⊆ ρ.schubertCell T N (-l) := by
  rw [range_windowPoint_subset_cell_iff T hg' hH, range_windowPoint_subset_cell_iff T hg hH,
    loopTranslation_neg]
  constructor <;> rintro ⟨a, b, e⟩ <;> refine ⟨b⁻¹, a⁻¹, ?_⟩
  · rw [← inv_inv g, e, map_inv, map_inv]
    group
  · rw [e, map_inv, map_inv]
    group

/-- **Inverse loops lie in the closures of opposite orbits.** -/
theorem range_windowPoint_inv_subset_variety [Algebra.FiniteType k H]
    (hb : ρ.IsBounded N (T.loopPoint l)) :
    Set.range (windowPoint hg') ⊆ ρ.schubertVariety T N l ↔
      Set.range (windowPoint hg) ⊆ ρ.schubertVariety T N (-l) := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint l)
  obtain ⟨T', hT', hneg, -, hdom, -, -, horb⟩ := LanglandsSatake.exists_oppositeBorel hH T
  have hl : T.arcOrbit l = T.arcOrbit m := arcOrbit_eq_of_mem T hlm
  have hl' : T.arcOrbit (-l) = T.arcOrbit (-m) := by
    ext y
    obtain ⟨γ, rfl⟩ := loopQuotientPoint_ground_surjective y
    rw [← inv_inv γ, mem_arcOrbit_neg_iff, mem_arcOrbit_neg_iff, hl]
  have hpts : ρ.schubertPoints T N l = ρ.schubertPoints T N m := by
    simp only [MatrixRealisation.schubertPoints, hl]
  have hpts' : ρ.schubertPoints T N (-l) = ρ.schubertPoints T' N (-m) := by
    simp only [MatrixRealisation.schubertPoints, hl', horb]
  have hb' : ρ.IsBounded N (T.loopPoint (-l)) := by
    obtain ⟨τ, hτ⟩ := T.exists_translationHom
    rw [← hτ, ofAdd_neg, map_inv, hτ, ρ.isBounded_iff N, inv_inv]
    exact fun j => ((ρ.isBounded_iff N).1 hb j).symm
  have hne (n : Λ →+ ℤ) (h : ρ.IsBounded N (T.loopPoint n)) : (ρ.schubertPoints T N n).Nonempty :=
    ⟨_, T.loopPoint n, ⟨h, 1, by simp⟩, rfl⟩
  obtain ⟨s, hs, h1⟩ := ρ.exists_finset_schubertVariety_eq hH T hm (hpts ▸ hne l hb)
  obtain ⟨s', hs', h2⟩ := ρ.exists_finset_schubertVariety_eq hH T'
    ((hdom _).2 ((neg_neg m).symm ▸ hm)) (hpts' ▸ hne _ hb')
  have hle (ν : Λ →+ ℤ) : ν ∈ s ↔ -ν ∈ s' := by
    rw [hs, hs', hdom, neg_neg, BorelTorus.dominanceLE_opposite_iff hH hT' hneg,
      BorelTorus.DominanceLE, BorelTorus.DominanceLE, neg_sub_neg]
  have key (ν : Λ →+ ℤ) : windowPoint hg' (IsLocalRing.closedPoint K) ∈ ρ.schubertCell T N ν ↔
      windowPoint hg (IsLocalRing.closedPoint K) ∈ ρ.schubertCell T' N (-ν) := by
    rw [← range_subset_iff_of_field, ← range_subset_iff_of_field,
      LanglandsSatake.schubertCell_eq_of_torus_eq ρ hT']
    exact range_windowPoint_inv_subset_cell T hg hg' hH
  rw [range_subset_iff_of_field, range_subset_iff_of_field, MatrixRealisation.schubertVariety,
    MatrixRealisation.schubertVariety, hpts, hpts']
  change _ ∈ ρ.schubertVariety T N m ↔ _ ∈ ρ.schubertVariety T' N (-m)
  rw [h1, h2, Set.mem_iUnion₂, Set.mem_iUnion₂]
  exact ⟨fun ⟨ν, hν, h⟩ => ⟨-ν, (hle ν).1 hν, (key ν).1 h⟩, fun ⟨ν, hν, h⟩ =>
    ⟨-ν, (hle _).2 ((neg_neg ν).symm ▸ hν), (key _).2 ((neg_neg ν).symm ▸ h)⟩⟩

end SatakeTheory.HeckeSlices

end
