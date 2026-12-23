import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Uniformization
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Walls
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# The volume of glued ideal tetrahedra

The open tetrahedra form a fundamental domain of the group of the pairings, so the glued space has
a hyperbolic volume, the sum of theirs.

## Main results

* `Canon.IdealGluing.isFundamentalDomain_cells`
* `Canon.IdealGluing.hasHyperbolicVolume`
-/

noncomputable section

open Matrix Set Topology MeasureTheory
open scoped MatrixGroups Pointwise

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

variable {ι : Type*} [Finite ι] {D : IdealGluing ι}

omit [Finite ι] in
/-- The interior of a tetrahedron in its own placed copy. -/
theorem tileCoord_pos_of_mem_cell (hD : D.IsMatched) {i : ι} {x : UpperHalfSpace3}
    (hx : x ∈ cell (D.vertex i)) (k : Fin 4) : 0 < D.tileCoord ((1 : D.group), i) x k := by
  rw [cell_eq (hD.independent i)] at hx
  simpa [tileCoord] using hx k

/-- An interior point of a placed tetrahedron lies in no other. -/
theorem eq_of_mem_cell (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) {i : ι}
    {t : D.group × ι} {x : UpperHalfSpace3} (hx : x ∈ cell (D.vertex i)) (ht : x ∈ D.tile t) :
    t = ((1 : D.group), i) := by
  have hi : x ∈ D.tile ((1 : D.group), i) := fun k => (tileCoord_pos_of_mem_cell hD hx k).le
  have h := mem_tileStar_group hD hp hi ht
  rwa [tileStar_eq_singleton fun k => (tileCoord_pos_of_mem_cell hD hx k).ne'] at h

/-- The open tetrahedra form a fundamental domain of the group of the pairings. -/
theorem isFundamentalDomain_cells [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) :
    IsFundamentalDomain D.group (⋃ i, cell (D.vertex i)) hyperbolicMeasure := by
  have := (isUniformizingGroup hD hp).countable
  refine IsFundamentalDomain.mk''
    (MeasurableSet.iUnion fun i => (isOpen_cell (hD.independent i)).measurableSet).nullMeasurableSet
    ?_ ?_ fun γ => (measurePreserving_isometryEquiv γ.1).quasiMeasurePreserving
  · have hnull : hyperbolicMeasure (⋃ γ : D.group, ⋃ i, ⋃ k,
        (fun x => γ • x) ⁻¹' {z | pointCoord (D.vertex i) z k = 0}) = 0 := by
      refine measure_iUnion_null fun γ => measure_iUnion_null fun i =>
        measure_iUnion_null fun k => ?_
      exact ((measurePreserving_isometryEquiv γ.1).measure_preimage
        ((isClosed_eq ((continuous_apply k).comp (continuous_pointCoord _))
          continuous_const).measurableSet.nullMeasurableSet)).trans
        (hyperbolicMeasure_wall (hD.independent i) k)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    obtain ⟨t, ht⟩ := exists_mem_tile_group hD hp x
    refine ⟨t.1⁻¹, mem_iUnion.2 ⟨t.2, ?_⟩⟩
    rw [cell_eq (hD.independent t.2)]
    refine fun k => (ht k).lt_of_ne fun h0 => hx ?_
    exact mem_iUnion.2 ⟨t.1⁻¹, mem_iUnion.2 ⟨t.2, mem_iUnion.2 ⟨k, h0.symm⟩⟩⟩
  · intro γ hγ
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hx' => hγ ?_)
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    obtain ⟨i, hx'⟩ := mem_iUnion.1 hx'
    have hy' : y ∈ D.tile ((1 : D.group), j) := fun k => (tileCoord_pos_of_mem_cell hD hy k).le
    have h := eq_of_mem_cell hD hp hx' ((mem_tile_translateTile γ _ y).2 hy')
    simpa [translateTile] using congrArg Prod.fst h

/-- The measure of the open tetrahedra is the sum of their measures. -/
theorem hyperbolicMeasure_cells [Fintype ι] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) :
    hyperbolicMeasure (⋃ i, cell (D.vertex i)) = ∑ i, hyperbolicMeasure (cell (D.vertex i)) := by
  rw [measure_iUnion ?_ fun i => (isOpen_cell (hD.independent i)).measurableSet, tsum_fintype]
  refine fun i j hij => Set.disjoint_left.2 fun x hx hx' => hij ?_
  exact (congrArg Prod.snd (eq_of_mem_cell hD hp hx fun k =>
    (tileCoord_pos_of_mem_cell hD hx' k).le)).symm

/-- The orbit space of the pairings has the sum of the volumes of the tetrahedra as volume. -/
theorem hasHyperbolicVolume_quotient [Fintype ι] [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) {vol : ι → ℝ} (hvol : ∀ i, 0 ≤ vol i)
    (hmeas : ∀ i, hyperbolicMeasure (cell (D.vertex i)) = ENNReal.ofReal (vol i)) :
    HasHyperbolicVolume (MulAction.orbitRel.Quotient D.group UpperHalfSpace3) (∑ i, vol i) := by
  refine ⟨Finset.sum_nonneg fun i _ => hvol i, D.group, isUniformizingGroup hD hp, _,
    isFundamentalDomain_cells hD hp, ?_⟩
  rw [hyperbolicMeasure_cells hD hp, ENNReal.ofReal_sum_of_nonneg fun i _ => hvol i]
  exact Finset.sum_congr rfl fun i _ => hmeas i

/-- The tetrahedra without vertices, glued along their faces, have the sum of their volumes as
hyperbolic volume. -/
theorem hasHyperbolicVolume [Fintype ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) {vol : ι → ℝ} (hvol : ∀ i, 0 ≤ vol i)
    (hmeas : ∀ i, hyperbolicMeasure (cell (D.vertex i)) = ENNReal.ofReal (vol i)) :
    HasHyperbolicVolume (Quot D.Glue) (∑ i, vol i) :=
  (hasHyperbolicVolume_quotient hD hp hvol hmeas).congr (gluedHomeomorph hD hp).symm

end Canon.IdealGluing

end
