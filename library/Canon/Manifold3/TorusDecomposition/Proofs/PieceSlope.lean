import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryLoop
import Canon.Manifold3.TorusDecomposition.Proofs.EssentialAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.ProductAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SlopeOfAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# A fibration with the slopes of given essential annuli

A piece that is Seifert fibred or atoroidal and contains an essential annulus has a fibration
with the slope of the annulus.  If it contains two essential annuli that miss each other or
coincide, one fibration has the slopes of both rims in two different boundary tori.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_hasSlope`
* `NormalSurfaces.TorusUniqueness.exists_hasSlope_pair`
-/

noncomputable section

open Set Function Manifold3
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- An atoroidal or Seifert fibred piece has a fibration with the slope of an essential
annulus. -/
theorem exists_hasSlope (hX : IsToralPiece X) (hXo : IsOrientableManifold X)
    (hSA : Nonempty (SeifertFibration X) ∨ IsAtoroidal X) {a : C(Circle × I, X)}
    (ha : IsEssentialAnnulus a) :
    ∃ S : SeifertFibration X, HasSlope S (rim a 0) ∧ HasSlope S (rim a 1) := by
  rcases hSA with ⟨⟨S⟩⟩ | h
  · rcases hasSlope_or_isVirtuallyBoundary hX S a ha with h | h
    · exact ⟨S, h⟩
    · exact exists_hasSlope_of_isGeomAtoroidal hX hXo
        (isGeomAtoroidal_of_isVirtuallyBoundary hX h) a ha
  · exact exists_hasSlope_of_isGeomAtoroidal hX hXo (isGeomAtoroidal_of_isAtoroidal hX h) a ha

/-- In an atoroidal or Seifert fibred piece one fibration has the slopes of the rims at the end
`0` of two essential annuli that are disjoint or equal, if these rims lie in different boundary
tori. -/
theorem exists_hasSlope_pair (hX : IsToralPiece X) (hXo : IsOrientableManifold X)
    (hSA : Nonempty (SeifertFibration X) ∨ IsAtoroidal X) {a b : C(Circle × I, X)}
    (ha : IsEssentialAnnulus a) (hb : IsEssentialAnnulus b)
    (hne : b (1, 0) ∉ connectedComponentIn (Canon.manifoldBoundary 3 X) (a (1, 0)))
    (hab : Disjoint (range a) (range b) ∨ range a = range b) :
    ∃ S : SeifertFibration X, HasSlope S (rim a 0) ∧ HasSlope S (rim b 0) := by
  obtain ⟨S, hS0, hS1⟩ := exists_hasSlope hX hXo hSA ha
  refine ⟨S, hS0, ?_⟩
  rcases hasSlope_or_isVirtuallyBoundary hX S b hb with h | h
  · exact h.1
  set bd := Canon.manifoldBoundary 3 X
  have hmem : ∀ {c : C(Circle × I, X)}, IsEssentialAnnulus c → ∀ e : I, e = 0 ∨ e = 1 →
      ∀ z, rim c e z ∈ bd := fun hc e he z => (hc.mem_boundary_iff _).2 he
  rcases h.product_or_connected hX with hcon | ⟨⟨e⟩⟩
  · exfalso
    refine hne ?_
    exact hcon.isPreconnected.subset_connectedComponentIn ((ha.mem_boundary_iff _).2 (.inl rfl))
      subset_rfl ((hb.mem_boundary_iff _).2 (.inl rfl))
  -- in a product the rim `1` of `a` is beside the rim `0` of `b`
  have hb0 := hmem hb 0 (.inl rfl) 1
  have hfar : a (1, 1) ∈ connectedComponentIn bd (b (1, 0)) :=
    ha.mem_connectedComponentIn_of_product e (hmem ha 0 (.inl rfl) 1) hb0 hne
      (mem_connectedComponentIn (hmem ha 0 (.inl rfl) 1))
  set D := connectedComponentIn bd (a (1, 1))
  have hDb : connectedComponentIn bd (b (1, 0)) = D := connectedComponentIn_eq hfar
  have haD : ∀ z, rim a 1 z ∈ D := fun z =>
    (isPreconnected_range (rim a 1).continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 (hmem ha 1 (.inr rfl))) (mem_range_self z)
  have hbD : ∀ z, rim b 0 z ∈ D := fun z => hDb ▸
    (isPreconnected_range (rim b 0).continuous).subset_connectedComponentIn (mem_range_self 1)
      (range_subset_iff.2 (hmem hb 0 (.inl rfl))) (mem_range_self z)
  obtain ⟨φ⟩ := hX.nonempty_torus (a (1, 1)) (hmem ha 1 (.inr rfl) 1)
  rcases hab with hd | he
  · exact hS1.of_disjoint (connectedComponentIn_subset _ _) φ haD hbD (rim a 1).continuous
      (rim b 0).continuous (ha.injective_rim 1) (hb.injective_rim 0)
      (ha.not_nullhomotopic_rim (.inr rfl))
      (hb.not_nullhomotopic_rim (.inl rfl))
      (hd.mono (range_comp_subset_range (fun z => (z, (1 : I))) a)
        (range_comp_subset_range (fun z => (z, (0 : I))) b))
  · -- the same annulus: the rim of `b` runs in the rim `1` of `a`
    have hsub : ∀ z, rim b 0 z ∈ range (rim a 1) := fun z => by
      obtain ⟨⟨w, t⟩, hw⟩ := he.symm.subset (mem_range_self ((z, 0) : Circle × I))
      have ht := (ha.mem_boundary_iff (w, t)).1 (hw ▸ hmem hb 0 (.inl rfl) z)
      rcases ht with rfl | rfl
      · exfalso
        have h2 : a (w, 0) ∈ connectedComponentIn bd (a (1, 0)) :=
          (isPreconnected_range (rim a 0).continuous).subset_connectedComponentIn
            (mem_range_self 1) (range_subset_iff.2 (hmem ha 0 (.inl rfl))) (mem_range_self w)
        refine hne ?_
        have h3 : a (w, 0) ∈ D := hw ▸ hbD z
        rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h3]
        exact hDb.subset (mem_connectedComponentIn hb0)
      · exact ⟨w, hw⟩
    have := hX.isOrientableManifold.1.t2Space
    obtain ⟨r, hr, hrb⟩ := exists_comp_eq_of_range_subset (ha.injective_rim 1) (hb.injective_rim 0)
      (range_subset_iff.2 hsub)
    exact hrb ▸ hS1.comp r hr

end NormalSurfaces.TorusUniqueness

end
