import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopy classes of maps from discrete spaces and from small CW complexes

Facts on Mathlib's CW complexes and homotopies used to test notions defined through homotopy
classes of maps from CW complexes of bounded dimension.

## Main results

* `Topology.CWComplex.isEmpty_of_isEmpty_cell`: a CW complex without cells is empty.
* `Topology.CWComplex.discreteTopology_of_isEmpty_cell_pos`: a Hausdorff CW complex whose cells
  all have dimension `0` is discrete.
* `ContinuousMap.Homotopic.joined`, `ContinuousMap.homotopic_of_joined`: maps from a discrete
  space are homotopic exactly when their values are joined by paths.
* `ContinuousMap.bijective_quotMap_comp_of_discrete`: a map which is bijective on path components
  induces a bijection on homotopy classes of maps from a discrete space.
* `ContinuousMap.joined_of_injective_quotMap_comp`,
  `ContinuousMap.exists_joined_of_surjective_quotMap_comp`: the converse, from the one-point space.
-/

universe u v w

open Set

namespace Topology.CWComplex

variable {K : Type u} [TopologicalSpace K] [CWComplex (univ : Set K)]

/-- A CW complex without cells is empty. -/
theorem isEmpty_of_isEmpty_cell
    (h : ∀ m, IsEmpty (RelCWComplex.cell (univ : Set K) m)) : IsEmpty K := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set K) n),
      RelCWComplex.closedCell n j := by
    rw [CWComplex.union (C := (univ : Set K))]
    exact mem_univ x
  obtain ⟨n, j, -⟩ := mem_iUnion₂.1 hx
  exact (h n).elim j

/-- A Hausdorff CW complex all of whose cells have dimension `0` is a discrete space. -/
theorem discreteTopology_of_isEmpty_cell_pos [T2Space K]
    (h : ∀ m, 0 < m → IsEmpty (RelCWComplex.cell (univ : Set K) m)) : DiscreteTopology K := by
  refine discreteTopology_iff_forall_isClosed.2 fun A => ?_
  rw [CWComplex.closed (univ : Set K) A (subset_univ A)]
  rintro (_ | n) j
  · rw [RelCWComplex.closedCell_zero_eq_singleton]
    exact (subsingleton_singleton.anti inter_subset_right).isClosed
  · exact ((h (n + 1) n.succ_pos).elim j)

end Topology.CWComplex

namespace ContinuousMap

variable {K : Type u} {X : Type v} {Y : Type w} [TopologicalSpace K] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The values at a point of two homotopic maps are joined by a path. -/
theorem Homotopic.joined {g g' : C(K, X)} (h : g.Homotopic g') (k : K) : Joined (g k) (g' k) :=
  h.elim fun H => ⟨H.evalAt k⟩

/-- Two maps from a discrete space whose values at every point are joined by a path are
homotopic. -/
theorem homotopic_of_joined [DiscreteTopology K] {g g' : C(K, X)}
    (h : ∀ k, Joined (g k) (g' k)) : g.Homotopic g' :=
  ⟨{  toFun := fun p => (h p.2).somePath p.1
      continuous_toFun := continuous_prod_of_discrete_right.2 fun k => (h k).somePath.continuous
      map_zero_left := fun k => (h k).somePath.source
      map_one_left := fun k => (h k).somePath.target }⟩

/-- A continuous map `f : X → Y` which is a bijection on path components induces a bijection
`[K, X] → [K, Y]` on homotopy classes of maps from every discrete space `K`. -/
theorem bijective_quotMap_comp_of_discrete [DiscreteTopology K] (f : C(X, Y))
    (hinj : ∀ x x', Joined (f x) (f x') → Joined x x') (hsurj : ∀ y, ∃ x, Joined (f x) y) :
    Function.Bijective
      (Quot.map (fun g : C(K, X) => f.comp g)
        (fun _ _ h => Homotopic.comp (Homotopic.refl f) h) :
        Quot (Homotopic (X := K) (Y := X)) → Quot (Homotopic (X := K) (Y := Y))) := by
  constructor
  · rintro ⟨g⟩ ⟨g'⟩ hgg
    have h1 : Homotopic (f.comp g) (f.comp g') :=
      (Homotopic.equivalence.eqvGen_iff).1 (Quot.eqvGen_exact hgg)
    exact Quot.sound (homotopic_of_joined fun k => hinj _ _ (h1.joined k))
  · rintro ⟨g⟩
    choose x hx using fun k => hsurj (g k)
    exact ⟨Quot.mk _ ⟨x, continuous_of_discreteTopology⟩,
      Quot.sound (homotopic_of_joined fun k => hx k)⟩

/-- If composition with `f : X → Y` is injective on homotopy classes of maps from the one-point
space, then `f` is injective on path components. -/
theorem joined_of_injective_quotMap_comp (f : C(X, Y))
    (h : Function.Injective
      (Quot.map (fun g : C(PUnit.{u + 1}, X) => f.comp g)
        (fun _ _ h => Homotopic.comp (Homotopic.refl f) h) :
        Quot (Homotopic (X := PUnit.{u + 1}) (Y := X)) →
          Quot (Homotopic (X := PUnit.{u + 1}) (Y := Y))))
    {x x' : X} (hxx : Joined (f x) (f x')) : Joined x x' := by
  have h1 : Homotopic (f.comp (const PUnit.{u + 1} x)) (f.comp (const PUnit.{u + 1} x')) :=
    homotopic_of_joined fun _ => hxx
  have h2 : Homotopic (const PUnit.{u + 1} x) (const PUnit.{u + 1} x') :=
    (Homotopic.equivalence.eqvGen_iff).1 (Quot.eqvGen_exact (h (Quot.sound h1)))
  exact h2.joined PUnit.unit

/-- If composition with `f : X → Y` is surjective on homotopy classes of maps from the one-point
space, then `f` is surjective on path components. -/
theorem exists_joined_of_surjective_quotMap_comp (f : C(X, Y))
    (h : Function.Surjective
      (Quot.map (fun g : C(PUnit.{u + 1}, X) => f.comp g)
        (fun _ _ h => Homotopic.comp (Homotopic.refl f) h) :
        Quot (Homotopic (X := PUnit.{u + 1}) (Y := X)) →
          Quot (Homotopic (X := PUnit.{u + 1}) (Y := Y))))
    (y : Y) : ∃ x, Joined (f x) y := by
  obtain ⟨⟨g⟩, hg⟩ := h (Quot.mk _ (const PUnit.{u + 1} y))
  have h1 : Homotopic (f.comp g) (const PUnit.{u + 1} y) :=
    (Homotopic.equivalence.eqvGen_iff).1 (Quot.eqvGen_exact hg)
  exact ⟨g PUnit.unit, h1.joined PUnit.unit⟩

end ContinuousMap
