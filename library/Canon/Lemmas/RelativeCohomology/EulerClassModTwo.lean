/-
The restriction of the fundamental class of a vector bundle to the zero section.
-/
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.ForgetEmpty
import Canon.Lemmas.RelativeCohomology.ThomMap
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# The Euler class modulo 2 of a vector bundle

Let `u` be a class of `H^n(E, E₀; ℤ/2)` of a real vector bundle `E` over `B`, for instance its
fundamental cohomology class, let `j^* u` be the class `u` read in `H^n(E)`, and let `s` be the
zero section.  The map `x ↦ π^* x ∪ u` sends the class `s^* j^* u` of `H^n(B)` to `j^* u ∪ u`,
the cup square `Sq^n u`.

## Main results

* `AlgebraicTopology.map_id_triadCupProduct_map_id_self`: for a class `c` of `H^n(X, S; ℤ/2)`,
  the relative cup product of `c` read in `H^n(X)` with `c` is `Sq^n c`.
* `AlgebraicTopology.relativeCohomology.eq_zero_of_map_id_eq_zero`: if `S` is path-connected, a
  class of `H^1(X, S)` that vanishes in `H^1(X)` is zero.
* `Bundle.modTwoCupMap_map_zeroSectionMap_map_id`: the map `x ↦ π^* x ∪ u` sends `s^* j^* u`
  to `Sq^n u`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **The cup square.**  For a class `c` of `H^n(X, S; ℤ/2)`, the relative cup product of `c`
read in `H^n(X)` with `c` itself is the Steenrod square `Sq^n c`. -/
theorem map_id_triadCupProduct_map_id_self (S : Set X) (n : ℕ)
    (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) (n + n) (ContinuousMap.id X)
        (mapsTo_id_union_right ∅ S)
        (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
          (isOpen_preimage_val_empty_union_left S) (isOpen_preimage_val_empty_union_right S)
          (relativeCohomology.map (ZMod 2) (ZMod 2) n (ContinuousMap.id X)
            (Set.mapsTo_empty _ _) c) c) =
      steenrodSq n S rfl c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hmem : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n
      (relativeCocycleMap (ZMod 2) (ZMod 2) n (ContinuousMap.id X)
        (Set.mapsTo_empty _ _ : Set.MapsTo (ContinuousMap.id X) ∅ S) φ).1 φ.1 ∈
      relativeCochains (ZMod 2) X (ZMod 2) (∅ ∪ S) (n + n) := by
    rw [Set.empty_union]
    exact cochainCup_mem_relativeCochains_right _ n _ φ.2.1
  rw [relativeCohomology.map_mk, triadCupProduct_mk_of_mem _ _ _ _ φ hmem,
    relativeCohomology.map_mk, steenrodSq_self]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap (ZMod 2) (ZMod 2) (n + n) (ContinuousMap.id X)
    (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n
      (singularCochainMap (ZMod 2) (ZMod 2) n (ContinuousMap.id X) φ.1) φ.1) =
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n φ.1 φ.1
  rw [singularCochainMap_id, LinearMap.id_apply, singularCochainMap_id, LinearMap.id_apply]

/-- **Classes of degree `1` relative to a path-connected subset.**  If `S` is path-connected, a
class of `H^1(X, S)` that vanishes in `H^1(X)` is zero: it is the image of a class of `H^0(S)`,
a multiple of the unit class, which extends to `X`. -/
theorem relativeCohomology.eq_zero_of_map_id_eq_zero (R : Type w) [CommRing R] {S : Set X}
    [PathConnectedSpace ↥S] (c : relativeCohomology R X R S 1)
    (hc : relativeCohomology.map R R 1 (ContinuousMap.id X)
      (Set.mapsTo_empty _ _ : Set.MapsTo (ContinuousMap.id X) ∅ S) c = 0) : c = 0 := by
  obtain ⟨c', rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R R 0
    (Set.mapsTo_empty _ _) c hc
  obtain ⟨r, rfl, -⟩ := relativeCohomology.existsUnique_eq_smul_unitClass R
    (Set.preimage_empty : (Subtype.val ⁻¹' (∅ : Set X) : Set ↥S) = ∅) c'
  have h : relativeCohomology.connecting R R S (Subtype.val ⁻¹' (∅ : Set X)) 0
      (relativeCohomology.unitClass R Set.preimage_empty) = 0 :=
    relativeCohomology.connecting_map_restrict R R (S := S) (T := ∅) 0
      (fun _ hx => hx) (relativeCohomology.unitClass R rfl)
  rw [map_smul, h, smul_zero]

end AlgebraicTopology

namespace Bundle

open AlgebraicTopology AlgebraicTopology.relativeCohomology

variable {B : Type u} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The Euler class modulo 2.**  For a class `u` of `H^n(E, E₀; ℤ/2)`, the map `x ↦ π^* x ∪ u`
sends the class `s^* j^* u` of `H^n(B)`, the class `u` read in `H^n(E)` and restricted to the
base along the zero section, to the cup square `Sq^n u`: its pull-back to `E` is `j^* u`, and
`j^* u ∪ u` is `Sq^n u`. -/
theorem modTwoCupMap_map_zeroSectionMap_map_id
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n) :
    modTwoCupMap F E u n
        (map (ZMod 2) (ZMod 2) n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
          (map (ZMod 2) (ZMod 2) n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u)) =
      steenrodSq n (deletedSpace F E) (Nat.add_comm n n) u := by
  change map (ZMod 2) (ZMod 2) (n + n) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace F E))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) n (projection F E) (Set.mapsTo_empty _ _)
        (map (ZMod 2) (ZMod 2) n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
          (map (ZMod 2) (ZMod 2) n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u)))
      u) = _
  rw [map_projection_map_zeroSectionMap]
  exact map_id_triadCupProduct_map_id_self _ n _

end Bundle
