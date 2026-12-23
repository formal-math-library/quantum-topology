/-
Spin four-manifolds and the second Stiefel–Whitney class.
-/
import Canon.Lemmas.TopManifold.DiagonalExcision
import Canon.Lemmas.TopManifold.DiagonalSquare
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.StiefelWhitneyTransfer
import Canon.Lemmas.TopManifold.StiefelWhitneyUnique
import Canon.TopManifold.Spin

/-!
# Spin four-manifolds and the second Stiefel–Whitney class

A compact topological four-manifold is spin exactly when it is orientable and the second
Stiefel–Whitney class of its interior, given by the tangent microbundle, is zero.

## Main definitions

* `TopManifold.IsStiefelWhitneySpin`: orientable with zero second Stiefel–Whitney class.

## Main results

* `TopManifold.isSpinFourManifold_iff_stiefelWhitney`.
-/

open AlgebraicTopology AlgebraicTopology.CrossSquare Set

noncomputable section

namespace TopManifold

/-- **Wu's formula** for the interior of a compact oriented four-manifold `W`: let `Sq² u = φ ∪ u`
for a Thom class `u` of its tangent microbundle.  The class of `φ` is zero exactly when the square
of every class of `(W, ∂W)` of degree `2` is zero. -/
theorem mem_singularCoboundaries_iff_of_isDiagonalClass {W : Type} [TopologicalSpace W]
    [CompactSpace W] (hW : IsTopologicalManifold 4 W) (o : Orientation 4 W)
    {u : relativeCohomology (ZMod 2) (↥(manifoldInterior 4 W) × ↥(manifoldInterior 4 W)) (ZMod 2)
      (diagonal _)ᶜ 4} (hu : IsDiagonalClass 4 ↥(manifoldInterior 4 W) u)
    {φ : singularCocyclesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2}
    (h : cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) 2 ⟨Prod.fst, continuous_fst⟩ φ) _ 4 u =
      steenrodSq 2 _ (Nat.add_comm 4 2) u) :
    φ.1 ∈ singularCoboundariesB (ZMod 2) ↥(manifoldInterior 4 W) (ZMod 2) 2 ↔
      ∀ y ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2,
        cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 y y ∈
          relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary 4 W) 4 := by
  have hm : MapsTo (ContinuousMap.prodMap (ContinuousMap.id (manifoldInterior 4 W))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior 4 W, W)))
      (diagonal (manifoldInterior 4 W))ᶜ {p | (p.1 : W) ≠ p.2} := fun p hp e => hp (Subtype.ext e)
  obtain ⟨u', rfl⟩ := (bijective_map_offDiagonal hW (ZMod 2) (ZMod 2) 4 hm).2 u
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u'
  refine mem_singularCoboundaries_iff_forall_square hW o v.2 (fun x hx => hu x ?_) φ.2 ?_
  · -- the restriction to the slice over `x`
    have h0 : (Submodule.Quotient.mk (relativeCocycleMap (ZMod 2) (ZMod 2) 4
        (⟨fun y => (x, y), Continuous.prodMk_right x⟩ : C(W, ↥(manifoldInterior 4 W) × W))
        (show MapsTo _ {(x : W)}ᶜ {p | (p.1 : W) ≠ p.2} from fun y hy e => hy e.symm) v) :
          relativeCohomology (ZMod 2) W (ZMod 2) {(x : W)}ᶜ 4) = 0 :=
      (relativeCohomology.mk_eq_zero_iff _).2 hx
    exact (congrArg (relativeCohomology.map (ZMod 2) (ZMod 2) 4
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior 4 W), W))
      (show MapsTo _ {x}ᶜ {(x : W)}ᶜ from fun y hy e => hy (Subtype.ext e))) h0).trans (map_zero _)
  · have h1 : cupLeft (singularCocycleMap (ZMod 2) (ZMod 2) 2 ⟨Prod.fst, continuous_fst⟩ φ)
        {p : ↥(manifoldInterior 4 W) × W | (p.1 : W) ≠ p.2} 4 (Submodule.Quotient.mk v) =
          steenrodSq 2 _ (Nat.add_comm 4 2) (Submodule.Quotient.mk v) := by
      refine (bijective_map_offDiagonal hW (ZMod 2) (ZMod 2) (2 + 4) hm).1 ?_
      rw [map_cupLeft, map_steenrodSq]
      exact h
    exact (relativeCohomology.mk_eq_mk_iff
      (⟨cup 2 4 (pullFst _ W 2 φ.1) v.1, cochainCupAux_mem_relativeCochains_right
        (LinearMap.mul (ZMod 2) (ZMod 2)) v.2.1 2 6 _, cochainCup_mem_singularCocycles
          (p := 2) (q := 4) (LinearMap.mul (ZMod 2) (ZMod 2)) (pullFst_mem φ.2) v.2.2⟩ :
        relativeCocycles (ZMod 2) (↥(manifoldInterior 4 W) × W) (ZMod 2) {p | (p.1 : W) ≠ p.2} 6)
      ⟨cochainCupI 2 4 4 6 v.1 v.1, cochainCupI_self_mem_relativeCocycles 2 6 v.2⟩).1 h1

/-- The space `W` is a compact topological four-manifold with `w₁ = 0` and `w₂ = 0`: it is
orientable, and the second Stiefel–Whitney class of its interior, that of the tangent microbundle,
is zero. -/
def IsStiefelWhitneySpin (W : Type) [TopologicalSpace W] : Prop :=
  IsTopologicalManifold 4 W ∧ CompactSpace W ∧ Nonempty (Orientation 4 W) ∧
    IsSecondStiefelWhitneyClass 4 ↥(manifoldInterior 4 W) 0

/-- **Spin means `w₁ = 0` and `w₂ = 0`**, for every compact topological four-manifold, with boundary
or without. -/
theorem isSpinFourManifold_iff_stiefelWhitney (W : Type) [TopologicalSpace W] :
    IsSpinFourManifold W ↔ IsStiefelWhitneySpin W := by
  refine and_congr_right fun hW => and_congr_right fun hc => and_congr_right fun ⟨o⟩ => ?_
  have := hW.1
  have := hW.2.1
  constructor
  · intro h
    obtain ⟨w, ⟨u, hu, φ, rfl, hφ⟩, -⟩ := existsUnique_isSecondStiefelWhitneyClass
      (M := ↥(manifoldInterior 4 W)) hW.exists_chart_manifoldInterior
    exact ⟨u, hu, φ, singularCohomologyB.mk_eq_zero_iff.2
      ((mem_singularCoboundaries_iff_of_isDiagonalClass hW o hu hφ).2 h), hφ⟩
  · rintro ⟨u, hu, φ, h0, hφ⟩
    exact (mem_singularCoboundaries_iff_of_isDiagonalClass hW o hu hφ).1
      (singularCohomologyB.mk_eq_zero_iff.1 h0)

end TopManifold
