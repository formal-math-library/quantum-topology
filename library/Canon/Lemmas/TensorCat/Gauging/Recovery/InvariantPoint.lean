/-
An invariant vector of the functions on a group tensored with a representation.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber

/-!
# The invariant vector `∑_g δ_g ⊗ g x`

For a finite dimensional representation `V` of a finite group `G` and a vector `x` of `V` the
vector `∑_g δ_g ⊗ g x` of the functions on `G` tensored with `V` is invariant, `G` translating
the functions on the left.  It is a morphism from the trivial representation.

## Main definitions

* `TensorCat.Gauging.invariantPoint V x`: this morphism.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

open Classical in
/-- The vector `∑_g δ_g ⊗ g x`. -/
def invariantVec (V : Rep.FinDim k G) (x : V.obj.V) : (G → k) ⊗[k] V.obj.V :=
  letI := Fintype.ofFinite G
  ∑ g : G, (Pi.single g (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ g x

/-- The vector `∑_g δ_g ⊗ g x`, for any enumeration of the group. -/
theorem invariantVec_eq [Fintype G] [DecidableEq G] (V : Rep.FinDim k G) (x : V.obj.V) :
    invariantVec V x = ∑ g : G, (Pi.single g (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ g x := by
  unfold invariantVec
  convert rfl

/-- The vector `∑_g δ_g ⊗ g x` is invariant. -/
theorem invariantVec_invariant (V : Rep.FinDim k G) (x : V.obj.V) (h : G) :
    TensorProduct.map (LinearMap.funLeft k k fun y : G => h⁻¹ * y) (V.obj.ρ h)
      (invariantVec V x) = invariantVec V x := by
  classical
  let : Fintype G := Fintype.ofFinite G
  rw [invariantVec_eq, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  have hδ : LinearMap.funLeft k k (fun y : G => h⁻¹ * y) (Pi.single g (1 : k)) =
      Pi.single (h * g) (1 : k) := by
    funext z
    simp [LinearMap.funLeft_apply, Pi.single_apply, inv_mul_eq_iff_eq_mul]
  rw [TensorProduct.map_tmul, hδ, Equiv.coe_mulLeft, map_mul]
  rfl

/-- The vector `∑_g δ_g ⊗ g x` as a morphism from the trivial representation. -/
def invariantPoint (V : Rep.FinDim k G) (x : V.obj.V) :
    𝟙_ (Rep.FinDim k G) ⟶ (Rep.FinDim.regularAlgebraMon k G).X ⊗ V :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.toSpanSingleton k _ (invariantVec V x), fun h => by
    refine LinearMap.ext_ring ?_
    exact ((one_smul k (invariantVec V x)).trans (invariantVec_invariant V x h).symm).trans
      (congrArg _ (one_smul k (invariantVec V x)).symm)⟩)

/-- The morphism at one. -/
theorem invariantPoint_one [Fintype G] [DecidableEq G] (V : Rep.FinDim k G) (x : V.obj.V) :
    (invariantPoint V x).hom.hom (1 : k) =
      ∑ g : G, (Pi.single g (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ g x :=
  (one_smul k (invariantVec V x)).trans (invariantVec_eq V x)

end TensorCat.Gauging
