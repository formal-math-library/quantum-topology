/-
The unit class in the cohomology of a space relative to the empty subset.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The unit class

The constant singular `0`-cochain with value `1` is a cocycle.  It is a relative cocycle of
`(X, S)` exactly when no point lies in `S`; its class in `H^0(X, ∅; R)` is the unit class, the
unit of the cup product.

* `AlgebraicTopology.relativeCohomology.unitClass`: the unit class of `H^0(X, S; R)` for a subset
  `S` without points.
* `AlgebraicTopology.relativeCohomology.map_unitClass`: pull-backs preserve the unit class.
* `AlgebraicTopology.relativeCohomology.existsUnique_eq_smul_unitClass`: in a path-connected
  space, `H^0` is free on the unit class.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The constant `0`-cochain with value `1` is a relative cocycle of `(X, S)` when `S` has no
point. -/
theorem functionCochain_one_mem_relativeCocycles {S : Set X} (hS : S = ∅) :
    functionCochain R (fun _ : X => (1 : R)) ∈ relativeCocycles R X R S 0 := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
  · exact absurd (hσ default) (by rw [hS]; exact Set.notMem_empty _)
  · exact mem_singularCocycles_iff.1
      ((mem_singularCocycles_zero_iff (R := R)).2 fun x y _ => by
        rw [functionCochain_vertexAt, functionCochain_vertexAt])

namespace relativeCohomology

/-- The **unit class** of `H^0(X, S; R)`, for a subset `S` of `X` without points: the class of
the constant `0`-cochain with value `1`. -/
noncomputable def unitClass {S : Set X} (hS : S = ∅) : relativeCohomology R X R S 0 :=
  Submodule.Quotient.mk ⟨_, functionCochain_one_mem_relativeCocycles R hS⟩

/-- The pull-back of the unit class along a continuous map is the unit class. -/
theorem map_unitClass {S : Set X} {T : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (hS : S = ∅) (hT : T = ∅) : map R R 0 f hf (unitClass R hT) = unitClass R hS :=
  rfl

/-- In a nonempty space a multiple of the unit class vanishes only for the multiplier zero. -/
theorem smul_unitClass_eq_zero_iff [Nonempty X] {S : Set X} (hS : S = ∅) (r : R) :
    r • unitClass R hS = 0 ↔ r = 0 := by
  constructor
  · intro h
    have h' : (Submodule.Quotient.mk
        (r • (⟨_, functionCochain_one_mem_relativeCocycles R hS⟩ : relativeCocycles R X R S 0)) :
          relativeCohomology R X R S 0) = 0 := h
    rw [mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff] at h'
    have hx := congrFun h' (SingularSimplex.vertexAt (Classical.arbitrary X))
    change r • functionCochain R (fun _ : X => (1 : R))
      (SingularSimplex.vertexAt (Classical.arbitrary X)) = 0 at hx
    rwa [functionCochain_vertexAt, smul_eq_mul, mul_one] at hx
  · rintro rfl
    exact zero_smul _ _

/-- In a path-connected space every class of `H^0(X; R)` is a multiple of the unit class, with a
unique multiplier: `H^0(X; R)` is free on the unit class. -/
theorem existsUnique_eq_smul_unitClass [PathConnectedSpace X] {S : Set X} (hS : S = ∅)
    (c : relativeCohomology R X R S 0) : ∃! r : R, c = r • unitClass R hS := by
  have : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hcoc := (mem_singularCocycles_zero_iff (R := R)).1
    (mem_singularCocycles_iff.2 (mem_relativeCocycles_iff.1 φ.2).2)
  have hex : (Submodule.Quotient.mk φ : relativeCohomology R X R S 0) =
      (φ : singularCochain X R 0) (SingularSimplex.vertexAt (Classical.arbitrary X)) •
        unitClass R hS := by
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun v => ?_))
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
    change (φ : singularCochain X R 0) (SingularSimplex.vertexAt a) =
      (φ : singularCochain X R 0) (SingularSimplex.vertexAt (Classical.arbitrary X)) •
        functionCochain R (fun _ : X => (1 : R)) (SingularSimplex.vertexAt a)
    rw [functionCochain_vertexAt, smul_eq_mul, mul_one]
    exact hcoc a _ (PathConnectedSpace.joined a _)
  refine ⟨_, hex, fun r hr => ?_⟩
  have h0 : (r - (φ : singularCochain X R 0)
      (SingularSimplex.vertexAt (Classical.arbitrary X))) • unitClass R hS = 0 := by
    rw [sub_smul, ← hr, ← hex, sub_self]
  exact sub_eq_zero.1 ((smul_unitClass_eq_zero_iff R hS _).1 h0)

/-- A bijective linear map carries a free generator to a free generator. -/
theorem existsUnique_eq_smul_map_of_bijective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Bijective f) {u : M}
    (hu : ∀ c : M, ∃! r : R, c = r • u) (c : N) : ∃! r : R, c = r • f u := by
  obtain ⟨c', rfl⟩ := hf.2 c
  obtain ⟨r, hr, huniq⟩ := hu c'
  refine ⟨r, ?_, fun s hs => huniq s (hf.1 ?_)⟩
  · change f c' = r • f u
    rw [← map_smul, ← hr]
  · rw [hs, map_smul]

end relativeCohomology

end AlgebraicTopology
