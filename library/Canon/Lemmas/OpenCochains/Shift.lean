/-
The cup product with a relative cocycle of degree four.
-/
import Canon.Lemmas.OpenCochains.Transfer

/-!
# The product with a relative cocycle of degree four

The map `φ ↦ f^* φ ⌣ η` for a relative cocycle `η` of degree `4`, on the cochains of the base
shifted three times, and the passage of the exactness of its cone to parts of the base and along
homeomorphisms.

## Main definitions

* `OpenCochains.quadHom`: the map.

## Main results

* `OpenCochains.isExactAt_quadHom_of_restrict`, `OpenCochains.isExactAt_quadHom_of_homeomorph`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B B' W W' : Type} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace W] [TopologicalSpace W']

/-- The restriction of shifted systems. -/
def CochainSystem.Restriction.shift {S : CochainSystem.{0, 0} R B}
    {S' : CochainSystem.{0, 0} R B'} {U : Set B} (r : CochainSystem.Restriction S S' U) :
    CochainSystem.Restriction S.shift S'.shift U where
  res n := r.res (n - 1)
  res_d n x := by
    cases n with
    | zero => exact map_zero _
    | succ m => exact r.res_d m x
  surjective n := r.surjective (n - 1)
  mem_iff n x := by
    cases n with
    | zero => exact iff_of_true trivial trivial
    | succ m => exact r.mem_iff m x

variable (R) in
/-- The cochains of a space shifted three times. -/
noncomputable abbrev baseThree (B : Type) [TopologicalSpace B] : CochainSystem.{0, 0} R B :=
  (base R B).shift.shift.shift

variable (f : C(W, B)) {D : Set W}

/-- The map `φ ↦ f^* φ ⌣ η` for a relative cocycle `η` of degree `4`. -/
noncomputable def quadHom (η : relativeCocycles R W R D 4) :
    CochainSystem.Hom (baseThree R B) (pair R f D) where
  app n := match n with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | m + 3 => cupApp f η m (m + 4)
  d_app n x := by
    match n with
    | 0 => exact map_zero _
    | 1 => exact map_zero _
    | 2 =>
      change _ = cupApp f η 0 4 (0 : relativeCochains R B R (∅ : Set B) 0)
      rw [map_zero]
      exact map_zero _
    | m + 3 =>
      refine Subtype.ext ?_
      change singularCoboundary R W R (m + 4)
          (cochainCupAux (LinearMap.mul R R) m 4 (m + 4) (singularCochainMap R R m f x.1) η.1) =
        cochainCupAux (LinearMap.mul R R) (m + 1) 4 (m + 4 + 1)
          (singularCochainMap R R (m + 1) f (singularCoboundary R B R m x.1)) η.1
      rw [singularCochainMap_singularCoboundary]
      exact singularCoboundary_cochainCupAux_of_cocycle _ η.2.2
  app_mem U n x hx := by
    match n with
    | 0 => exact Submodule.zero_mem _
    | 1 => exact Submodule.zero_mem _
    | 2 => exact Submodule.zero_mem _
    | m + 3 => exact cupApp_mem f η m (m + 4) U x hx

/-- The cone of the product is exact over `U` when that of the restricted product is exact. -/
theorem isExactAt_quadHom_of_restrict {U : Set B} {η : relativeCocycles R W R D 4} {n : ℕ}
    (h : (CochainSystem.cone (quadHom (overMap f U) (restrictCocycle f U η))).IsExactAt univ n) :
    (CochainSystem.cone (quadHom f η)).IsExactAt U n :=
  h.of_restriction ((baseRestriction U).shift.shift.shift.cone (f := quadHom f η)
    (f' := quadHom (overMap f U) (restrictCocycle f U η)) (pairRestriction f D U)
    fun m a => by
    match m with
    | 0 => exact map_zero _
    | 1 => exact map_zero _
    | 2 => exact map_zero _
    | k + 3 => exact restrictOver_cupApp f U η k (k + 4) a)

variable {f} {f' : C(W', B)} {D' : Set W'} {h : W' ≃ₜ W}

/-- Exactness of the cone, along a homeomorphism. -/
theorem isExactAt_quadHom_of_homeomorph (hf : ∀ x, f' x = f (h x)) (hD : D' = h ⁻¹' D)
    {η : relativeCocycles R W R D 4} {η' : relativeCocycles R W' R D' 4}
    (hη : η'.1 = singularCochainMap R R 4 (h : C(W', W)) η.1) {n : ℕ}
    (he : (CochainSystem.cone (quadHom f' η')).IsExactAt univ n) :
    (CochainSystem.cone (quadHom f η)).IsExactAt univ n :=
  he.of_restriction ((CochainSystem.Restriction.refl (baseThree R B)).cone (f := quadHom f η)
    (f' := quadHom f' η') (homeomorphRestriction hD)
    fun m a => by
    match m with
    | 0 => exact map_zero _
    | 1 => exact map_zero _
    | 2 => exact map_zero _
    | k + 3 => exact homeomorphRestriction_cupApp hf hD hη k (k + 4) a)

end OpenCochains
