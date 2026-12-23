/-
Transfer of exactness along homeomorphisms.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.OpenCochains.CupHom

/-!
# Transfer along homeomorphisms

A homeomorphism over the base between two pairs carries exactness of the cone of a cup product to
exactness of the cone of the pulled back cup product.

## Main results

* `OpenCochains.isExactAt_cupHom_of_homeomorph`, `OpenCochains.isExactAt_thomHom_of_homeomorph`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W W' : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace W'] {f : C(W, B)} {f' : C(W', B)} {D : Set W} {D' : Set W'}

/-- A cochain vanishes over the whole base exactly when it is zero. -/
theorem mem_pairVanish_univ_iff {n : ℕ} {x : relativeCochains R W R D n} :
    x ∈ pairVanish R f D univ n ↔ x.1 = 0 := by
  rw [mem_pairVanish_iff, preimage_univ, isVanishingOn_univ_iff]

/-- The trivial restriction to the whole base. -/
def CochainSystem.Restriction.refl (S : CochainSystem.{0, 0} R B) :
    CochainSystem.Restriction S S univ where
  res _ := LinearMap.id
  res_d _ _ := rfl
  surjective _ := Function.surjective_id
  mem_iff _ _ := Iff.rfl

variable {h : W' ≃ₜ W}

/-- The pull-back along a homeomorphism of pairs over the base, as a restriction. -/
noncomputable def homeomorphRestriction (hD : D' = h ⁻¹' D) :
    CochainSystem.Restriction (pair R f D) (pair R f' D') univ where
  res n := ((singularCochainMap R R n (h : C(W', W))).comp
    (relativeCochains R W R D n).subtype).codRestrict _ fun x =>
      singularCochainMap_mem_relativeCochains_of_mapsTo R R n _
        (fun y hy => by rw [hD] at hy; exact hy) x.2
  res_d n x := Subtype.ext (singularCochainMap_singularCoboundary R R n _ _)
  surjective n χ := by
    refine ⟨⟨singularCochainMap R R n (h.symm : C(W, W')) χ.1,
      singularCochainMap_mem_relativeCochains_of_mapsTo R R n _
        (fun y hy => by rw [hD]; change h (h.symm y) ∈ D; rwa [h.apply_symm_apply]) χ.2⟩, ?_⟩
    refine Subtype.ext ?_
    change singularCochainMap R R n (h : C(W', W))
      (singularCochainMap R R n (h.symm : C(W, W')) χ.1) = χ.1
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
      show (h.symm : C(W, W')).comp (h : C(W', W)) = ContinuousMap.id W' from
        ContinuousMap.ext h.symm_apply_apply, singularCochainMap_id]
    rfl
  mem_iff n x := by
    rw [mem_pairVanish_univ_iff, mem_pairVanish_univ_iff]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have e := congrArg (singularCochainMap R R n (h.symm : C(W, W'))) hx
      change singularCochainMap R R n (h.symm : C(W, W'))
        (singularCochainMap R R n (h : C(W', W)) x.1) = _ at e
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
        show (h : C(W', W)).comp (h.symm : C(W, W')) = ContinuousMap.id W from
          ContinuousMap.ext h.apply_symm_apply, singularCochainMap_id, map_zero] at e
      exact e
    · change singularCochainMap R R n (h : C(W', W)) x.1 = 0
      rw [hx, map_zero]

/-- The pull-back commutes with the products. -/
theorem homeomorphRestriction_cupApp (hf : ∀ x, f' x = f (h x)) (hD : D' = h ⁻¹' D) {q : ℕ}
    {η : relativeCocycles R W R D q} {η' : relativeCocycles R W' R D' q}
    (hη : η'.1 = singularCochainMap R R q (h : C(W', W)) η.1) (p N : ℕ)
    (x : relativeCochains R B R (∅ : Set B) p) :
    (homeomorphRestriction (f := f) (f' := f') hD).res N (cupApp f η p N x) =
      cupApp f' η' p N x := by
  refine Subtype.ext ?_
  change singularCochainMap R R N (h : C(W', W))
      (cochainCupAux (LinearMap.mul R R) p q N (singularCochainMap R R p f x.1) η.1) =
    cochainCupAux (LinearMap.mul R R) p q N (singularCochainMap R R p f' x.1) η'.1
  rw [hη, singularCochainMap_cochainCupAux, show f' = f.comp (h : C(W', W)) from
    ContinuousMap.ext hf, singularCochainMap_comp, LinearMap.comp_apply]

/-- Exactness of the cone of a cup product with a class of degree `1`, along a homeomorphism. -/
theorem isExactAt_cupHom_of_homeomorph (hf : ∀ x, f' x = f (h x)) (hD : D' = h ⁻¹' D)
    {η : relativeCocycles R W R D 1} {η' : relativeCocycles R W' R D' 1}
    (hη : η'.1 = singularCochainMap R R 1 (h : C(W', W)) η.1) {n : ℕ}
    (he : (CochainSystem.cone (cupHom f' η')).IsExactAt univ n) :
    (CochainSystem.cone (cupHom f η)).IsExactAt univ n :=
  he.of_restriction ((CochainSystem.Restriction.refl (base R B)).cone (f := cupHom f η)
    (f' := cupHom f' η') (homeomorphRestriction hD)
    fun m a => homeomorphRestriction_cupApp hf hD hη m (m + 1) a)

/-- Exactness of the cone of a cup product with a class of degree `2`, along a homeomorphism. -/
theorem isExactAt_thomHom_of_homeomorph (hf : ∀ x, f' x = f (h x)) (hD : D' = h ⁻¹' D)
    {η : relativeCocycles R W R D 2} {η' : relativeCocycles R W' R D' 2}
    (hη : η'.1 = singularCochainMap R R 2 (h : C(W', W)) η.1) {n : ℕ}
    (he : (CochainSystem.cone (thomHom f' η')).IsExactAt univ n) :
    (CochainSystem.cone (thomHom f η)).IsExactAt univ n :=
  he.of_restriction ((CochainSystem.Restriction.refl (base R B).shift).cone (f := thomHom f η)
    (f' := thomHom f' η') (homeomorphRestriction hD)
    fun m a => by
    cases m with
    | zero => exact map_zero _
    | succ k => exact homeomorphRestriction_cupApp hf hD hη k (k + 2) a)

end OpenCochains
