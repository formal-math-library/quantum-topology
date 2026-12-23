/-
The weight projections of the Weyl modules of the restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneWeights

/-!
# The weight projections of the Weyl modules in rank one

In rank one the Weyl module of highest weight `n` has the coordinates
`Tilting.WeylModule.rankOneCoord`, and its `j`-th coordinate vector has weight `n - 2 j`, at every
unit `ζ` of every commutative ring.

* `Tilting.WeylModule.rankOneProj`: the coordinate projection onto the vectors of weight `y`.
* `Tilting.WeylModule.isCompl_weightSpace_rankOne`: every weight space is complementary to the
  span of the others, so the module is the direct sum of its weight spaces.
* `Tilting.WeylModule.projection_weightSpace_rankOne`: the projection onto a weight space along
  the others is the coordinate projection.
* `Tilting.WeylModule.action_E_of_lt`: the divided powers `E^(r)`, `r > n`, act as `0`.
-/

namespace Tilting

namespace WeylModule

open QuantumGroup

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) (B : Type*) [CommRing B] (ζ : Bˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- The projection of the Weyl module of highest weight `n` in rank one onto its vectors of
weight `y`: it keeps the coordinates `j` with `n - 2 j = y` and kills the others. -/
noncomputable def rankOneProj (y : I → ℤ) : Module.End B (WeylModule C B ζ x) :=
  (rankOneCoord C B ζ x n hx).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun j : Fin (n + 1) =>
      if y default = (n : ℤ) - 2 * ((j : ℕ) : ℤ) then LinearMap.proj j else 0) ∘ₗ
    (rankOneCoord C B ζ x n hx).toLinearMap

/-- The coordinates of the weight projections in rank one. -/
theorem rankOneCoord_rankOneProj (y : I → ℤ) (w : WeylModule C B ζ x) (j : Fin (n + 1)) :
    rankOneCoord C B ζ x n hx (rankOneProj C B ζ x n hx y w) j =
      if y default = (n : ℤ) - 2 * ((j : ℕ) : ℤ) then rankOneCoord C B ζ x n hx w j else 0 := by
  rw [rankOneProj, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- A vector of the Weyl module of highest weight `n` in rank one has weight `y` if and only if
each of its coordinates is multiplied in the same way by the scalars of the weight `y` and by
those of its own weight `n - 2 j`. -/
theorem mem_weightSpace_iff_rankOneCoord (y : I → ℤ) (w : WeylModule C B ζ x) :
    w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y ↔
      ∀ j : Fin (n + 1),
        (((ζ ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Bˣ) : B) *
            rankOneCoord C B ζ x n hx w j =
          (((ζ ^ C.d default) ^ y default : Bˣ) : B) * rankOneCoord C B ζ x n hx w j ∧
        ∀ t : ℕ, qBinomialInt (ζ ^ C.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) t *
            rankOneCoord C B ζ x n hx w j =
          qBinomialInt (ζ ^ C.d default) (y default) t * rankOneCoord C B ζ x n hx w j := by
  constructor
  · intro h j
    obtain ⟨hK, hb⟩ := h default
    refine ⟨?_, fun t => ?_⟩
    · have h1 := congrArg (fun u => rankOneCoord C B ζ x n hx u j) hK
      simp only [← smul_eq_action, rankOneCoord_K_root_smul, map_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      exact h1
    · have h1 := congrArg (fun u => rankOneCoord C B ζ x n hx u j) (hb t)
      simp only [← smul_eq_action, rankOneCoord_kBinomial_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, add_zero] at h1
      exact h1
  · intro h i
    obtain rfl := Unique.eq_default i
    refine ⟨?_, fun t => ?_⟩
    · apply (rankOneCoord C B ζ x n hx).injective
      ext j
      rw [← smul_eq_action, rankOneCoord_K_root_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      exact (h j).1
    · apply (rankOneCoord C B ζ x n hx).injective
      ext j
      rw [← smul_eq_action, rankOneCoord_kBinomial_smul, map_smul, Pi.smul_apply, smul_eq_mul,
        add_zero]
      exact (h j).2 t

/-- The weight projection of weight `y` maps into the weight space of weight `y`. -/
theorem rankOneProj_mem_weightSpace (y : I → ℤ) (w : WeylModule C B ζ x) :
    rankOneProj C B ζ x n hx y w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y := by
  rw [mem_weightSpace_iff_rankOneCoord C B ζ x n hx]
  intro j
  rw [rankOneCoord_rankOneProj]
  split_ifs with h
  · rw [h]
    exact ⟨rfl, fun _ => rfl⟩
  · simp

/-- The weight projection of weight `y` is the identity on the weight space of weight `y`. -/
theorem rankOneProj_of_mem_weightSpace (y : I → ℤ) (w : WeylModule C B ζ x)
    (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C B ζ x) y) :
    rankOneProj C B ζ x n hx y w = w := by
  apply (rankOneCoord C B ζ x n hx).injective
  ext j
  rw [rankOneCoord_rankOneProj]
  split_ifs with h
  · rfl
  · exact (rankOneCoord_eq_zero_of_mem_weightSpace C B ζ x n hx hw j h).symm

/-- The weight projections for different weights are orthogonal. -/
theorem rankOneProj_rankOneProj_of_ne (y z : I → ℤ) (h : z ≠ y) (w : WeylModule C B ζ x) :
    rankOneProj C B ζ x n hx y (rankOneProj C B ζ x n hx z w) = 0 := by
  have hne : z default ≠ y default := fun e =>
    h (funext fun i => by rw [Unique.eq_default i, e])
  apply (rankOneCoord C B ζ x n hx).injective
  ext j
  rw [rankOneCoord_rankOneProj, rankOneCoord_rankOneProj, map_zero, Pi.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h2.trans h1.symm) hne
  · rfl
  · rfl

/-- The weights `n, n - 2, …, -n` of the Weyl module of highest weight `n` in rank one. -/
noncomputable def rankOneWeights : Finset (I → ℤ) :=
  Finset.univ.image fun j : Fin (n + 1) => fun _ : I => (n : ℤ) - 2 * ((j : ℕ) : ℤ)

/-- The weight projection of a weight other than `n, n - 2, …, -n` is `0`. -/
theorem rankOneProj_of_notMem {y : I → ℤ} (hy : y ∉ rankOneWeights (I := I) n) :
    rankOneProj C B ζ x n hx y = 0 := by
  ext w
  apply (rankOneCoord C B ζ x n hx).injective
  ext j
  rw [rankOneCoord_rankOneProj, LinearMap.zero_apply, map_zero, Pi.zero_apply, if_neg]
  intro h
  refine hy (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
  exact funext fun i => by rw [Unique.eq_default i, h]

/-- The weight projections of the weights `n, n - 2, …, -n` add up to the identity. -/
theorem sum_rankOneProj (w : WeylModule C B ζ x) :
    ∑ z ∈ rankOneWeights (I := I) n, rankOneProj C B ζ x n hx z w = w := by
  classical
  apply (rankOneCoord C B ζ x n hx).injective
  ext j
  rw [map_sum, Finset.sum_apply]
  simp only [rankOneCoord_rankOneProj]
  rw [Finset.sum_eq_single (fun _ : I => (n : ℤ) - 2 * ((j : ℕ) : ℤ))]
  · rw [if_pos rfl]
  · intro z _ hz
    rw [if_neg]
    intro h
    exact hz (funext fun i => by rw [Unique.eq_default i, h])
  · intro h
    exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h

include hx in
/-- Every weight space of the Weyl module of highest weight `n` in rank one is complementary to
the span of the weight spaces of the other weights. -/
theorem isCompl_weightSpace_rankOne (y : I → ℤ) :
    IsCompl (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
      (⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C B ζ x) z) :=
  isCompl_iSup_of_projections
    (fun y => RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
    (rankOneProj C B ζ x n hx) (rankOneWeights n) (rankOneProj_mem_weightSpace C B ζ x n hx)
    (rankOneProj_of_mem_weightSpace C B ζ x n hx) (rankOneProj_rankOneProj_of_ne C B ζ x n hx)
    (sum_rankOneProj C B ζ x n hx) y

/-- The projection of the Weyl module of highest weight `n` in rank one onto its weight space of
weight `y` along the span of the other weight spaces is the coordinate projection
`rankOneProj`. -/
theorem projection_weightSpace_rankOne (y : I → ℤ)
    (h : IsCompl (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
      (⨆ z : {z : I → ℤ // z ≠ y},
        RestrictedUq.weightSpace (WeylModule.action C B ζ x) z)) :
    (RestrictedUq.weightSpace (WeylModule.action C B ζ x) y).projection
        (⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C B ζ x) z) h =
      rankOneProj C B ζ x n hx y :=
  projection_eq_of_projections
    (fun y => RestrictedUq.weightSpace (WeylModule.action C B ζ x) y)
    (rankOneProj C B ζ x n hx) (rankOneWeights n) (rankOneProj_mem_weightSpace C B ζ x n hx)
    (rankOneProj_of_mem_weightSpace C B ζ x n hx) (rankOneProj_rankOneProj_of_ne C B ζ x n hx)
    (sum_rankOneProj C B ζ x n hx) y h

include hx in
/-- The divided powers `E^(r)`, `r > n`, act as `0` on the Weyl module of highest weight `n` in
rank one. -/
theorem action_E_of_lt (i : I) {r : ℕ} (hr : n < r) :
    WeylModule.action C B ζ x (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) = 0 := by
  ext w
  apply (rankOneCoord C B ζ x n hx).injective
  rw [← smul_eq_action, rankOneCoord_E_smul, Sl2Weyl.EDiv_eq_zero_of_lt _ n hr]
  simp

end RankOne

end WeylModule

end Tilting
