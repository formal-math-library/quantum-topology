/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.ReshetikhinTuraev.ColourSum
import Canon.Lemmas.ReshetikhinTuraev.InvariantTransfer
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical

/-!
# Surgery on a knot and Gauss sums

The modular category of graded vector spaces of a finite abelian group `G`, with the braiding `c`
of an abelian 3-cocycle, sees only the linking matrix of a framed link. So the invariant of the
closed oriented 3-manifold obtained by surgery on a knot with framing `f` is the Gauss sum
`∑_g c(g, g) ^ f`, normalised.

For the semion category over the complex numbers, with `D = √2`, the 3-sphere has the invariant
`1 / √2`. The lens spaces `L(p, 1)` are the results of surgery on the unknot with framing `p`; so
`L(2, 1)` has the invariant `0` and `L(3, 1)` has the invariant `-i / √2`.

## Main results

* `ReshetikhinTuraev.isInvariant_vecG_of_isSurgery`: surgery on a knot, for graded vector spaces.
* `ReshetikhinTuraev.isInvariant_semion_sphere_complex`: the semion category on the 3-sphere.
* `ReshetikhinTuraev.exists_isInvariant_semion_lensSpace`: the semion category on the lens spaces
  `L(p, 1)`; with the suffixes `_two` and `_three` for `p = 2` and `p = 3`.
-/

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

open braidClosureValue

universe u v

section Graded

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- The endomorphisms of a simple graded vector space are the scalars. -/
theorem isSimpleObject_vecG {ζ : mulAbelianCocycles₃ G kˣ}
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (_ : Simple X) : IsSimpleObject k X := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
  exact (VecG.isSimpleObject_single (X.deg i)).of_iso (asIso (VecG.incl X i))

variable [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ) (D : k) {n : ℕ}
  {w : List (Fin (n - 1) × Bool)}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {e : Fin 1 → Component w}

/-- In graded vector spaces the value of a closed braid that is a knot with framing `f` is the Gauss
sum `∑_g c(g, g) ^ f`, normalised: it is multiplied by `Δ ^ σ D ^ (-σ - 2)`, where
`Δ = ∑_g c(g, g)⁻¹` and `σ` is the sign of `f`. -/
theorem ofFamily_vecG_of_isFramedClosure (h : Braid.IsFramedClosure w L e) :
    ofFamily k (VecG.twist ζ) (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D w =
      (∑ g, (ζ.1.2 g g : k)⁻¹) ^ (L.framing 0).sign * D ^ (-(L.framing 0).sign - 2) *
        ∑ g, (ζ.1.2 g g : k) ^ L.framing 0 := by
  have hE := Equiv.ofBijective e h.bijective
  let _ : Unique (Component w) := hE.symm.unique
  obtain ⟨-, -, -, -, -, hfr⟩ := id h
  have h0 : linkingMatrix w default default = L.framing 0 := by
    rw [hfr 0]
    congr 1 <;> exact Subsingleton.elim _ _
  have hs : signature w = (L.framing 0).sign := by
    unfold signature
    rw [Matrix.signature_map_intCast_of_subsingleton _ default, h0]
  have hK : kirbySum k (VecG.twist ζ)
      (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) w =
        ∑ g, (ζ.1.2 g g : k) ^ L.framing 0 := by
    unfold kirbySum
    refine Fintype.sum_equiv (Equiv.funUnique _ G) _ _ fun col => ?_
    have hcol : col = fun _ => col default := funext fun c => by rw [Unique.eq_default c]
    rw [Fintype.prod_unique, VecG.ribbonScalarDim_twist_single, one_mul, hcol,
      endScalar_colouredTrace_vecG_const ζ (fun g => g) (col default) w, Fintype.sum_unique,
      Fintype.sum_unique, h0]
    simp
  have hG : gaussSumInv k (VecG.twist ζ)
      (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = ∑ g, (ζ.1.2 g g : k)⁻¹ := by
    unfold gaussSumInv
    simp [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single]
  unfold ofFamily
  rw [hs, hK, hG, Fintype.card_unique]
  congr 3
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

variable {ζ D}

/-- **Surgery on a knot, for graded vector spaces.** An oriented 3-manifold that is obtained by
surgery on a knot with framing `f` has as its invariant the Gauss sum `∑_g c(g, g) ^ f`, normalised:
it is multiplied by `Δ ^ σ D ^ (-σ - 2)`, where `Δ = ∑_g c(g, g)⁻¹` and `σ` is the sign of `f`. -/
theorem isInvariant_vecG_of_isSurgery (hζ : IsModular k (VecG.twist ζ))
    (hD : D ^ 2 = Fintype.card G) (h : Kirby.IsSurgery L M o) :
    IsInvariant k (VecG.twist ζ) D M o
      ((∑ g, (ζ.1.2 g g : k)⁻¹) ^ (L.framing 0).sign * D ^ (-(L.framing 0).sign - 2) *
        ∑ g, (ζ.1.2 g g : k) ^ L.framing 0) := by
  have := h.connectedSpace
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  let _ : Fintype (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
    Fintype.ofEquiv _ (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ))
  refine IsInvariant.of_isSurgeryValue hζ isSimpleObject_vecG ?_
    ⟨n, w, ⟨1, L, e, hw, h⟩, inferInstance, inferInstance, ?_⟩
  · rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card, hD]
  · rw [← ofFamily_vecG_of_isFramedClosure ζ D hw]
    exact ofFamily_congr _ (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)) _ _
      (fun g => (VecG.nonempty_out_simpleClassEquiv_iso k _ g).some.symm) D w

end Graded

section Semion

/-- The scalar `√2` is a square root of the number of simple objects of the semion category. -/
theorem sq_sqrt_two_eq_card : ((√2 : ℝ) : ℂ) ^ 2 = Fintype.card (Multiplicative (ZMod 2)) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
  norm_num [ZMod.card]

/-- **The semion on the 3-sphere.** The 3-sphere has the invariant `1 / √2`. -/
theorem isInvariant_semion_sphere_complex :
    IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (1 / (√2 : ℝ)) := by
  rw [one_div]
  refine isInvariant_sphere_inv _ _ _ VecG.isModular_semion isSimpleObject_vecG ?_
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card, sq_sqrt_two_eq_card]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The semion on a surgery along a knot.** Surgery on a knot with framing `f` gives a manifold
with the invariant `(1 - i) ^ σ (√2) ^ (-σ - 2) (1 + i ^ f)`, `σ` being the sign of `f`. -/
theorem isInvariant_semion_of_isSurgery
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Kirby.IsSurgery L M o) :
    IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M o
      ((1 - Complex.I) ^ (L.framing 0).sign * ((√2 : ℝ) : ℂ) ^ (-(L.framing 0).sign - 2) *
        (1 + Complex.I ^ L.framing 0)) := by
  have hsum (F : Multiplicative (ZMod 2) → ℂ) : ∑ g, F g = F 1 + F VecG.genTwo := by
    have : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
    rw [this, Finset.sum_pair VecG.one_ne_genTwo]
  have h1 := isInvariant_vecG_of_isSurgery VecG.isModular_semion sq_sqrt_two_eq_card h
  rw [hsum, hsum] at h1
  simpa [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit, sub_eq_add_neg] using h1

/-- **The semion on lens spaces.** For `p ≥ 1` surgery on the unknot with framing `p` gives a closed
oriented 3-manifold that is homeomorphic to the lens space `L(p, 1)` and has the invariant
`(1 - i) (1 + i ^ p) / (√2) ^ 3`. -/
theorem exists_isInvariant_semion_lensSpace {p : ℕ} (hp : 0 < p) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (⟨Knot.SphereTube.greatCircle, fun _ => p⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        M.carrier M.orientation ∧
      Nonempty (Manifold3.LensSpace p 1 ≃ₜ M.carrier) ∧
      IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M.carrier M.orientation
        ((1 - Complex.I) * (1 + Complex.I ^ p) / (√2 : ℝ) ^ 3) := by
  obtain ⟨M, _, _, _, o, _, h⟩ := Kirby.exists_isSurgery_of_intFramedLink
    (⟨Knot.SphereTube.greatCircle, fun _ => p⟩ :
      Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  have := h.compactSpace
  refine ⟨⟨M, o⟩, h, h.nonempty_homeomorph_lensSpace hp, ?_⟩
  have h1 := isInvariant_semion_of_isSurgery h
  have h2 : (-(1 : ℤ) - 2) = -((3 : ℕ) : ℤ) := by norm_num
  rw [Int.sign_natCast_of_ne_zero hp.ne', zpow_one, h2, zpow_neg, zpow_natCast, zpow_natCast] at h1
  convert h1 using 1
  ring

/-- The lens space `L(2, 1)` has the invariant `0` in the semion category: the Gauss sum `1 + i ^ 2`
vanishes. -/
theorem exists_isInvariant_semion_lensSpace_two :
    ∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (Manifold3.LensSpace 2 1 ≃ₜ M.carrier) ∧
      IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M.carrier M.orientation 0 := by
  obtain ⟨M, -, hM, h⟩ := exists_isInvariant_semion_lensSpace two_pos
  refine ⟨M, hM, ?_⟩
  rwa [Complex.I_sq, add_neg_cancel, mul_zero, zero_div] at h

/-- The lens space `L(3, 1)` has the invariant `-i / √2` in the semion category. -/
theorem exists_isInvariant_semion_lensSpace_three :
    ∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (Manifold3.LensSpace 3 1 ≃ₜ M.carrier) ∧
      IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M.carrier M.orientation
        (-Complex.I / (√2 : ℝ)) := by
  obtain ⟨M, -, hM, h⟩ := exists_isInvariant_semion_lensSpace three_pos
  refine ⟨M, hM, ?_⟩
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at h2
    norm_num at h2
  convert h using 1
  rw [div_eq_div_iff h0 (pow_ne_zero 3 h0)]
  linear_combination (-Complex.I * ((√2 : ℝ) : ℂ)) * h2 -
    ((√2 : ℝ) : ℂ) * (Complex.I - Complex.I ^ 2 + 1) * Complex.I_sq

end Semion

end ReshetikhinTuraev
