/-
The inclusion of the thickened closed half-plane into `ℝ³`, and the two smoothings of a crossing.
-/
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Lemmas.Manifold.HalfSpaceT2

/-!
# The thickened half-plane in `ℝ³`: the skein relations tell `A` from `A⁻¹`

The thickened closed half-plane `EuclideanHalfSpace 2 × ℝ` lies in `ℝ³`: the point at the height
`t` over `(x, y)` is the point `(x, y, t)`.  This inclusion is smooth, injective and preserves
orientation, so it carries framed links to framed links and skein triples to skein triples, and
it induces a linear map of Kauffman bracket skein modules.

At a primitive twelfth root of unity `A` the skein module of `ℝ³` carries the linking functional
`[L] ↦ (-1) ^ c (-A³) ^ σ`, with `c` the number of components and `σ` the total self-linking
number modulo `4` of `L` (`Skein.linkingFunctional`), which takes opposite values on the two
smoothings of a crossing.  Hence the skein relation with `A` and `A⁻¹` exchanged fails for every
skein triple of `ℝ³`, and, through the inclusion, for every skein triple of links of the
half-plane without marked points: the expression `L₊ - A⁻¹ L₀ - A L∞` is not a combination of
skein relations.

## Main definitions and results

* `Skein.HalfPlaneBand.thickenedInclusion`, `contMDiff_thickenedInclusion`,
  `injective_thickenedInclusion`, `preserves_thickenedInclusion`: the inclusion and its
  properties.
* `Skein.mk_ne_inv_smul_add_smul_of_isSkeinTriple`: in `ℝ³`, `[L₊] ≠ A⁻¹ [L₀] + A [L∞]`.
* `Skein.HalfPlaneBand.swapped_skeinExpression_notMem_span`: in the half-plane without marked
  points, `L₊ - A⁻¹ L₀ - A L∞` is not in the span of the skein relations.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **The skein module of `ℝ³` tells `A` from `A⁻¹`.**  Let `A` be a primitive twelfth root of
unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  Then for every skein triple
`(L₊, L₀, L∞)` of `ℝ³` with its standard orientation the skein relation with `A` and `A⁻¹`
exchanged fails: `[L₊] ≠ A⁻¹ [L₀] + A [L∞]`.  Indeed the linking functional takes opposite
values, which are units, on `L₀` and `L∞`. -/
theorem mk_ne_inv_smul_add_smul_of_isSkeinTriple (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Lp ≠
      ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 +
        (A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
  set a : R := (A : R) with ha
  set b : R := ((A⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6' : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * hA
  have hA12 : A ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination (a ^ 6 - 1) * h6'
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    linear_combination b ^ 2 * hA + (-(a ^ 3 * b) - a ^ 2 + a * b + 1) * hab
  have hδ : -a ^ 2 - b ^ 2 = -1 := by linear_combination -hsq
  have hκ2 : ((linkingUnit R A 1 ^ (2 : ℤ) : Rˣ) : R) = -1 := by
    have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -a ^ 3 := by
      simp [linkingUnit, ha]
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hκ]
    linear_combination h6'
  -- the value of the linking functional on `L₀` is a unit
  have hunit : IsUnit (linkingValue R A 1 L0) := by
    unfold linkingValue
    rw [← ha, ← hb, hδ]
    exact ((isUnit_one.neg).pow _).mul ((linkingUnit R A 1).isUnit.pow _)
  -- the two smoothings have opposite values
  have hopp : linkingValue R A 1 Li = -linkingValue R A 1 L0 := by
    have tab := h.selfLinking_cases_euclidean
    unfold linkingValue
    rw [← ha, ← hb, hδ]
    rcases tab with ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩
    · have hs : Li.selfLinking = L0.selfLinking + ((2 : ℤ) : ZMod 4) := by
        rw [s0, si]
        push_cast
        ring
      rw [linkingUnit_pow_val hA12 1 hs, hκ2, show Li.numComponentsB = L0.numComponentsB by omega]
      ring
    · rw [si, ← s0, c0, ci, pow_succ]
      ring
    · rw [si, ← s0, c0, ci, pow_succ]
      ring
  intro heq
  -- the true skein relation and the exchanged one, under the linking functional
  have h1 := congrArg (linkingFunctional R A hA12) heq
  rw [SkeinModule.mk_skeinTriple (Manifold.Orientation.euclidean 3) R A h] at h1
  simp only [map_add, map_smul, linkingFunctional_mk, smul_eq_mul, hopp, ← ha, ← hb] at h1
  -- `2 (A - A⁻¹)` times a unit vanishes, and `A - A⁻¹` is a unit: so `2 = 0`
  have h2 : (2 : R) * linkingValue R A 1 L0 = 0 := by
    have hu : (a - b) * (b - a) = 1 := by linear_combination -hsq + 2 * hab
    linear_combination (b - a) * h1 - (2 * linkingValue R A 1 L0) * hu
  have two : (2 : R) = 0 := hunit.mul_left_eq_zero.1 h2
  apply h6
  rw [h6']
  linear_combination -two

namespace HalfPlaneBand

/-- The inclusion of the thickened closed half-plane into `ℝ³`: the point at the height `t` over
the point `(x, y)` of the half-plane is sent to `(x, y, t)`. -/
def thickenedInclusion (p : EuclideanHalfSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  joinEuclidean (p.1.val, p.2)

/-- The inclusion of the thickened closed half-plane into `ℝ³` is smooth. -/
theorem contMDiff_thickenedInclusion :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ thickenedInclusion :=
  contMDiff_joinEuclidean.comp ((Surface.HalfPlanes.contMDiff_incl 2).prodMap contMDiff_id)

/-- The inclusion of the thickened closed half-plane into `ℝ³` is injective. -/
theorem injective_thickenedInclusion : Function.Injective thickenedInclusion :=
  injective_joinEuclidean.comp
    (Function.Injective.prodMap Subtype.val_injective Function.injective_id)

/-- The inclusion of the thickened closed half-plane into `ℝ³` preserves orientation. -/
theorem preserves_thickenedInclusion :
    (thickenedOrientation halfPlaneOrientation).Preserves (Manifold.Orientation.euclidean 3)
      thickenedInclusion := fun x =>
  Manifold.Orientation.PreservesAt.comp (g := joinEuclidean)
    (f := Prod.map (Surface.HalfPlanes.incl 2) (id : ℝ → ℝ))
    (preserves_joinEuclidean _)
    (preserves_prodMap_realLine (Surface.HalfPlanes.preserves_incl 2 _)
      ((Surface.HalfPlanes.contMDiff_incl 2).mdifferentiable (by simp)) x)
    (contMDiff_joinEuclidean.mdifferentiableAt (by simp))
    (((Surface.HalfPlanes.contMDiff_incl 2).prodMap contMDiff_id).mdifferentiableAt (by simp))

/-- **The skein relations of the half-plane tell `A` from `A⁻¹`.**  Let `A` be a primitive
twelfth root of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  For every skein triple
`(L₊, L₀, L∞)` of links of the closed half-plane without marked points, the skein expression
with `A` and `A⁻¹` exchanged, `L₊ - A⁻¹ L₀ - A L∞`, is not a combination of skein relations. -/
theorem swapped_skeinExpression_notMem_span (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    Finsupp.single (MarkedLinkClass.mk Lp) (1 : R) -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
        (A : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∉
      Submodule.span R
        (markedSkeinRelators halfPlaneOrientation (∅ : Set (EuclideanHalfSpace 2)) R A) := by
  intro hx
  have hj := contMDiff_thickenedInclusion
  have hinj := injective_thickenedInclusion
  have ho := preserves_thickenedInclusion
  -- the three links as framed links of the thickened half-plane, and their images in `ℝ³`
  have h' := MarkedLink.isSkeinTriple_iff_framedLink.1 h
  have hc : IsBandFamily (𝓡 3)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) := isBandFamily_elim0
  have hK := fun K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) =>
    FramedLink.coe_map (I' := 𝓡 3) hj hinj ho K
  have h3 : IsSkeinTriple (Manifold.Orientation.euclidean 3)
      (Lp.toFramedLink.map thickenedInclusion) (L0.toFramedLink.map thickenedInclusion)
      (Li.toFramedLink.map thickenedInclusion) :=
    h'.of_image_union hj hinj ho hc (by rw [bandSet_elim0]; exact disjoint_empty _)
      (by rw [hK, bandSet_elim0, union_empty]) (by rw [hK, bandSet_elim0, union_empty])
      (by rw [hK, bandSet_elim0, union_empty])
  refine mk_ne_inv_smul_add_smul_of_isSkeinTriple R A hA h6 h3 ?_
  -- the expression vanishes in the skein module of the thickened half-plane, hence in `ℝ³`
  obtain ⟨e, he, -⟩ := exists_linearEquiv_skeinModule halfPlaneOrientation R A
  have h0 := congrArg e ((Submodule.Quotient.mk_eq_zero _).2 hx)
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, map_zero,
    he Lp Lp.toFramedLink rfl, he L0 L0.toFramedLink rfl, he Li Li.toFramedLink rfl] at h0
  have h1 := congrArg (SkeinModule.map (thickenedOrientation halfPlaneOrientation)
    (Manifold.Orientation.euclidean 3) R A thickenedInclusion) h0
  simp only [map_sub, map_smul, map_zero, SkeinModule.map_mk hj hinj ho] at h1
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

end HalfPlaneBand

end Skein
