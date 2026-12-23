import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FillingHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.RileyArc
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.ExceptionalSlopes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology

/-!
# The exceptional fillings of the figure-eight complement

A filling of a truncation of the figure-eight group along one of the slopes with `|p| ≤ 4` and
`|q| ≤ 1` is not hyperbolic: the images of the two meridians would be matrices that satisfy the
relation of the knot group and kill the slope.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.not_isHyperbolicThreeManifold_of_exceptional`
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open CharacterVariety.FigureEightGroup (map_longitude)

/-- The meridians of Riley's group satisfy the relation of the knot group exactly. -/
theorem meridian_relation :
    meridian⁻¹ * secondMeridian * meridian * secondMeridian⁻¹ * meridian =
      secondMeridian * (meridian⁻¹ * secondMeridian * meridian * secondMeridian⁻¹) := by
  decide +kernel

/-- The word of the longitude is, up to sign, the translation by the longitude. -/
theorem longitude_word :
    CharacterVariety.FigureEightGroup.longitude meridian secondMeridian =
      -translation longitude := by
  decide +kernel

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N] {h : Unit → ℝ}
  {j : M → MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3}
  {e : Unit → Torus → M}

/-- A filling of a truncation of the figure-eight group, with longitude first, along an exceptional
slope is not hyperbolic. -/
theorem not_isHyperbolicThreeManifold_of_exceptional
    (H : IsHoroballTruncationBy figureEightGroup (fun _ => 1) h (fun _ => toComplex longitude)
      (fun _ => 1) j e)
    {p q : ℤ} (hpq : IsCoprime p q) (hp : p.natAbs ≤ 4) (hq : q.natAbs ≤ 1)
    (hN : IsDehnFilling e (fun _ => Slope.ofCoprime p q hpq) N) :
    ¬ IsHyperbolicThreeManifold N := by
  rintro ⟨Δ, hΔ⟩
  have := H.compactSpace
  have : CompactSpace N := by
    obtain ⟨jN, tori, hf⟩ := hN
    exact hf.compactSpace_of_compactSpace
  obtain ⟨ρ, hρ, horient, hkill⟩ := H.exists_fillingHom hN hΔ
  let x : riley := ⟨meridian, meridian_mem⟩
  let y : riley := ⟨secondMeridian, secondMeridian_mem⟩
  set f : riley →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := Δ.subtype.comp (ρ.comp toGroup)
  have hSL : ∀ z : riley, ∃ B, f z = toIsometryEquiv B := fun z =>
    horient (toGroup z) (toSL z.1) rfl
  obtain ⟨X, hX⟩ := hSL x
  obtain ⟨Y, hY⟩ := hSL y
  have hgen : Δ = Subgroup.closure {toIsometryEquiv X, toIsometryEquiv Y} := by
    have h1 : Subgroup.closure {toGroup x, toGroup y} = ⊤ := by
      refine Subgroup.map_injective figureEightGroup.subtype_injective ?_
      rw [MonoidHom.map_closure, image_pair, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rfl
    have h2 := congrArg (Subgroup.map (Δ.subtype.comp ρ)) h1
    rw [MonoidHom.map_closure, image_pair, ← MonoidHom.range_eq_map, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 hρ, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
    rw [← hX, ← hY]
    exact h2.symm
  refine hΔ.false_of_exceptional hgen ?_ hpq hp hq ?_
  · simp only [map_mul, map_inv, ← hX, ← hY]
    have := congrArg f (show x⁻¹ * y * x * y⁻¹ * x = y * (x⁻¹ * y * x * y⁻¹) from
      Subtype.ext meridian_relation)
    simpa only [map_mul, map_inv] using this
  · set L := CharacterVariety.FigureEightGroup.longitude x y
    rw [map_mul, map_zpow, map_zpow, map_longitude, ← hX, ← hY, ← map_longitude, ← map_zpow,
      ← map_zpow, ← map_mul]
    refine congrArg Subtype.val (hkill (toGroup (x ^ p * L ^ q)) fun v => ?_)
    have hx : toGroup x = toGroup (cuspShift 1 0) :=
      congrArg toGroup (Subtype.ext (by decide +kernel))
    have hL : toGroup L = toGroup (cuspShift 0 1) := by
      refine Subtype.ext (show toIsometry L.1 = toIsometry (cuspShift 0 1).1 from ?_)
      rw [show L.1 = -translation longitude from
        (map_longitude riley.subtype x y).trans longitude_word,
        show (cuspShift 0 1).1 = translation longitude by decide +kernel]
      calc toIsometry (-translation longitude) = toIsometry ((-1) * translation longitude) :=
            congrArg toIsometry (neg_one_mul (translation longitude)).symm
        _ = toIsometry (translation longitude) := by rw [map_mul, toIsometry_neg_one, one_mul]
    simp only [map_mul, map_zpow, hx, hL, ← toGroup_cuspShift_eq, one_smul,
      toGroup_cuspShift_smul]
    congr 2
    ring

end Canon.UpperHalfSpace3.FigureEight

end
