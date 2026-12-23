import Canon.Lemmas.SeibergWitten.TorsionSide.BraidSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Expanded

/-!
# The trefoil fixes the sign of a smoothing

A value at the trefoil whose product with `(t² - 1) (t³ - 1)` is a unit times `t⁶ - 1` is not
`1 - z²` times that at the unknot, as the correction of the signs of smoothings asks.

* `SeibergWitten.TorsionSide.BraidCrossings.normalized_unknot_ne_zero`: the unknot.
* `SeibergWitten.TorsionSide.BraidCrossings.normalized_trefoil_ne`: the trefoil.
-/

open GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide.BraidCrossings

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯} (B : BraidCrossings J) {b : ℤ} {ε : ℤˣ}

/-- The unknot, a solid torus, has a value read in `T`. -/
private theorem exists_unknot_eq (hsolid : seriesAction (single 1 1 - 1)
    (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (m : ℤ) (σ : ℤˣ), doubleHom (single 1 1 - 1) * B.normalized ⟨1, 1⟩ =
      HahnSeries.single m (σ : ℤ) := by
  refine ⟨B.centre ⟨1, 1⟩ + 2 * b, B.sign ⟨1, 1⟩ * ε, ?_⟩
  have h := congrArg doubledSeries hsolid
  rw [doubledSeries_seriesAction (J.isFiniteBelow_valueAlong (B.isAdmissible _))] at h
  rw [normalized, mul_left_comm, h, Units.val_mul, ← HahnSeries.single_mul_single]
  congr 1
  rw [← doubleHom_single, ← mul_one (single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ),
    ← seriesAction_coeff]
  ext n
  rw [coeff_doubledSeries ((isFiniteBelow_of_finite
    (1 : AddMonoidAlgebra ℤ ℤ).coeff.hasFiniteSupport).seriesAction _), seriesAction_coeff,
    mul_one, doubleHom_single, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> grind

/-- **The value at the unknot is not zero.** -/
theorem normalized_unknot_ne_zero (hsolid : seriesAction (single 1 1 - 1)
    (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    B.normalized ⟨1, 1⟩ ≠ 0 := fun h => by
  obtain ⟨m, σ, hm⟩ := B.exists_unknot_eq hsolid
  rw [h, mul_zero] at hm
  exact HahnSeries.single_ne_zero σ.ne_zero hm.symm

private theorem trefoil_poly_ne (m m' : ℤ) (u u' : ℤˣ) :
    HahnSeries.single m (u : ℤ) *
        ((HahnSeries.single 12 1 - 1) * (HahnSeries.single 2 1 - 1)) ≠
      HahnSeries.single m' (u' : ℤ) * ((-HahnSeries.single 4 1 + HahnSeries.single 2 3 - 1) *
        ((HahnSeries.single 4 1 - 1) * (HahnSeries.single 6 (1 : ℤ) - 1))) := by
  intro h
  rw [show (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 from rfl] at h
  simp only [mul_sub, sub_mul, mul_add, add_mul, neg_mul, mul_neg, HahnSeries.single_mul_single,
    mul_one, add_zero, zero_add] at h
  have c : ∀ n, _ := fun n => congrArg (fun s : LaurentSeries ℤ => s.coeff n) h
  have c1 := c m
  have c2 := c m'
  have c3 := c (m + 2)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_neg,
    HahnSeries.coeff_single] at c1 c2 c3
  have hu := u.ne_zero
  have hu' := u'.ne_zero
  rcases lt_trichotomy m m' with hlt | rfl | hlt
  · simp (disch := omega) only [if_neg, ↓reduceIte] at c1
    omega
  · simp (disch := omega) only [if_neg, ↓reduceIte] at c1 c3
    omega
  · simp (disch := omega) only [if_neg, ↓reduceIte] at c2
    omega

/-- **The value at the trefoil is not `1 - z²` times that at the unknot**: times `(t² - 1) (t³ - 1)`
it is a unit times `t⁶ - 1`. -/
theorem normalized_trefoil_ne (hsolid : seriesAction (single 1 1 - 1)
    (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    {b' : ℤ} {ε' : ℤˣ} (hvalue : seriesAction (listDenominator [2, 3])
        (J.valueAlong (B.piece ⟨2, σ (0 : Fin 1) ^ 3⟩) (B.cls ⟨2, σ (0 : Fin 1) ^ 3⟩)) =
      ⇑(single b' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    B.normalized ⟨2, σ (0 : Fin 1) ^ 3⟩ ≠
      (1 - (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) ^ 2) * B.normalized ⟨1, 1⟩ := by
  obtain ⟨m, u, hm⟩ := B.exists_unknot_eq hsolid
  have h6 := congrArg doubledSeries hvalue.symm
  have hfin := J.isFiniteBelow_valueAlong (B.isAdmissible ⟨2, σ (0 : Fin 1) ^ 3⟩)
  rw [← mul_one (single b' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ),
    ← seriesAction_coeff, doubledSeries_seriesAction
      (isFiniteBelow_of_finite (1 : AddMonoidAlgebra ℤ ℤ).coeff.hasFiniteSupport),
    doubledSeries_seriesAction hfin] at h6
  have h1 : doubledSeries ⇑(1 : AddMonoidAlgebra ℤ ℤ).coeff = 1 := by
    ext n
    rw [coeff_doubledSeries
      (isFiniteBelow_of_finite (1 : AddMonoidAlgebra ℤ ℤ).coeff.hasFiniteSupport),
      show (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 from rfl, HahnSeries.coeff_single,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> grind
  intro h
  rw [normalized] at h
  simp only [listDenominator, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    h1, map_mul, map_sub, map_one, doubleHom_single] at h6 hm
  set F := doubledSeries (J.valueAlong (B.piece ⟨2, σ (0 : Fin 1) ^ 3⟩)
    (B.cls ⟨2, σ (0 : Fin 1) ^ 3⟩))
  set G := B.normalized ⟨1, 1⟩
  set c := B.centre ⟨2, σ (0 : Fin 1) ^ 3⟩
  set sg := B.sign ⟨2, σ (0 : Fin 1) ^ 3⟩
  have hz : (1 - (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) ^ 2 : LaurentSeries ℤ) *
      HahnSeries.single 2 1 = -HahnSeries.single 4 1 + HahnSeries.single 2 3 - 1 := by
    rw [show (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 from rfl, pow_two]
    simp only [mul_sub, sub_mul, HahnSeries.single_mul_single, mul_one]
    norm_num
    rw [show (HahnSeries.single (2 : ℤ) (3 : ℤ)) =
      HahnSeries.single 2 1 + HahnSeries.single 2 1 + HahnSeries.single 2 1 by
      rw [← HahnSeries.single_add, ← HahnSeries.single_add]; norm_num]
    abel
  refine trefoil_poly_ne (c + 2 * b' + 2) m (sg * ε') u ?_
  calc HahnSeries.single (c + 2 * b' + 2) ((sg * ε' : ℤˣ) : ℤ) *
        ((HahnSeries.single 12 1 - 1) * (HahnSeries.single 2 1 - 1))
      = HahnSeries.single 2 1 * (HahnSeries.single 2 1 - 1) * (HahnSeries.single c (sg : ℤ) *
          (HahnSeries.single (2 * b') (ε' : ℤ) * (HahnSeries.single 12 1 - 1))) := by
        rw [show HahnSeries.single (c + 2 * b' + 2) ((sg * ε' : ℤˣ) : ℤ) =
          HahnSeries.single 2 1 * (HahnSeries.single c (sg : ℤ) *
            HahnSeries.single (2 * b') (ε' : ℤ)) by
          simp only [HahnSeries.single_mul_single, one_mul, Units.val_mul]
          rw [show (2 : ℤ) + (c + 2 * b') = c + 2 * b' + 2 by ring]]
        ring
    _ = (HahnSeries.single 4 1 - 1) * (HahnSeries.single 6 1 - 1) * (HahnSeries.single 2 1 - 1) *
          (HahnSeries.single 2 1 * (HahnSeries.single c (sg : ℤ) * F)) := by
        rw [show (12 : ℤ) = 2 * 6 from rfl, h6,
          show (2 : ℤ) * 2 = 4 from rfl, show (2 : ℤ) * 3 = 6 from rfl]
        ring
    _ = (1 - (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) ^ 2 : LaurentSeries ℤ) *
          HahnSeries.single 2 1 * ((HahnSeries.single 4 1 - 1) * (HahnSeries.single 6 1 - 1)) *
          ((HahnSeries.single 2 1 - 1) * G) := by
        rw [h]
        ring
    _ = _ := by
        rw [hz, show (HahnSeries.single 2 1 - 1) * G = HahnSeries.single m (u : ℤ) by
          simpa using hm]
        ring

end SeibergWitten.TorsionSide.BraidCrossings
