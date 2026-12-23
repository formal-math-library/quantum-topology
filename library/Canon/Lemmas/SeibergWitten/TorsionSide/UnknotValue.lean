import Canon.Lemmas.SeibergWitten.TorsionSide.BandValue
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosedValue
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosingSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatchClosed
import Canon.Lemmas.SeibergWitten.TorsionSide.TrefoilAnchor

/-!
# The value at the unknot, with its centre

A product of a torus and an interval glued to itself is the same product.  So a unit as its
centred value is its own square up to a sign and has no power of `T`: the centre is fixed without
computing the degree of any monopole.  Hence the solid torus, to which it fills, is centred as
`± 1 / (T ^ a - T ^ (-a))` and a pair of pants times a circle as `± (T - T⁻¹)`.  For closed
braids with meridional closings these are the hypotheses on the unknot and on the trefoil.

* `SeibergWitten.TorsionSide.Centring.centre_add_eq_zero_of_self_gluing`: torus times interval.
* `SeibergWitten.TorsionSide.Centring.centre_add_eq_of_solidTorus`: the solid torus.
* `SeibergWitten.TorsionSide.Centring.centre_add_eq_neg_one_of_fill`: pair of pants times circle.
* `SeibergWitten.TorsionSide.BraidClosings.exists_toBraidExteriors_unknot`: the closed braids.
-/

open GroupRing AddMonoidAlgebra Braid Braid.BraidGroup

namespace SeibergWitten.TorsionSide

universe u v w t

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

namespace Centring

variable {Z : Centring 𝒯}

/-- A signed power of `T` determines its exponent. -/
theorem exponent_eq {m n : ℤ} {σ τ : ℤˣ}
    (h : HahnSeries.single m (σ : ℤ) = HahnSeries.single n (τ : ℤ)) : m = n := by
  have := congrArg (fun s : LaurentSeries ℤ => s.coeff m) h
  simp only [HahnSeries.coeff_single, if_pos] at this
  by_contra hne
  rw [if_neg hne] at this
  exact σ.ne_zero this

/-- `T ^ (-a) - T ^ a` is the opposite of `T ^ a - T ^ (-a)`. -/
theorem factor_neg (a : ℤ) : factor (-a) = -factor a := by
  simp [factor]

/-- A unit value read from its centre. -/
theorem value_eq_single {M : 𝒯.Piece} {c : 𝒯.H M →+ ℤ} {b : ℤ} {ε : ℤˣ}
    (hv : J.valueAlong M c = ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    Z.value J M c = HahnSeries.single (Z.centre M c + 2 * b) (ε : ℤ) := by
  rw [value, hv, doubledSeries_coeff, doubleHom_single, HahnSeries.single_mul_single, one_mul]

/-- **A product of a torus and an interval**, glued to itself with both inclusions keeping the
class: a unit value is centred without a power of `T`. -/
theorem centre_add_eq_zero_of_self_gluing {W : 𝒯.Piece} (g : 𝒯.Gluing W W W) {c : 𝒯.H W →+ ℤ}
    (h₁ : c.comp (𝒯.incl₁ g) = c) (h₂ : c.comp (𝒯.incl₂ g) = c) (hW : 𝒯.IsAdmissible W c)
    {b : ℤ} {ε : ℤˣ}
    (hv : J.valueAlong W c = ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    Z.centre W c + 2 * b = 0 := by
  have h := value_of_glue (Z := Z) g c (by rwa [h₁]) (by rwa [h₂]) (b := single b (ε : ℤ))
    (by rwa [h₂])
  rw [h₁, h₂, value_eq_single hv, doubleHom_single, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, zero_add,
    ← Units.val_mul, ← Units.val_mul] at h
  linarith [exponent_eq h]

/-- **The solid torus**: a value whose product with `t ^ a - 1` is a unit is centred so that it
becomes `± 1 / (T ^ a - T ^ (-a))`, when a product of a torus and an interval fills to it. -/
theorem centre_add_eq_of_solidTorus {W M : 𝒯.Piece} (f : 𝒯.Filling W M) {c : 𝒯.H M →+ ℤ}
    (hW : 𝒯.IsAdmissible W (c.comp (𝒯.fillIncl f))) (g : 𝒯.Gluing W W W)
    (h₁ : (c.comp (𝒯.fillIncl f)).comp (𝒯.incl₁ g) = c.comp (𝒯.fillIncl f))
    (h₂ : (c.comp (𝒯.fillIncl f)).comp (𝒯.incl₂ g) = c.comp (𝒯.fillIncl f))
    {a b : ℤ} {ε : ℤˣ} (ha : c (𝒯.core f) = a ∨ c (𝒯.core f) = -a)
    (hsolid : seriesAction (single a 1 - 1) (J.valueAlong M c) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    Z.centre M c + 2 * b = a := by
  have hM := ((𝒯.isAdmissible_fill f c).1 hW).1
  obtain ⟨b', ε', hv⟩ := Valuation.exists_valueAlong_eq_single_of_fill f rfl hW ha hsolid
  have hval : factor a * Z.value J M c =
      HahnSeries.single (Z.centre M c + 2 * b - a) (ε : ℤ) := by
    have h1 : HahnSeries.single a (1 : ℤ) * factor a = HahnSeries.single (2 * a) 1 - 1 := by
      simp only [factor, mul_sub, HahnSeries.single_mul_single, mul_one, two_mul, add_neg_cancel]
      rfl
    have h := congrArg doubledSeries hsolid
    rw [doubledSeries_seriesAction (J.isFiniteBelow_valueAlong hM), doubledSeries_coeff, map_sub,
      map_one, doubleHom_single, doubleHom_single, ← h1] at h
    refine mul_left_cancel₀ (HahnSeries.single_ne_zero (a := a) (one_ne_zero (α := ℤ))) ?_
    rw [value, mul_left_comm (factor a), mul_left_comm _ (HahnSeries.single (Z.centre M c) 1),
      ← mul_assoc (HahnSeries.single a (1 : ℤ)), h, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, one_mul]
    congr 2
    ring
  have h := value_of_fill (J := J) (Z := Z) f c hW
  rw [value_eq_single hv, centre_add_eq_zero_of_self_gluing g h₁ h₂ hW hv] at h
  rcases ha with ha | ha <;> rw [ha] at h
  · rw [mul_assoc, hval, HahnSeries.single_mul_single, zero_add, ← Units.val_mul] at h
    linarith [exponent_eq h]
  · rw [factor_neg, mul_assoc, neg_mul, hval, ← HahnSeries.single_neg, ← Units.val_neg,
      HahnSeries.single_mul_single, zero_add, ← Units.val_mul] at h
    linarith [exponent_eq h]

/-- **A pair of pants times a circle**, filled along a core of class `± 1` to a product of a torus
and an interval centred without a power of `T`: a value `± t ^ b (t - 1)` is centred as
`± (T - T⁻¹)`. -/
theorem centre_add_eq_neg_one_of_fill {P W : 𝒯.Piece} (f : 𝒯.Filling P W) {c : 𝒯.H W →+ ℤ}
    (hP : 𝒯.IsAdmissible P (c.comp (𝒯.fillIncl f))) (hcore : c (𝒯.core f) = 1 ∨ c (𝒯.core f) = -1)
    {b : ℤ} {ε : ℤˣ} (hW : J.valueAlong W c = ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre W c + 2 * b = 0) {b' : ℤ} {ε' : ℤˣ}
    (hband : J.valueAlong P (c.comp (𝒯.fillIncl f)) =
      ⇑(single b' (ε' : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    Z.centre P (c.comp (𝒯.fillIncl f)) + 2 * b' = -1 := by
  have h := value_of_fill (J := J) (Z := Z) f c hP
  have hne : factor 1 ≠ 0 := fun h0 => by
    simpa [factor] using congrArg (fun s : LaurentSeries ℤ => s.coeff 1) h0
  have h1 : (HahnSeries.single (2 : ℤ) (1 : ℤ) - 1 : LaurentSeries ℤ) =
      HahnSeries.single 1 1 * factor 1 := by
    simp only [factor, mul_sub, HahnSeries.single_mul_single, mul_one]
    rfl
  rw [value_eq_single hW, hcentre, value, hband, doubledSeries_coeff, map_mul, map_sub,
    map_one doubleHom, doubleHom_single, doubleHom_single, mul_one, h1, ← mul_assoc, ← mul_assoc,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, mul_one] at h
  rcases hcore with hc | hc <;> rw [hc] at h
  · rw [mul_right_comm (HahnSeries.single 0 _), HahnSeries.single_mul_single, ← Units.val_mul] at h
    linarith [exponent_eq (mul_right_cancel₀ hne h)]
  · rw [factor_neg, mul_neg, neg_mul, mul_right_comm (HahnSeries.single 0 _),
      HahnSeries.single_mul_single, ← neg_mul, ← HahnSeries.single_neg, ← Units.val_mul,
      ← Units.val_neg] at h
    linarith [exponent_eq (mul_right_cancel₀ hne h)]

end Centring

namespace BraidClosings

variable {Γ : ClosingSigns.{u, v, w, t} 𝒯} {Θ : Centring 𝒯} (B : BraidClosings Γ Θ J)

/-- **The unknot and the trefoil of closed braids with closings.**  The exterior `V` of the unknot
is a solid torus, to which `W`, a product of a torus and an interval, fills.  The value at the
trefoil times `(t² - 1) (t³ - 1)` is a unit times `t⁶ - 1`.  Then the normalisation has a coherent
correction by signs, for which the value at the unknot is `± 1 / (T - T⁻¹)`. -/
theorem exists_toBraidExteriors_unknot {b : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    {W : 𝒯.Piece} (f : 𝒯.Filling W (B.piece ⟨1, 1⟩))
    (hW : 𝒯.IsAdmissible W ((B.cls _).comp (𝒯.fillIncl f))) (g : 𝒯.Gluing W W W)
    (h₁ : ((B.cls _).comp (𝒯.fillIncl f)).comp (𝒯.incl₁ g) = (B.cls _).comp (𝒯.fillIncl f))
    (h₂ : ((B.cls _).comp (𝒯.fillIncl f)).comp (𝒯.incl₂ g) = (B.cls _).comp (𝒯.fillIncl f))
    (hcore : B.cls _ (𝒯.core f) = 1 ∨ B.cls _ (𝒯.core f) = -1)
    {b' : ℤ} {ε' : ℤˣ} (hvalue : seriesAction (listDenominator [2, 3])
        (J.valueAlong (B.piece ⟨2, σ (0 : Fin 1) ^ 3⟩) (B.cls ⟨2, σ (0 : Fin 1) ^ 3⟩)) =
      ⇑(single b' (ε' : ℤ) * (single 6 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (hunknot : _) (htrefoil : _) (ε₀ : ℤˣ),
      (B.toBraidCrossings.toBraidExteriors hunknot htrefoil).normalized ⟨1, 1⟩ *
        Centring.factor 1 = HahnSeries.single 0 (ε₀ : ℤ) := by
  refine ⟨B.toBraidCrossings.normalized_unknot_ne_zero hsolid,
    B.toBraidCrossings.normalized_trefoil_ne hsolid hvalue, ?_⟩
  exact BraidExteriors.exists_normalized_unknot_mul_factor_eq
    (B.toBraidCrossings.toBraidExteriors _ _) (Z := Θ) rfl hsolid
    (Centring.centre_add_eq_of_solidTorus f hW g h₁ h₂ hcore hsolid)

end BraidClosings

end SeibergWitten.TorsionSide
