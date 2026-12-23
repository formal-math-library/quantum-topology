import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryValue

/-!
# Centred values

A centring gives to each piece and class twice the degree of the base Euler structure, measured
by half its Chern class: a filling adds the class of the core and a gluing adds the centres.
Read from their centres in `T = t^{1/2}` the values obey rules without translations: a filling
multiplies by `± (T ^ a - T ^ (-a))` and a gluing multiplies the values.  In particular the
exponents of the three fillings at a crossing are coherent, and the value of a surgery is
determined with its degree.

* `SeibergWitten.TorsionSide.Centring`: the rule for the centres.
* `SeibergWitten.TorsionSide.Centring.value`: the centred value.
* `SeibergWitten.TorsionSide.Centring.exists_value_mul_eq`: chains of fillings.
-/

open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- Centres of the pieces along their classes, additive under filling and gluing. -/
structure Centring (𝒯 : TorusSystem.{u, v, w}) where
  /-- Twice the degree of the base structure along a class. -/
  centre : ∀ E, (𝒯.H E →+ ℤ) → ℤ
  centre_fill : ∀ {E M} (f : 𝒯.Filling E M) (c : 𝒯.H M →+ ℤ),
    centre E (c.comp (𝒯.fillIncl f)) + 2 * c (𝒯.fillShift f) + c (𝒯.core f) = centre M c
  centre_glue : ∀ {E₁ E₂ M} (f : 𝒯.Gluing E₁ E₂ M) (c : 𝒯.H M →+ ℤ),
    centre M c + 2 * c (𝒯.glueShift f) =
      centre E₁ (c.comp (𝒯.incl₁ f)) + centre E₂ (c.comp (𝒯.incl₂ f))

namespace Centring

open SeibergWitten.TorsionSide.Valuation

variable (Z : Centring 𝒯) (J : Valuation 𝒯)

/-- The value read from its centre, in `T = t^{1/2}`. -/
def value (E : 𝒯.Piece) (φ : 𝒯.H E →+ ℤ) : LaurentSeries ℤ :=
  HahnSeries.single (Z.centre E φ) 1 * doubledSeries (J.valueAlong E φ)

/-- The factor `T ^ a - T ^ (-a)`. -/
def factor (a : ℤ) : LaurentSeries ℤ :=
  HahnSeries.single a 1 - HahnSeries.single (-a) 1

variable {Z J}

/-- **Filling**: the centred value is multiplied by `± (T ^ a - T ^ (-a))`. -/
theorem value_of_fill {E M : 𝒯.Piece} (f : 𝒯.Filling E M) (c : 𝒯.H M →+ ℤ)
    (h : 𝒯.IsAdmissible E (c.comp (𝒯.fillIncl f))) :
    Z.value J E (c.comp (𝒯.fillIncl f)) =
      HahnSeries.single 0 (𝒯.fillSign f : ℤ) * factor (c (𝒯.core f)) * Z.value J M c := by
  have hM := ((𝒯.isAdmissible_fill f c).1 h).1
  have hc := Z.centre_fill f c
  have e : (1 : LaurentSeries ℤ) = HahnSeries.single 0 1 := rfl
  have key : HahnSeries.single (Z.centre E (c.comp (𝒯.fillIncl f))) (1 : ℤ) *
      (HahnSeries.single (2 * c (𝒯.fillShift f)) (𝒯.fillSign f : ℤ) *
        (HahnSeries.single (2 * c (𝒯.core f)) (1 : ℤ) - 1)) =
      HahnSeries.single 0 (𝒯.fillSign f : ℤ) * factor (c (𝒯.core f)) *
        HahnSeries.single (Z.centre M c) (1 : ℤ) := by
    rw [e, factor]
    simp only [mul_sub, sub_mul, HahnSeries.single_mul_single, one_mul, mul_one]
    congr 3 <;> omega
  rw [value, value, valueAlong_of_fill f rfl h,
    doubledSeries_seriesAction (J.isFiniteBelow_valueAlong hM), map_mul doubleHom,
    map_sub doubleHom, map_one doubleHom, doubleHom_single, doubleHom_single]
  linear_combination (doubledSeries (J.valueAlong M c)) * key

/-- **Gluing**: the centred values multiply, for a factor whose value is a polynomial. -/
theorem value_of_glue {E₁ E₂ M : 𝒯.Piece} (f : 𝒯.Gluing E₁ E₂ M) (c : 𝒯.H M →+ ℤ)
    (h₁ : 𝒯.IsAdmissible E₁ (c.comp (𝒯.incl₁ f))) (h₂ : 𝒯.IsAdmissible E₂ (c.comp (𝒯.incl₂ f)))
    {b : AddMonoidAlgebra ℤ ℤ} (hb : J.valueAlong E₂ (c.comp (𝒯.incl₂ f)) = ⇑b.coeff) :
    Z.value J M c = HahnSeries.single 0 (𝒯.glueSign f : ℤ) *
      (HahnSeries.single (Z.centre E₂ (c.comp (𝒯.incl₂ f))) 1 * doubleHom b) *
        Z.value J E₁ (c.comp (𝒯.incl₁ f)) := by
  have hc := Z.centre_glue f c
  rw [value, value, valueAlong_of_glue f c h₁ h₂ hb,
    doubledSeries_seriesAction (J.isFiniteBelow_valueAlong h₁), map_mul, doubleHom_single]
  have key : HahnSeries.single (Z.centre M c) (1 : ℤ) *
      HahnSeries.single (2 * c (𝒯.glueShift f)) (𝒯.glueSign f : ℤ) =
      HahnSeries.single 0 (𝒯.glueSign f : ℤ) *
        (HahnSeries.single (Z.centre E₂ (c.comp (𝒯.incl₂ f))) 1 *
          HahnSeries.single (Z.centre E₁ (c.comp (𝒯.incl₁ f))) 1) := by
    simp only [HahnSeries.single_mul_single, one_mul, mul_one]
    congr 2
    omega
  linear_combination (doubleHom b * doubledSeries (J.valueAlong E₁ (c.comp (𝒯.incl₁ f)))) * key

variable {D : Type*} {piece : D → 𝒯.Piece} {cls : ∀ d, 𝒯.H (piece d) →+ ℤ} {d d' d₀ : D}
  (C : Crossing piece cls d d' d₀)

/-- The centre of the filling of a crossing along a slope. -/
private theorem centre_slope {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling C.Z C.proj slope) :
    Z.centre S.piece S.meridianHom =
      Z.centre C.Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp C.proj) + 2 * S.fillingShift := by
  have h := Z.centre_fill S.filling S.meridianHom
  rw [SlopeFilling.meridianHom, AddMonoidHom.comp_assoc, S.proj_comp,
    ← AddMonoidHom.comp_assoc] at h
  have hcore : S.meridianHom (𝒯.core S.filling) = 0 := by
    simp [SlopeFilling.meridianHom, S.proj_core]
  rw [show (AddMonoidHom.fst ℤ ℤ).comp ((AddMonoidHom.id ℤ).prodMap slope) =
    AddMonoidHom.fst ℤ (ℤ × ℤ) from rfl] at h
  rw [show ((AddMonoidHom.fst ℤ ℤ).comp S.proj) = S.meridianHom from rfl, hcore,
    add_zero] at h
  rw [← h]
  rfl

variable {k : ℤ}

/-- The exponent of the old side of a crossing. -/
theorem centre_old (hold : cls d (𝒯.core C.fillOld) = k) :
    2 * C.oldShift - Z.centre (piece d) (cls d) =
      -Z.centre C.Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp C.proj) - k := by
  have h := Z.centre_fill C.fillOld (cls d)
  rw [C.cls_fillOld, centre_slope, hold] at h
  rw [Crossing.oldShift]
  linarith

/-- The exponent of the new side of a crossing. -/
theorem centre_new (hnew : cls d' (𝒯.core C.fillNew) = k) :
    2 * C.newShift - Z.centre (piece d') (cls d') =
      -Z.centre C.Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp C.proj) - k := by
  have h := Z.centre_fill C.fillNew (cls d')
  rw [C.cls_fillNew, centre_slope, hnew] at h
  rw [Crossing.newShift]
  linarith

/-- The exponent of the smoothing, with a band of value `± t ^ b (t - 1)` centred as
`± (T - T⁻¹)`. -/
theorem centre_smooth (hsmooth : C.summedCls (𝒯.core C.fillSmooth) = k) {b : ℤ}
    (hband : Z.centre C.band (C.summedCls.comp (𝒯.incl₂ C.gluing)) + 2 * b = -1) :
    2 * (C.smoothShift + b) - Z.centre (piece d₀) (cls d₀) + 1 =
      -Z.centre C.Z ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp C.proj) - k := by
  have h := Z.centre_fill C.fillSmooth C.summedCls
  have hg := Z.centre_glue C.gluing C.summedCls
  rw [C.cls_fillSmooth, centre_slope, hsmooth] at h
  rw [C.cls_gluing] at hg
  rw [Crossing.smoothShift]
  linarith

/-- **Chains of fillings**: the centred value before filling is `±` the product of the
`T ^ a - T ^ (-a)` times that afterwards. -/
theorem exists_value_mul_eq {E M : 𝒯.Piece} (p : FillPath 𝒯 E M) (c : 𝒯.H M →+ ℤ)
    (h : 𝒯.IsAdmissible E (c.comp p.incl)) :
    ∃ σ : ℤˣ, Z.value J E (c.comp p.incl) = HahnSeries.single 0 (σ : ℤ) *
      ((p.cores.map fun g => factor (c g)).prod * Z.value J M c) := by
  induction p with
  | refl M => exact ⟨1, by simp [FillPath.incl, FillPath.cores]⟩
  | cons f p ih =>
    have h' : 𝒯.IsAdmissible _ ((c.comp p.incl).comp (𝒯.fillIncl f)) := h
    obtain ⟨σ, hσ⟩ := ih c ((𝒯.isAdmissible_fill f _).1 h').1
    refine ⟨𝒯.fillSign f * σ, ?_⟩
    rw [show (FillPath.cons f p).cores = p.incl (𝒯.core f) :: p.cores from rfl, List.map_cons,
      List.prod_cons, Units.val_mul,
      show c.comp (FillPath.cons f p).incl = (c.comp p.incl).comp (𝒯.fillIncl f) from rfl,
      value_of_fill f _ h', hσ,
      show HahnSeries.single (0 : ℤ) ((𝒯.fillSign f : ℤ) * (σ : ℤ)) =
        HahnSeries.single 0 (𝒯.fillSign f : ℤ) * HahnSeries.single 0 (σ : ℤ) by
          rw [HahnSeries.single_mul_single, add_zero],
      AddMonoidHom.comp_apply]
    ring

end Centring

end SeibergWitten.TorsionSide
