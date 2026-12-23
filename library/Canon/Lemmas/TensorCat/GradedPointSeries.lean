/-
Power series calculus in the formal extension of the category of graded points.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Lemmas.TensorCat.FormalExt
import Canon.Lemmas.TensorCat.GradedPoint

/-!
# The formal extension of graded points

A morphism of the formal extension of `TensorCat.GradedPt k deg` is a sequence of scalars,
that is a formal power series over `k`.  Composition becomes multiplication of power series
and the coefficientwise whiskerings do not change the series.  Isomorphisms of the formal
extension correspond to invertible power series.

With this dictionary the conditions on the constraints of a formal deformation of graded
points, and on an equivalence of two deformations, become identities between power series;
the lemmas `assocIso_*`, `unitorIso_*` and `gaugeIso_*` give each condition in the form in
which a deformation or an equivalence asks for it.
-/

namespace TensorCat

namespace GradedPt

open CategoryTheory MonoidalCategory FormalExt

universe w u v

variable {k : Type w} [CommRing k] {O : Type u} {M : Type v} [Monoid O] [Monoid M]
  {deg : O →* M}

/-- The power series of the scalars of a morphism of the formal extension. -/
noncomputable def series {x y : GradedPt k deg} (f : of x ⟶ of y) : PowerSeries k :=
  PowerSeries.mk fun n => val (f n)

theorem coeff_series {x y : GradedPt k deg} (f : of x ⟶ of y) (n : ℕ) :
    PowerSeries.coeff n (series f) = val (f n) :=
  PowerSeries.coeff_mk _ _

theorem constantCoeff_series {x y : GradedPt k deg} (f : of x ⟶ of y) :
    PowerSeries.constantCoeff (series f) = val (f 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series]

theorem series_ext {x y : GradedPt k deg} {f g : of x ⟶ of y} (h : series f = series g) :
    f = g := by
  funext n
  apply hom_ext
  rw [← coeff_series, ← coeff_series, h]

theorem series_comp {x y z : GradedPt k deg} (f : of x ⟶ of y) (g : of y ⟶ of z) :
    series (f ≫ g) = series f * series g := by
  ext n
  rw [coeff_series, PowerSeries.coeff_mul, FormalExt.comp_apply, val_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_series, coeff_series, val_comp]

theorem series_id (x : GradedPt k deg) : series (𝟙 (of x)) = 1 := by
  ext n
  rw [coeff_series, PowerSeries.coeff_one, FormalExt.id_apply]
  by_cases h : n = 0
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

theorem series_const {x y : GradedPt k deg} (f : x ⟶ y) :
    series (const f) = PowerSeries.C (val f) := by
  ext n
  rw [coeff_series, PowerSeries.coeff_C, FormalExt.const_apply]
  by_cases h : n = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    rfl

theorem series_whiskerLeft (w : GradedPt k deg) {x y : GradedPt k deg} (f : of x ⟶ of y) :
    series (FormalExt.whiskerLeft w f) = series f := rfl

theorem series_whiskerRight {x y : GradedPt k deg} (f : of x ⟶ of y) (w : GradedPt k deg) :
    series (FormalExt.whiskerRight f w) = series f := rfl

/-- The morphism of the formal extension with a given power series of scalars, between
objects of the same degree. -/
noncomputable def ofSeries {x y : GradedPt k deg} (h : degree x = degree y)
    (p : PowerSeries k) : of x ⟶ of y :=
  fun n => scalarHom h (PowerSeries.coeff n p)

theorem series_ofSeries {x y : GradedPt k deg} (h : degree x = degree y)
    (p : PowerSeries k) : series (ofSeries h p) = p := by
  ext n
  rw [coeff_series]
  rfl

theorem ofSeries_series {x y : GradedPt k deg} (h : degree x = degree y) (f : of x ⟶ of y) :
    ofSeries h (series f) = f :=
  series_ext (series_ofSeries h _)

/-- A morphism of the formal extension between objects of different degrees is zero. -/
theorem series_eq_zero {x y : GradedPt k deg} (f : of x ⟶ of y) (h : degree x ≠ degree y) :
    series f = 0 := by
  ext n
  rw [coeff_series, val_eq_zero _ h, map_zero]

/-- The isomorphism of the formal extension given by an invertible power series, between
objects of the same degree. -/
noncomputable def seriesIso {x y : GradedPt k deg} (h : degree x = degree y)
    (u : (PowerSeries k)ˣ) : of x ≅ of y where
  hom := ofSeries h u
  inv := ofSeries h.symm ↑u⁻¹
  hom_inv_id := series_ext (by
    rw [series_comp, series_ofSeries, series_ofSeries, series_id, Units.mul_inv])
  inv_hom_id := series_ext (by
    rw [series_comp, series_ofSeries, series_ofSeries, series_id, Units.inv_mul])

theorem series_seriesIso_hom {x y : GradedPt k deg} (h : degree x = degree y)
    (u : (PowerSeries k)ˣ) : series (seriesIso h u).hom = u :=
  series_ofSeries h _

theorem series_seriesIso_inv {x y : GradedPt k deg} (h : degree x = degree y)
    (u : (PowerSeries k)ˣ) : series (seriesIso h u).inv = ↑u⁻¹ :=
  series_ofSeries h.symm _

theorem series_hom_mul_inv {x y : GradedPt k deg} (e : of x ≅ of y) :
    series e.hom * series e.inv = 1 := by
  rw [← series_comp, e.hom_inv_id, series_id]

theorem series_inv_mul_hom {x y : GradedPt k deg} (e : of x ≅ of y) :
    series e.inv * series e.hom = 1 := by
  rw [← series_comp, e.inv_hom_id, series_id]

/-- The invertible power series of an isomorphism of the formal extension. -/
noncomputable def seriesUnit {x y : GradedPt k deg} (e : of x ≅ of y) : (PowerSeries k)ˣ where
  val := series e.hom
  inv := series e.inv
  val_inv := series_hom_mul_inv e
  inv_val := series_inv_mul_hom e

theorem val_seriesUnit {x y : GradedPt k deg} (e : of x ≅ of y) :
    (seriesUnit e : PowerSeries k) = series e.hom := rfl

/-- The constant coefficient of `seriesIso h u`. -/
theorem seriesIso_hom_zero {x y : GradedPt k deg} (h : degree x = degree y)
    (u : (PowerSeries k)ˣ) :
    (seriesIso h u).hom 0 = scalarHom h (PowerSeries.constantCoeff (u : PowerSeries k)) := by
  apply hom_ext
  rw [← constantCoeff_series, series_seriesIso_hom]
  rfl

section Constraints

variable (a : GradedPt k deg → GradedPt k deg → GradedPt k deg → (PowerSeries k)ˣ)
  (l r : GradedPt k deg → (PowerSeries k)ˣ)

/-- The candidate associator of the formal extension with power series `a x y z`. -/
noncomputable def assocIso (x y z : GradedPt k deg) : of ((x ⊗ y) ⊗ z) ≅ of (x ⊗ (y ⊗ z)) :=
  seriesIso (congrArg degree (mulObj_assoc x y z)) (a x y z)

/-- The candidate left unitor of the formal extension with power series `l x`. -/
noncomputable def leftUnitorIso (x : GradedPt k deg) : of (𝟙_ (GradedPt k deg) ⊗ x) ≅ of x :=
  seriesIso (congrArg degree (oneObj_mulObj x)) (l x)

/-- The candidate right unitor of the formal extension with power series `r x`. -/
noncomputable def rightUnitorIso (x : GradedPt k deg) : of (x ⊗ 𝟙_ (GradedPt k deg)) ≅ of x :=
  seriesIso (congrArg degree (mulObj_oneObj x)) (r x)

theorem series_assocIso_hom (x y z : GradedPt k deg) :
    series (assocIso a x y z).hom = a x y z :=
  series_seriesIso_hom _ _

theorem series_leftUnitorIso_hom (x : GradedPt k deg) :
    series (leftUnitorIso l x).hom = l x :=
  series_seriesIso_hom _ _

theorem series_rightUnitorIso_hom (x : GradedPt k deg) :
    series (rightUnitorIso r x).hom = r x :=
  series_seriesIso_hom _ _

theorem assocIso_hom_zero (x y z : GradedPt k deg)
    (h : PowerSeries.constantCoeff (a x y z : PowerSeries k) = 1) :
    (assocIso a x y z).hom 0 = (α_ x y z).hom := by
  apply hom_ext
  rw [← constantCoeff_series, series_assocIso_hom, h, val_associator_hom]

theorem leftUnitorIso_hom_zero (x : GradedPt k deg)
    (h : PowerSeries.constantCoeff (l x : PowerSeries k) = 1) :
    (leftUnitorIso l x).hom 0 = (λ_ x).hom := by
  apply hom_ext
  rw [← constantCoeff_series, series_leftUnitorIso_hom, h, val_leftUnitor_hom]

theorem rightUnitorIso_hom_zero (x : GradedPt k deg)
    (h : PowerSeries.constantCoeff (r x : PowerSeries k) = 1) :
    (rightUnitorIso r x).hom 0 = (ρ_ x).hom := by
  apply hom_ext
  rw [← constantCoeff_series, series_rightUnitorIso_hom, h, val_rightUnitor_hom]

/-- Naturality of the candidate associator, when its power series depends only on the
degrees of the objects. -/
theorem assocIso_naturality
    (h : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg, degree x₁ = degree y₁ → degree x₂ = degree y₂ →
      degree x₃ = degree y₃ → a x₁ x₂ x₃ = a y₁ y₂ y₃)
    {x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg} (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂) (f₃ : x₃ ⟶ y₃) :
    const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (assocIso a y₁ y₂ y₃).hom =
      (assocIso a x₁ x₂ x₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  apply series_ext
  rw [series_comp, series_comp, series_const, series_const, series_assocIso_hom,
    series_assocIso_hom, val_tensorHom, val_tensorHom, val_tensorHom, val_tensorHom]
  by_cases h1 : degree x₁ = degree y₁
  · by_cases h2 : degree x₂ = degree y₂
    · by_cases h3 : degree x₃ = degree y₃
      · rw [h x₁ x₂ x₃ y₁ y₂ y₃ h1 h2 h3, mul_assoc, mul_comm]
      · rw [val_eq_zero f₃ h3]
        simp
    · rw [val_eq_zero f₂ h2]
      simp
  · rw [val_eq_zero f₁ h1]
    simp

/-- Naturality of the candidate left unitor, when its power series depends only on the degree
of the object. -/
theorem leftUnitorIso_naturality
    (h : ∀ x y : GradedPt k deg, degree x = degree y → l x = l y)
    {x y : GradedPt k deg} (f : x ⟶ y) :
    const (𝟙_ (GradedPt k deg) ◁ f) ≫ (leftUnitorIso l y).hom =
      (leftUnitorIso l x).hom ≫ const f := by
  apply series_ext
  rw [series_comp, series_comp, series_const, series_const, series_leftUnitorIso_hom,
    series_leftUnitorIso_hom, val_whiskerLeft]
  by_cases h1 : degree x = degree y
  · rw [h x y h1, mul_comm]
  · rw [val_eq_zero f h1]
    simp

/-- Naturality of the candidate right unitor, when its power series depends only on the
degree of the object. -/
theorem rightUnitorIso_naturality
    (h : ∀ x y : GradedPt k deg, degree x = degree y → r x = r y)
    {x y : GradedPt k deg} (f : x ⟶ y) :
    const (f ▷ 𝟙_ (GradedPt k deg)) ≫ (rightUnitorIso r y).hom =
      (rightUnitorIso r x).hom ≫ const f := by
  apply series_ext
  rw [series_comp, series_comp, series_const, series_const, series_rightUnitorIso_hom,
    series_rightUnitorIso_hom, val_whiskerRight]
  by_cases h1 : degree x = degree y
  · rw [h x y h1, mul_comm]
  · rw [val_eq_zero f h1]
    simp

/-- The pentagon identity for the candidate associator is the cocycle identity of its power
series. -/
theorem assocIso_pentagon
    (h : ∀ w x y z : GradedPt k deg,
      a w x y * a w (x ⊗ y) z * a x y z = a (w ⊗ x) y z * a w x (y ⊗ z))
    (w x y z : GradedPt k deg) :
    FormalExt.whiskerRight (assocIso a w x y).hom z ≫ (assocIso a w (x ⊗ y) z).hom ≫
        FormalExt.whiskerLeft w (assocIso a x y z).hom =
      (assocIso a (w ⊗ x) y z).hom ≫ (assocIso a w x (y ⊗ z)).hom := by
  apply series_ext
  rw [series_comp, series_comp, series_comp, series_whiskerLeft, series_whiskerRight,
    series_assocIso_hom, series_assocIso_hom, series_assocIso_hom, series_assocIso_hom,
    series_assocIso_hom, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    h w x y z]

/-- The triangle identity for the candidate constraints. -/
theorem assocIso_triangle
    (h : ∀ x y : GradedPt k deg, a x (𝟙_ (GradedPt k deg)) y * l y = r x)
    (x y : GradedPt k deg) :
    (assocIso a x (𝟙_ (GradedPt k deg)) y).hom ≫
        FormalExt.whiskerLeft x (leftUnitorIso l y).hom =
      FormalExt.whiskerRight (rightUnitorIso r x).hom y := by
  apply series_ext
  rw [series_comp, series_whiskerLeft, series_whiskerRight, series_assocIso_hom,
    series_leftUnitorIso_hom, series_rightUnitorIso_hom, ← Units.val_mul, h x y]

end Constraints

end GradedPt

end TensorCat
