/-
The product rule and the relator of the once-punctured torus, with the sign fixed by the
orientation.
-/
import Canon.Lemmas.Skein.Punctured.Relator

/-!
# The sign in the product rule of the once-punctured torus

In the skein algebra of the once-punctured torus the classes `x_u` of the curves of slopes `u`
satisfy `x_u x_v = A x_(u + ε v) + A⁻¹ x_(u - ε v)` for `det (u, v) = 1`, with a sign `ε` that
depends only on the orientation.  This file records which sign belongs to which orientation:
`ε = 1` when the inclusion of the punctured torus into the torus carries the orientation to the
standard orientation `Surface.torusOrientation` of the torus, and `ε = -1` when it carries it to
the opposite one.

## Main results

* `Skein.Punctured.exists_unit_slopeClass_relations_of_sign`: the product rule and the relator
  for the sign of the orientation.
* `Skein.Punctured.slopeClass_mul_slopeClass_of_preserves`,
  `Skein.Punctured.slopeClass_mul_slopeClass_of_preserves_neg`: the product rule for the two
  orientations.
-/

open scoped Manifold ContDiff LaurentPolynomial

open LaurentPolynomial

noncomputable section

namespace Skein.Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The sign `ε` belongs to the orientation `o'` of the punctured torus: `ε = 1` and the
inclusion into the torus carries `o'` to the standard orientation of the torus, or `ε = -1` and
the inclusion carries `o'` to the opposite of the standard orientation. -/
def IsSignOf (ε : ℤ) : Prop :=
  (ε = 1 ∧ o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle)) ∨
    (ε = -1 ∧ o'.Preserves (-Surface.torusOrientation)
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))

variable {o'}

/-- A sign that belongs to an orientation is `1` or `-1`. -/
theorem IsSignOf.eq_one_or_eq_neg_one {ε : ℤ} (h : IsSignOf o' ε) : ε = 1 ∨ ε = -1 :=
  h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1

variable (o') in
/-- Every orientation of the punctured torus has a sign. -/
theorem exists_isSignOf : ∃ ε : ℤ, IsSignOf o' ε := by
  obtain ⟨o, ho | ho, hp⟩ := exists_orientation_preserves_val o'
  · subst ho
    exact ⟨1, Or.inl ⟨rfl, hp⟩⟩
  · subst ho
    exact ⟨-1, Or.inr ⟨rfl, hp⟩⟩

/-- **Filling the puncture, with the sign of the orientation.**  For the sign `ε` of the
orientation there is a homomorphism from the skein algebra of the once-punctured torus to the
skein algebra of the torus with its standard orientation under which the unit and the powers of
the classes of the curves of the various slopes stay linearly independent, the class of the loop
round the puncture becomes the scalar `-(A² + A⁻²)`, and the images `y_u` of the classes of the
curves satisfy, for `det (u, v) = 1`, the rules `y_u y_v = A y_(u + ε v) + A⁻¹ y_(u - ε v)` and
`y_(u - ε v) y_(u + ε v) = A² y_u² + A⁻² y_v² - 2 A² - 2 A⁻²`. -/
theorem exists_algHom_torus_relations_of_sign {ε : ℤ} (hε : IsSignOf o' ε) :
    ∃ φ : SkeinAlgebra o' R A →ₐ[R] SkeinAlgebra Surface.torusOrientation R A,
      LinearIndependent R (fun i => φ (slopeBasis o' R A i)) ∧
      φ (punctureClass o' R A) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          (1 : SkeinAlgebra Surface.torusOrientation R A)) ∧
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        φ (slopeClass o' R A u) * φ (slopeClass o' R A v) =
          (A : R) • φ (slopeClass o' R A (u + ε • v)) +
            ((A⁻¹ : Rˣ) : R) • φ (slopeClass o' R A (u - ε • v))) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        φ (slopeClass o' R A (u - ε • v)) * φ (slopeClass o' R A (u + ε • v)) =
          (A : R) ^ 2 • φ (slopeClass o' R A u) ^ 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • φ (slopeClass o' R A v) ^ 2 -
            algebraMap R (SkeinAlgebra Surface.torusOrientation R A)
              (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) := by
  rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
        SkeinAlgebra.mapAlgHom (R := R) (A := A) contMDiff_subtype_val Subtype.val_injective hp
            (slopeClass o' R A u) =
          curveClass Surface.torusOrientation R A
            (torusCurve (AddEquiv.refl (ℤ × ℤ) u).1 (AddEquiv.refl (ℤ × ℤ) u).2) :=
      fun u hu => mapAlgHom_val_slopeClass o' R A hp hu
    refine ⟨SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp,
      (surjective_and_linearIndependent_of_map_slopeClass o' R A _ (AddEquiv.refl _) hφ).2, ?_,
      relations_of_map_slopeClass o' R A _ (AddEquiv.refl _) (Or.inl rfl)
        (fun u v => by rw [one_mul]; rfl) hφ⟩
    rw [mapAlgHom_val_punctureClass, pow_two, pow_two]
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_swap R A
    have hφ : ∀ u : ℤ × ℤ, IsCoprime u.1 u.2 →
        ((σ : SkeinAlgebra (-Surface.torusOrientation) R A →ₐ[R]
            SkeinAlgebra Surface.torusOrientation R A).comp
          (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp))
            (slopeClass o' R A u) =
          curveClass Surface.torusOrientation R A
            (torusCurve ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) u).1
              ((AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ) u).2) := by
      intro u hu
      show σ (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp
        (slopeClass o' R A u)) = _
      rw [mapAlgHom_val_slopeClass o' R A hp hu, hσ u hu]
      rfl
    refine ⟨_,
      (surjective_and_linearIndependent_of_map_slopeClass o' R A _ AddEquiv.prodComm hφ).2, ?_,
      relations_of_map_slopeClass o' R A _ AddEquiv.prodComm (Or.inr rfl)
        (fun u v => ?_) hφ⟩
    · show σ (SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective hp
        (punctureClass o' R A)) = _
      rw [mapAlgHom_val_punctureClass, map_neg, map_smul, map_one, pow_two, pow_two]
    · show u.2 * v.1 - u.1 * v.2 = -1 * (u.1 * v.2 - u.2 * v.1)
      ring

/-- The product rule and the relator over the ring of integral Laurent polynomials, at the
parameter `T`, for the sign of the orientation. -/
theorem exists_unit_slopeClass_relations_laurent_of_sign {ε : ℤ} (hε : IsSignOf o' ε) :
    ∃ c : ℤ[T;T⁻¹]ˣ,
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u *
            slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v =
          (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v) +
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u ^ 2 +
              ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v ^ 2 +
              (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 •
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v) ^ 2 -
            (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
              (slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit u *
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit v *
                slopeClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit (u + ε • v)) -
            algebraMap ℤ[T;T⁻¹] (SkeinAlgebra o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit)
              (2 * (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
                2 * ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) =
          -((c : ℤ[T;T⁻¹]) • (punctureClass o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit +
            ((((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
              ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) •
              (1 : SkeinAlgebra o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit))) := by
  obtain ⟨φ, hli, hpun, h1, h2⟩ :=
    exists_algHom_torus_relations_of_sign ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit hε
  have hε' := hε.eq_one_or_eq_neg_one
  have hP1 := slopeClass_mul_slopeClass_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
    not_isUnit_laurent_sq_add_sq hε' hli hpun (h1 (1, 0) (0, 1) (by norm_num))
  obtain ⟨c, hc⟩ := exists_unit_relator_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
    not_isUnit_laurent_sq_add_sq hε' hli hpun (h2 (1, 0) (0, 1) (by norm_num)) hP1
  exact ⟨c, relations_of_base o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit hP1 hc⟩

/-- **Products of curves crossing once, and the relator, with the sign of the orientation.**
For the sign `ε` of the orientation of the once-punctured torus there is a unit `c` such that
for all `u`, `v` with `det (u, v) = 1` the classes `x_u`, `x_v` of the curves of slopes `u`,
`v` satisfy `x_u x_v = A x_(u + ε v) + A⁻¹ x_(u - ε v)` and
`A² x_u² + A⁻² x_v² + A² x_(u + ε v)² - A x_u x_v x_(u + ε v) - 2 A² - 2 A⁻² =
  -c (∂ + A² + A⁻²)`, where `∂` is the class of the loop round the puncture. -/
theorem exists_unit_slopeClass_relations_of_sign {ε : ℤ} (hε : IsSignOf o' ε) :
    ∃ c : Rˣ,
      (∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        slopeClass o' R A u * slopeClass o' R A v =
          (A : R) • slopeClass o' R A (u + ε • v) +
            ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u - ε • v)) ∧
      ∀ u v : ℤ × ℤ, u.1 * v.2 - u.2 * v.1 = 1 →
        (A : R) ^ 2 • slopeClass o' R A u ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • slopeClass o' R A v ^ 2 +
              (A : R) ^ 2 • slopeClass o' R A (u + ε • v) ^ 2 -
            (A : R) •
              (slopeClass o' R A u * slopeClass o' R A v * slopeClass o' R A (u + ε • v)) -
            algebraMap R (SkeinAlgebra o' R A) (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) =
          -((c : R) • (punctureClass o' R A +
            ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : SkeinAlgebra o' R A))) := by
  let _ : Algebra ℤ[T;T⁻¹] R := (LaurentPolynomial.eval₂ (Int.castRingHom R) A).toAlgebra
  have hA : Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T (R := ℤ) 1).unit = A := by
    apply Units.ext
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, RingHom.algebraMap_toAlgebra,
      eval₂_T, zpow_one]
  obtain ⟨c, h1, h2⟩ := exists_unit_slopeClass_relations_laurent_of_sign hε
  obtain ⟨c', h1', h2'⟩ := relations_map o' ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit R h1 h2
  rw [hA] at h1' h2'
  exact ⟨c', h1', h2'⟩

/-- **The product of two curves crossing once, for the standard orientation.**  When the
inclusion of the once-punctured torus into the torus carries the orientation to the standard
orientation of the torus, the classes of the curves of slopes `u`, `v` with `det (u, v) = 1`
satisfy `x_u x_v = A x_(u + v) + A⁻¹ x_(u - v)`, over every ring and at every parameter. -/
theorem slopeClass_mul_slopeClass_of_preserves
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    slopeClass o' R A u * slopeClass o' R A v =
      (A : R) • slopeClass o' R A (u + v) + ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u - v) := by
  obtain ⟨-, h1, -⟩ := exists_unit_slopeClass_relations_of_sign R A (Or.inl ⟨rfl, hp⟩)
  simpa using h1 u v h

/-- **The product of two curves crossing once, for the opposite orientation.**  When the
inclusion of the once-punctured torus into the torus carries the orientation to the opposite of
the standard orientation of the torus, the classes of the curves of slopes `u`, `v` with
`det (u, v) = 1` satisfy `x_u x_v = A x_(u - v) + A⁻¹ x_(u + v)`, over every ring and at every
parameter. -/
theorem slopeClass_mul_slopeClass_of_preserves_neg
    (hp : o'.Preserves (-Surface.torusOrientation)
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    slopeClass o' R A u * slopeClass o' R A v =
      (A : R) • slopeClass o' R A (u - v) + ((A⁻¹ : Rˣ) : R) • slopeClass o' R A (u + v) := by
  obtain ⟨-, h1, -⟩ := exists_unit_slopeClass_relations_of_sign R A (Or.inr ⟨rfl, hp⟩)
  simpa [sub_eq_add_neg] using h1 u v h

/-- The restriction of the standard orientation of the torus to the once-punctured torus has
the sign `1`. -/
theorem isSignOf_restrictOpens :
    IsSignOf (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) 1 :=
  Or.inl ⟨rfl, Manifold.Orientation.restrictOpens_preserves _ _⟩

end Skein.Punctured
