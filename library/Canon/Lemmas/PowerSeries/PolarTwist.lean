import Canon.Lemmas.PowerSeries.Sqrt

/-!
# The polar twist of a series with respect to an involution

Let `σ` be an involutive ring endomorphism of the ring of formal series over a ring in which
`2` is invertible, keeping the constant term `1` (for instance the exchange of the two factors
of `(A ⊗ A)[[ℏ]]`), and let `R` be a series with constant term `1`.  Put `Y = (σ(R) R)^{1/2}` and
`G = (R Y⁻¹)^{1/2}`.  Then `σ(G) G = 1`, and the twisted series `σ(G) R G⁻¹ = σ(G) R σ(G)` is
fixed by `σ`.  The series `G` commutes with what commutes with `R` and `σ(R)`, and a
homomorphism that sends `R` and `σ(R)` to `1` sends `G` to `1`.
-/

namespace PowerSeries

variable {S : Type*} [Ring S] [Invertible (2 : S)]

/-- The series `Y = (σ(R) R)^{1/2}`. -/
noncomputable def polarModulus (σ : PowerSeries S →+* PowerSeries S) (R : PowerSeries S) :
    PowerSeries S :=
  sqrtSeries (σ R * R)

/-- The polar twist `G = (R Y⁻¹)^{1/2}` of a series `R` with constant term `1` with respect to an
involution `σ`, where `Y = (σ(R) R)^{1/2}`. -/
noncomputable def polarTwist (σ : PowerSeries S →+* PowerSeries S) (R : PowerSeries S) :
    PowerSeries S :=
  sqrtSeries (R * Ring.inverse (polarModulus σ R))

variable (σ : PowerSeries S →+* PowerSeries S) (R : PowerSeries S)

/-- The polar modulus has constant term `1`. -/
@[simp]
theorem constantCoeff_polarModulus : constantCoeff (polarModulus σ R) = 1 :=
  constantCoeff_sqrtSeries _

/-- The polar twist has constant term `1`. -/
@[simp]
theorem constantCoeff_polarTwist : constantCoeff (polarTwist σ R) = 1 :=
  constantCoeff_sqrtSeries _

omit [Invertible (2 : S)] in
/-- The inverse of a series with constant term `1` has constant term `1`. -/
theorem constantCoeff_ringInverse {Z : PowerSeries S} (hZ : constantCoeff Z = 1) :
    constantCoeff (Ring.inverse Z) = 1 := by
  have h : constantCoeff (Z * Ring.inverse Z) = 1 := by
    rw [Ring.mul_inverse_cancel _ (isUnit_of_constantCoeff_eq_one hZ), map_one]
  rwa [map_mul, hZ, one_mul] at h

variable {σ R}

omit [Invertible (2 : S)] in
/-- A series that commutes with an invertible series commutes with its inverse. -/
theorem commute_ringInverse {Z Y : PowerSeries S} (hY : IsUnit Y) (h : Commute Z Y) :
    Commute Z (Ring.inverse Y) := by
  obtain ⟨U, rfl⟩ := hY
  rw [Ring.inverse_unit]
  exact h.units_inv_right

section

variable (hσ : ∀ Z, σ (σ Z) = Z)
  (hσ1 : ∀ Z : PowerSeries S, constantCoeff Z = 1 → constantCoeff (σ Z) = 1)
  (hR : constantCoeff R = 1)

include hσ hσ1 hR

omit hσ in
/-- The square of the polar modulus `Y` of `R` is `σ(R) R`. -/
theorem polarModulus_mul_self : polarModulus σ R * polarModulus σ R = σ R * R :=
  sqrtSeries_mul_self (by rw [map_mul, hσ1 R hR, hR, one_mul])

/-- `σ(Y) R = R Y`. -/
theorem map_polarModulus_mul : σ (polarModulus σ R) * R = R * polarModulus σ R := by
  obtain ⟨U, hU⟩ := isUnit_of_constantCoeff_eq_one hR
  have hx : constantCoeff (σ R * R) = 1 := by rw [map_mul, hσ1 R hR, hR, one_mul]
  have h1 : σ (polarModulus σ R) = sqrtSeries (R * σ R) := by
    rw [polarModulus, map_sqrtSeries σ hσ1 hx, map_mul, hσ]
  have h2 : R * σ R =
      (U : PowerSeries S) * (σ R * R) * ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) := by
    rw [hU, mul_assoc, mul_assoc, ← hU, Units.mul_inv, mul_one]
  rw [h1, h2, sqrtSeries_conj U hx, mul_assoc, ← hU, Units.inv_mul, mul_one]
  rfl

/-- The factor `R Y⁻¹` is inverted by `σ`. -/
theorem map_mul_ringInverse_polarModulus_mul :
    σ (R * Ring.inverse (polarModulus σ R)) * (R * Ring.inverse (polarModulus σ R)) = 1 := by
  have hY : IsUnit (polarModulus σ R) := isUnit_sqrtSeries _
  have hYσ : IsUnit (σ (polarModulus σ R)) := hY.map σ
  have hRu : IsUnit R := isUnit_of_constantCoeff_eq_one hR
  have e1 : σ (Ring.inverse (polarModulus σ R)) = Ring.inverse (σ (polarModulus σ R)) := by
    have h : σ (Ring.inverse (polarModulus σ R)) * σ (polarModulus σ R) = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hY, map_one]
    calc σ (Ring.inverse (polarModulus σ R))
        = σ (Ring.inverse (polarModulus σ R)) *
            (σ (polarModulus σ R) * Ring.inverse (σ (polarModulus σ R))) := by
          rw [Ring.mul_inverse_cancel _ hYσ, mul_one]
      _ = Ring.inverse (σ (polarModulus σ R)) := by rw [← mul_assoc, h, one_mul]
  -- σ(Y)⁻¹ R = R Y⁻¹
  have e2 : Ring.inverse (σ (polarModulus σ R)) * R = R * Ring.inverse (polarModulus σ R) := by
    calc Ring.inverse (σ (polarModulus σ R)) * R
        = Ring.inverse (σ (polarModulus σ R)) * (R * polarModulus σ R) *
            Ring.inverse (polarModulus σ R) := by
          rw [mul_assoc, mul_assoc R, Ring.mul_inverse_cancel _ hY, mul_one]
      _ = R * Ring.inverse (polarModulus σ R) := by
          rw [← map_polarModulus_mul hσ hσ1 hR, ← mul_assoc,
            Ring.inverse_mul_cancel _ hYσ, one_mul]
  calc σ (R * Ring.inverse (polarModulus σ R)) * (R * Ring.inverse (polarModulus σ R))
      = σ R * (Ring.inverse (σ (polarModulus σ R)) * R) * Ring.inverse (polarModulus σ R) := by
        rw [map_mul, e1]; noncomm_ring
    _ = σ R * R * (Ring.inverse (polarModulus σ R) * Ring.inverse (polarModulus σ R)) := by
        rw [e2]; noncomm_ring
    _ = polarModulus σ R * (polarModulus σ R * Ring.inverse (polarModulus σ R)) *
          Ring.inverse (polarModulus σ R) := by
        rw [← polarModulus_mul_self hσ1 hR]; noncomm_ring
    _ = 1 := by rw [Ring.mul_inverse_cancel _ hY, mul_one, Ring.mul_inverse_cancel _ hY]

/-- The polar twist is inverted by the involution: `σ(G) G = 1`. -/
theorem map_polarTwist_mul : σ (polarTwist σ R) * polarTwist σ R = 1 := by
  have h1 : constantCoeff (R * Ring.inverse (polarModulus σ R)) = 1 := by
    rw [map_mul, hR, one_mul, constantCoeff_ringInverse (constantCoeff_polarModulus σ R)]
  rw [polarTwist, map_sqrtSeries σ hσ1 h1]
  exact sqrtSeries_mul_sqrtSeries_of_mul_eq_one (hσ1 _ h1)
    (map_mul_ringInverse_polarModulus_mul hσ hσ1 hR)

/-- The image under `σ` of the polar twist is its inverse, on the right. -/
theorem polarTwist_mul_map : polarTwist σ R * σ (polarTwist σ R) = 1 := by
  have h := map_polarTwist_mul hσ hσ1 hR
  have hu : IsUnit (polarTwist σ R) := isUnit_sqrtSeries _
  obtain ⟨U, hU⟩ := hu
  rw [← hU] at h ⊢
  have : σ (U : PowerSeries S) = ((U⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) := by
    calc σ (U : PowerSeries S) = σ (U : PowerSeries S) * ((U : PowerSeries S) * ↑U⁻¹) := by
          rw [Units.mul_inv, mul_one]
      _ = ↑U⁻¹ := by rw [← mul_assoc, h, one_mul]
  rw [this, Units.mul_inv]

omit hσ hσ1 in
/-- `R = G G Y`. -/
theorem eq_polarTwist_mul_polarTwist_mul_polarModulus :
    R = polarTwist σ R * polarTwist σ R * polarModulus σ R := by
  have h1 : constantCoeff (R * Ring.inverse (polarModulus σ R)) = 1 := by
    rw [map_mul, hR, one_mul, constantCoeff_ringInverse (constantCoeff_polarModulus σ R)]
  rw [polarTwist, sqrtSeries_mul_self h1, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_sqrtSeries _), mul_one]

/-- The twisted series `σ(G) R G⁻¹`, written with `G⁻¹ = σ(G)`, is `G Y G⁻¹`. -/
theorem map_polarTwist_mul_mul_map_polarTwist :
    σ (polarTwist σ R) * R * σ (polarTwist σ R) =
      polarTwist σ R * polarModulus σ R * σ (polarTwist σ R) := by
  have hRe := eq_polarTwist_mul_polarTwist_mul_polarModulus (σ := σ) hR
  calc σ (polarTwist σ R) * R * σ (polarTwist σ R)
      = σ (polarTwist σ R) * (polarTwist σ R * polarTwist σ R * polarModulus σ R) *
          σ (polarTwist σ R) := by rw [← hRe]
    _ = polarTwist σ R * polarModulus σ R * σ (polarTwist σ R) := by
        rw [← mul_assoc, ← mul_assoc, map_polarTwist_mul hσ hσ1 hR, one_mul]

/-- The twisted series is fixed by the involution. -/
theorem map_twisted_eq :
    σ (σ (polarTwist σ R) * R * σ (polarTwist σ R)) =
      σ (polarTwist σ R) * R * σ (polarTwist σ R) := by
  have hG := map_polarTwist_mul hσ hσ1 hR
  have hG' := polarTwist_mul_map hσ hσ1 hR
  have hY := map_polarModulus_mul hσ hσ1 hR
  have hRe := eq_polarTwist_mul_polarTwist_mul_polarModulus (σ := σ) hR
  -- σ(R) G G = Y
  have h3 : σ R * (polarTwist σ R * polarTwist σ R) = polarModulus σ R := by
    have hYu : IsUnit (polarModulus σ R) := isUnit_sqrtSeries _
    have h4 : σ R * (polarTwist σ R * polarTwist σ R) * polarModulus σ R =
        polarModulus σ R * polarModulus σ R := by
      rw [mul_assoc, ← hRe, polarModulus_mul_self hσ1 hR]
    calc σ R * (polarTwist σ R * polarTwist σ R)
        = σ R * (polarTwist σ R * polarTwist σ R) * polarModulus σ R *
            Ring.inverse (polarModulus σ R) := by
          rw [mul_assoc _ (polarModulus σ R), Ring.mul_inverse_cancel _ hYu, mul_one]
      _ = polarModulus σ R := by
          rw [h4, mul_assoc, Ring.mul_inverse_cancel _ hYu, mul_one]
  rw [map_mul, map_mul, hσ, map_polarTwist_mul_mul_map_polarTwist hσ hσ1 hR]
  calc polarTwist σ R * σ R * polarTwist σ R
      = polarTwist σ R * (σ R * (polarTwist σ R * polarTwist σ R)) * σ (polarTwist σ R) := by
        rw [mul_assoc (polarTwist σ R) (σ R * _), mul_assoc (σ R),
          mul_assoc (polarTwist σ R) _ (σ _), hG', mul_one, mul_assoc]
    _ = polarTwist σ R * polarModulus σ R * σ (polarTwist σ R) := by rw [h3]

end

/-- What commutes with `R` and with `σ(R)` commutes with the polar twist of `R`. -/
theorem commute_polarTwist
    (hσ1 : ∀ Z : PowerSeries S, constantCoeff Z = 1 → constantCoeff (σ Z) = 1)
    (hR : constantCoeff R = 1) {Z : PowerSeries S} (h : Commute Z R) (h' : Commute Z (σ R)) :
    Commute Z (polarTwist σ R) := by
  have hx : constantCoeff (σ R * R) = 1 := by rw [map_mul, hσ1 R hR, hR, one_mul]
  have hY : Commute Z (polarModulus σ R) := commute_sqrtSeries hx (h'.mul_right h)
  have hYi : Commute Z (Ring.inverse (polarModulus σ R)) :=
    commute_ringInverse (isUnit_sqrtSeries _) hY
  exact commute_sqrtSeries
    (by rw [map_mul, hR, one_mul, constantCoeff_ringInverse (constantCoeff_polarModulus σ R)])
    (h.mul_right hYi)

/-- A homomorphism that sends `R` and `σ(R)` to `1` sends the polar twist of `R` to `1`. -/
theorem map_polarTwist_eq_one {T : Type*} [Ring T] [Invertible (2 : T)]
    (θ : PowerSeries S →+* PowerSeries T)
    (hθ : ∀ Z : PowerSeries S, constantCoeff Z = 1 → constantCoeff (θ Z) = 1)
    (hσ1 : ∀ Z : PowerSeries S, constantCoeff Z = 1 → constantCoeff (σ Z) = 1)
    (hR : constantCoeff R = 1) (h : θ R = 1) (h' : θ (σ R) = 1) :
    θ (polarTwist σ R) = 1 := by
  have hx : constantCoeff (σ R * R) = 1 := by rw [map_mul, hσ1 R hR, hR, one_mul]
  have hY : θ (polarModulus σ R) = 1 := by
    rw [polarModulus, map_sqrtSeries θ hθ hx, map_mul, h, h', one_mul, sqrtSeries_one]
  have hYu : IsUnit (polarModulus σ R) := isUnit_sqrtSeries _
  have hYi : θ (Ring.inverse (polarModulus σ R)) = 1 := by
    have h2 : θ (Ring.inverse (polarModulus σ R)) * θ (polarModulus σ R) = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hYu, map_one]
    rwa [hY, mul_one] at h2
  rw [polarTwist, map_sqrtSeries θ hθ
    (by rw [map_mul, hR, one_mul, constantCoeff_ringInverse (constantCoeff_polarModulus σ R)]),
    map_mul, h, hYi, one_mul, sqrtSeries_one]

end PowerSeries
