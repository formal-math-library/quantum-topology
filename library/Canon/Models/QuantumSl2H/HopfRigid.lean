import Canon.Models.QuantumSl2H.HopfEval

noncomputable section

open PowerSeries TensorProduct

namespace UhSl2

namespace HopfAux

open Scalar

section Natural

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S)

theorem map_map_am (c : ℚ⟦X⟧) :
    PowerSeries.map (f : R →+* S) (PowerSeries.map (algebraMap ℚ R) c) =
      PowerSeries.map (algebraMap ℚ S) c := by
  ext n; simp [coeff_map]

theorem map_ex (a : R) : PowerSeries.map (f : R →+* S) (ex a) = ex (f a) := by
  ext n; simp [coeff_map, coeff_ex]

theorem map_sh (x : R) : PowerSeries.map (f : R →+* S) (sh x) = sh (f x) := by
  simp [sh, map_ex]

theorem map_divX' (p : R⟦X⟧) :
    PowerSeries.map (f : R →+* S) (divX p) = divX (PowerSeries.map (f : R →+* S) p) := by
  ext n; simp [divX, coeff_map]

theorem cq_natural (x : R) : PowerSeries.map (f : R →+* S) (cq x) = cq (f x) := by
  rw [cq, cq, map_mul, map_map_am, map_divX', map_sh]

theorem sq_natural (y : R) : PowerSeries.map (f : R →+* S) (sq y) = sq (f y) := by
  simp only [sq, map_mul, map_C, map_map_am, map_dq, map_pow]
  simp

theorem phi_natural (x m : R) :
    PowerSeries.map (f : R →+* S) (phi x m) = phi (f x) (f m) := by
  rw [phi, phi, map_mul, map_map_am, map_dq]
  simp

/-- `s(x+1)² - s(x-1)² = cq(x)`, `s(y) = sinh(hy/16)/sinh(h/8)`. -/
theorem sq_sub_sq (x : R) : sq (x + 1) - sq (x - 1) = cq x := by
  have h1 := casimir_scalar x 0
  have h2 := casimir_scalar (x - 2) 0
  have h3 := phi_sub_phi x 0
  have h4 : C (algebraMap ℚ R 4⁻¹) * 4 = (1 : R⟦X⟧) := C_inv_four_mul
  rw [show x - 2 + 1 = x - 1 by ring, sub_add_cancel] at h2
  simp only [map_mul] at h1 h2
  linear_combination h1 - h2 + C (algebraMap ℚ R 4⁻¹) * h3 + cq x * h4

end Natural

/-- `cq(X) ∈ ℚ[X]⟦h⟧`. -/
abbrev cqP : (Polynomial ℚ)⟦X⟧ := cq Polynomial.X

/-- `s(X)² ∈ ℚ[X]⟦h⟧`. -/
abbrev sqP : (Polynomial ℚ)⟦X⟧ := sq Polynomial.X

theorem cq_eq_map {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    cq x = PowerSeries.map ((Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] R) : Polynomial ℚ →+* R)
      cqP := by
  rw [cq_natural, Polynomial.aeval_X]

theorem sq_eq_map {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    sq x = PowerSeries.map ((Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] R) : Polynomial ℚ →+* R)
      sqP := by
  rw [sq_natural, Polynomial.aeval_X]

section One

variable {B : Type*} [Ring B] [Algebra ℚ B]

attribute [local instance] Completed.psAlgebra Completed.isAdicComplete

theorem substP_mul_semiconj {y y' e : B⟦X⟧} (h : y * e = e * y') (P : (Polynomial ℚ)⟦X⟧) :
    substP P y * e = e * substP P y' := by
  rw [← evR_aeval, ← evR_aeval]
  exact evR_mul_comm _ _ e (fun r => aeval_mul_of_semiconj h r) P

theorem commute_substP {y e : B⟦X⟧} (h : Commute y e) (P : (Polynomial ℚ)⟦X⟧) :
    Commute (substP P y) e :=
  substP_mul_semiconj h.eq P

/-- `substP P` at `y` of the composite `P(X + c)`. -/
theorem substP_comp (P : (Polynomial ℚ)⟦X⟧) (p : Polynomial ℚ) (y : B⟦X⟧) :
    substP (PowerSeries.map ((Polynomial.aeval p : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) :
      Polynomial ℚ →+* Polynomial ℚ) P) y =
      substP P (Polynomial.aeval y p) := by
  rw [← substP_C_right, ← substP_substP, Scalar.substP_C]

theorem sq_sub_sq_subst (y : B⟦X⟧) : substP sqP (y + 1) - substP sqP (y - 1) = substP cqP y := by
  have h := congrArg (Scalar.substAlg y) (sq_sub_sq (Polynomial.X : Polynomial ℚ))
  rw [map_sub, Scalar.substAlg_apply, Scalar.substAlg_apply, Scalar.substAlg_apply,
    sq_eq_map (Polynomial.X + 1 : Polynomial ℚ), sq_eq_map (Polynomial.X - 1 : Polynomial ℚ),
    substP_comp, substP_comp] at h
  simpa using h

end One

section Rigid

variable {B : Type*} [Ring B] [Algebra ℚ B]

attribute [local instance] Completed.psAlgebra Completed.isAdicComplete

/-- `U_h(sl₂)` relations in `B⟦h⟧`: `H' = C h₀`, `[H', E'] = 2E'`, `[H', F'] = -2F'`,
`[E', F'] = cq(H')`. -/
structure QData (B : Type*) [Ring B] [Algebra ℚ B] where
  /-- The (constant) Cartan element. -/
  h0 : B
  /-- The raising element. -/
  E : B⟦X⟧
  /-- The deformed lowering element. -/
  F : B⟦X⟧
  hE : C h0 * E = E * (C h0 + 2)
  hF : C h0 * F = F * (C h0 - 2)
  hEF : E * F - F * E = substP cqP (C h0)

namespace QData

variable (D : QData B)

/-- `H' = C h₀`. -/
abbrev Hc : B⟦X⟧ := C D.h0

/-- `s(H' + 1)²`. -/
def sqv : B⟦X⟧ := substP sqP (D.Hc + 1)

/-- The quantum Casimir `C'_q = F'E' + s(H' + 1)²`. -/
def cas : B⟦X⟧ := D.F * D.E + D.sqv

/-- `μ' = G⁻¹(C'_q)`. -/
def mu : B⟦X⟧ := substP gInv D.cas

theorem hE_shift (c : B⟦X⟧) (hc : Commute c D.E) :
    (D.Hc + c) * D.E = D.E * (D.Hc + c + 2) := by
  rw [add_mul, D.hE, hc.eq]; noncomm_ring

theorem hF_shift (c : B⟦X⟧) (hc : Commute c D.F) :
    (D.Hc + c) * D.F = D.F * (D.Hc + c - 2) := by
  rw [add_mul, D.hF, hc.eq]; noncomm_ring

theorem cas_E : D.cas * D.E = D.E * D.cas := by
  have h1 : D.sqv * D.E = D.E * substP sqP (D.Hc + 2 + 1) := by
    refine substP_mul_semiconj ?_ sqP
    rw [D.hE_shift 1 (Commute.one_left _)]; congr 1; rw [add_assoc, add_assoc]; norm_num
  have h2 : substP cqP D.Hc * D.E = D.E * substP cqP (D.Hc + 2) :=
    substP_mul_semiconj D.hE cqP
  have h3 := sq_sub_sq_subst (D.Hc + 2)
  rw [show D.Hc + 2 - 1 = D.Hc + 1 by rw [add_sub_assoc]; norm_num, ← sqv] at h3
  have hEF' : D.E * D.F = D.F * D.E + substP cqP D.Hc := by rw [← D.hEF]; abel
  calc D.cas * D.E = D.F * D.E * D.E + D.E * substP sqP (D.Hc + 2 + 1) := by
        rw [cas, add_mul, h1]
    _ = D.F * D.E * D.E + D.E * (substP cqP (D.Hc + 2) + D.sqv) := by rw [← h3]; abel_nf
    _ = D.E * D.cas := by
        rw [cas, mul_add D.E (D.F * D.E), ← mul_assoc D.E D.F D.E, hEF', add_mul, h2,
          mul_add D.E (substP cqP (D.Hc + 2))]; abel

theorem cas_F : D.cas * D.F = D.F * D.cas := by
  have h1 : D.sqv * D.F = D.F * substP sqP (D.Hc - 1) := by
    refine substP_mul_semiconj ?_ sqP
    rw [D.hF_shift 1 (Commute.one_left _)]; congr 1
    rw [add_sub_assoc, sub_eq_add_neg D.Hc]; norm_num
  have h3 := sq_sub_sq_subst D.Hc
  rw [← sqv] at h3
  have hEF' : D.E * D.F = D.F * D.E + substP cqP D.Hc := by rw [← D.hEF]; abel
  calc D.cas * D.F = D.F * (D.E * D.F) + D.F * substP sqP (D.Hc - 1) := by
        rw [cas, add_mul, h1, mul_assoc]
    _ = D.F * (D.F * D.E + (D.sqv - substP sqP (D.Hc - 1))) +
          D.F * substP sqP (D.Hc - 1) := by rw [hEF', h3]
    _ = D.F * D.cas := by rw [cas]; noncomm_ring

theorem commute_Hc_sqv : Commute D.Hc D.sqv :=
  (commute_substP ((Commute.refl D.Hc).add_left (Commute.one_left _)) sqP).symm

theorem cas_H : Commute D.Hc D.cas := by
  have h : D.Hc * (D.F * D.E) = D.F * D.E * D.Hc := by
    have h' : (D.Hc - 2) * D.E = D.E * D.Hc := by rw [sub_mul, D.hE]; noncomm_ring
    rw [← mul_assoc, D.hF, mul_assoc, h', mul_assoc]
  exact Commute.add_right h D.commute_Hc_sqv

theorem commute_mu_E : Commute D.mu D.E := commute_substP D.cas_E gInv
theorem commute_mu_F : Commute D.mu D.F := commute_substP D.cas_F gInv
theorem commute_Hc_mu : Commute D.Hc D.mu := (commute_substP D.cas_H.symm gInv).symm

/-- Evaluation `R2 → B⟦h⟧` at `(H', μ')`. -/
def ev : R2 →ₐ[ℚ] B⟦X⟧ := ev2 D.Hc D.mu D.commute_Hc_mu

/-- `Φ(H', μ')`. -/
def Phi : B⟦X⟧ := evR D.ev.toRingHom (phi x2 m2)

/-- `Φ(H' + 2, μ')`. -/
def Phi2 : B⟦X⟧ := evR D.ev.toRingHom (phi (x2 + 2) m2)

theorem isUnit_Phi : IsUnit D.Phi := (isUnit_phi x2 m2).map (evR D.ev.toRingHom)
theorem isUnit_Phi2 : IsUnit D.Phi2 := (isUnit_phi (x2 + 2) m2).map (evR D.ev.toRingHom)

theorem Phi_E : D.Phi * D.E = D.E * D.Phi2 := by
  have hc : Commute (D.Hc + 2) D.mu := D.commute_Hc_mu.add_left (Commute.ofNat_left 2 _)
  have hs : Commute (x2 + 2 : R2) m2 := Commute.all _ _
  have e1 : D.Phi2 = evR (ev2 (D.Hc + 2) D.mu hc).toRingHom (phi x2 m2) := by
    have hσ : (D.ev.comp (ev2 (x2 + 2 : R2) m2 hs)) = ev2 (D.Hc + 2) D.mu hc :=
      R2_algHom_ext (by simp [ev, ev2_x2, map_ofNat]) (by simp [ev, ev2_m2])
    have e2 : (ev2 (D.Hc + 2) D.mu hc).toRingHom =
        D.ev.toRingHom.comp (ev2 (x2 + 2 : R2) m2 hs).toRingHom := by rw [← hσ]; rfl
    rw [e2, ← evR_map, Phi2]
    congr 1
    rw [show ((ev2 (x2 + 2 : R2) m2 hs).toRingHom : R2 →+* R2) =
      ((ev2 (x2 + 2 : R2) m2 hs : R2 →ₐ[ℚ] R2) : R2 →+* R2) from rfl, phi_natural,
      ev2_x2, ev2_m2]
  rw [e1, Phi]
  exact evR_mul_comm _ _ D.E (fun r => ev2_mul_of_semiconj _ _ D.hE D.commute_mu_E.eq r) _

theorem ev_C (r : R2) : evR D.ev.toRingHom (C r) = D.ev r := evR_C _ r

theorem ev_poly (y : R2) (z : B⟦X⟧) (hz : D.ev y = z) (P : (Polynomial ℚ)⟦X⟧) :
    evR D.ev.toRingHom (PowerSeries.map ((Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] R2) :
      Polynomial ℚ →+* R2) P) = substP P z := by
  have : D.ev.comp (Polynomial.aeval y) = Polynomial.aeval z :=
    Polynomial.algHom_ext (by simp [hz])
  have h2 : D.ev.toRingHom.comp ((Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] R2) :
      Polynomial ℚ →+* R2) = (Polynomial.aeval z).toRingHom := congrArg AlgHom.toRingHom this
  rw [evR_map, ← evR_aeval, h2]

theorem ev_gSer : evR D.ev.toRingHom (gSer m2) = D.cas := by
  rw [← substP_gPol_C, substP_C_right, D.ev_poly m2 D.mu (by simp [ev, ev2_m2]), mu, gPol_gInv]

theorem ev_sq : evR D.ev.toRingHom (sq (x2 + 1)) = D.sqv := by
  rw [sq_eq_map, D.ev_poly _ (D.Hc + 1) (by simp [ev, ev2_x2]), sqv]

theorem ev_cq : evR D.ev.toRingHom (cq x2) = substP cqP D.Hc := by
  rw [cq_eq_map, D.ev_poly _ D.Hc (by simp [ev, ev2_x2])]

/-- `¼(μ' - (H' - 1)²)`. -/
def a1 : B⟦X⟧ := algebraMap ℚ B⟦X⟧ 4⁻¹ * (D.mu - (D.Hc - 1) ^ 2)

/-- `¼(μ' - (H' + 1)²)`. -/
def a2 : B⟦X⟧ := algebraMap ℚ B⟦X⟧ 4⁻¹ * (D.mu - (D.Hc + 1) ^ 2)

theorem scalar1 {R : Type*} [CommRing R] [Algebra ℚ R] (x m : R) :
    C (algebraMap ℚ R 4⁻¹ * (m - (x - 1) ^ 2)) * phi x m = gSer m - sq (x + 1) + cq x := by
  have h2 := casimir_scalar (x - 2) m
  rw [show x - 2 + 1 = x - 1 by ring, sub_add_cancel] at h2
  have h3 := sq_sub_sq x
  linear_combination h2 + h3

theorem EF_eq : D.E * D.F = D.a1 * D.Phi := by
  have h := congrArg (evR D.ev.toRingHom) (scalar1 x2 m2)
  rw [map_mul, map_add, map_sub, D.ev_C, D.ev_gSer, D.ev_sq, D.ev_cq] at h
  have hev : D.ev (algebraMap ℚ R2 4⁻¹ * (m2 - (x2 - 1) ^ 2)) = D.a1 := by
    rw [map_mul, AlgHom.commutes, map_sub, map_pow, map_sub, map_one, ev, ev2_x2, ev2_m2, a1]
  rw [hev] at h
  change D.a1 * D.Phi = _ at h
  rw [h, cas, ← D.hEF]; abel

theorem FE_eq : D.F * D.E = D.a2 * D.Phi2 := by
  have h := congrArg (evR D.ev.toRingHom) (casimir_scalar x2 m2)
  rw [map_add, map_mul, D.ev_C, D.ev_gSer, D.ev_sq] at h
  have hev : D.ev (algebraMap ℚ R2 4⁻¹ * (m2 - (x2 + 1) ^ 2)) = D.a2 := by
    rw [map_mul, AlgHom.commutes, map_sub, map_pow, map_add, map_one, ev, ev2_x2, ev2_m2, a2]
  rw [hev] at h
  change D.a2 * D.Phi2 + D.sqv = D.cas at h
  rw [show D.F * D.E = D.cas - D.sqv by rw [cas]; abel, ← h]; abel

/-- The classical lowering element `f' = F' Φ(H', μ')⁻¹`. -/
def f : B⟦X⟧ := D.F * Ring.inverse D.Phi

theorem E_mul_f : D.E * D.f = D.a1 := by
  rw [f, ← mul_assoc, EF_eq, mul_assoc, Ring.mul_inverse_cancel _ D.isUnit_Phi, mul_one]

theorem f_mul_E : D.f * D.E = D.a2 := by
  have h : Ring.inverse D.Phi * D.E = D.E * Ring.inverse D.Phi2 := by
    calc Ring.inverse D.Phi * D.E =
        Ring.inverse D.Phi * (D.E * D.Phi2) * Ring.inverse D.Phi2 := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ D.isUnit_Phi2, mul_one]
      _ = D.E * Ring.inverse D.Phi2 := by
          rw [← Phi_E, ← mul_assoc, Ring.inverse_mul_cancel _ D.isUnit_Phi, one_mul]
  rw [f, mul_assoc, h, ← mul_assoc, FE_eq, mul_assoc, Ring.mul_inverse_cancel _ D.isUnit_Phi2,
    mul_one]

theorem four_inv_mul (y : B⟦X⟧) : algebraMap ℚ B⟦X⟧ 4⁻¹ * (4 * y) = y := by
  rw [← mul_assoc, ← map_ofNat (algebraMap ℚ B⟦X⟧) 4, ← map_mul]
  norm_num

theorem rigF_ef : D.E * D.f - D.f * D.E = D.Hc := by
  rw [E_mul_f, f_mul_E, a1, a2, ← mul_sub,
    show D.mu - (D.Hc - 1) ^ 2 - (D.mu - (D.Hc + 1) ^ 2) = 4 * D.Hc by noncomm_ring,
    four_inv_mul]

theorem commute_Hc_Phi : Commute D.Hc D.Phi :=
  (evR_mul_comm _ _ D.Hc (fun r => ev2_mul_of_semiconj _ _ rfl D.commute_Hc_mu.eq.symm r)
    (phi x2 m2)).symm

theorem rigF_hf : D.Hc * D.f - D.f * D.Hc = -(2 * D.f) := by
  obtain ⟨u, hu⟩ := D.isUnit_Phi
  have hc : Commute D.Hc (Ring.inverse D.Phi) := by
    rw [← hu, Ring.inverse_unit]
    exact (hu ▸ D.commute_Hc_Phi).units_inv_right
  rw [f, ← mul_assoc, D.hF, mul_assoc, sub_mul, hc.eq]; noncomm_ring

theorem rigF_mu : 4 * (D.f * D.E) + (D.Hc + 1) ^ 2 = D.mu := by
  rw [f_mul_E, a2, ← mul_assoc, (Commute.ofNat_left 4 _).eq, mul_assoc, four_inv_mul,
    sub_add_cancel]

theorem rigF_phi (g : R2 →ₐ[ℚ] B⟦X⟧) (hx : g x2 = D.Hc)
    (hm : g m2 = 4 * (D.f * D.E) + (D.Hc + 1) ^ 2) :
    D.f * evR g.toRingHom (phi x2 m2) = D.F := by
  have hg : g = D.ev := R2_algHom_ext (by rw [hx, ev, ev2_x2]) (by rw [hm, rigF_mu, ev, ev2_m2])
  rw [hg, ← Phi, f, mul_assoc, Ring.inverse_mul_cancel _ D.isUnit_Phi, mul_one]

end QData

end Rigid

end HopfAux

end UhSl2
