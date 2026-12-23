import Canon.RingTheory.Perfectoid.Integral
import Mathlib.RingTheory.WittVector.Compare

noncomputable section

open WittVector

namespace NT.Witnesses.RingTheory.Perfectoid.Integral

variable (p : ℕ) [hp : Fact p.Prime]

/-- Two ring maps out of `ℤ_p` agree when `p` is nilpotent in the target. -/
theorem padicInt_ringHom_ext {T : Type*} [CommRing T] (M : ℕ) (hM : (p : T) ^ M = 0)
    (f g : ℤ_[p] →+* T) : f = g := by
  have key : ∀ h : ℤ_[p] →+* T, ∀ x, h x = (x.appr M : T) := fun h x => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec M x)
    have hx : x = (x.appr M : ℤ_[p]) + c * (p : ℤ_[p]) ^ M := by rw [hc]; ring
    rw [congrArg h hx, map_add, map_mul, map_pow, map_natCast, map_natCast, hM, mul_zero,
      add_zero]
  exact RingHom.ext fun x => (key f x).trans (key g x).symm

/-- The ring map `ℤ_p → ℤ/p^M → T` when `p^M = 0` in `T`. -/
def padicIntTo {T : Type*} [CommRing T] (M : ℕ) (hM : (p : T) ^ M = 0) : ℤ_[p] →+* T :=
  letI := ringChar.charP T
  (ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow]; exact hM)) T).comp (PadicInt.toZModPow M)

/-- `p` is not a unit in `ℤ/p²`. -/
instance factNotIsUnit : Fact ¬IsUnit (p : ZMod (p ^ 2)) := ⟨fun h => by
  have h1 : ((p : ZMod (p ^ 2)) * p) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  obtain ⟨u, hu⟩ := h
  have h2 : (p : ZMod (p ^ 2)) = 0 := by
    have := congrArg (· * (↑u⁻¹ : ZMod (p ^ 2))) h1
    simpa [← hu, mul_assoc] using this
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd hp.out.pos h2
  have := Nat.pow_lt_pow_right hp.out.one_lt (show 1 < 2 by norm_num)
  rw [pow_one] at this
  omega⟩

local notation "O" => ZMod (p ^ 2)

/-- `ℤ/p → O/p`. -/
def iota : ZMod p →+* ModP O p := ZMod.castHom dvd_rfl _

/-- `O/p → ℤ/p`. -/
def modPTo : ModP O p →+* ZMod p :=
  Ideal.Quotient.lift _ (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp

theorem iota_modPTo (z : ModP O p) : iota p (modPTo p z) = z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have : (iota p).comp (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) =
      Ideal.Quotient.mk _ := Subsingleton.elim _ _
  rw [modPTo, Ideal.Quotient.lift_mk, ← RingHom.comp_apply, this]

/-- Frobenius is the identity on `O/p`. -/
theorem pow_p_modP (z : ModP O p) : z ^ p = z := by
  rw [← iota_modPTo p z, ← map_pow, ZMod.pow_card]

/-- Every coordinate map `O♭ → O/p` is the zeroth one. -/
theorem preTilt_coeff_eq (r : ℕ) (y : PreTilt O p) : PreTilt.coeff r y = PreTilt.coeff 0 y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← ih, ← PreTilt.coeff_pow_p y r, pow_p_modP]

/-- `A_inf(O) → W(𝔽_p) ≅ ℤ_p`. -/
def toPadicInt : Ainf O p →+* ℤ_[p] :=
  (WittVector.equiv p : WittVector p (ZMod p) →+* ℤ_[p]).comp
    (WittVector.map ((modPTo p).comp (PreTilt.coeff 0)))

/-- `p^{2r} = 0` in `W_r(O)`, a ring of order `p^{2r}`. -/
theorem pow_eq_zero_trunc (r : ℕ) : (p : TruncatedWittVector p r O) ^ (2 * r) = 0 := by
  have hcard : Fintype.card (TruncatedWittVector p r O) = p ^ (2 * r) := by
    rw [TruncatedWittVector.card, ZMod.card, ← pow_mul]
  have := card_nsmul_eq_zero (x := (1 : TruncatedWittVector p r O))
  rw [hcard, nsmul_one, Nat.cast_pow] at this
  exact this

/-- Reduction modulo `p`, `W_r(O) → W_r(O/p)`. -/
def reduce (r : ℕ) : TruncatedWittVector p r O →+* TruncatedWittVector p r (ModP O p) :=
  RingHom.liftOfSurjective (WittVector.truncate r) (WittVector.truncate_surjective p r O)
    ⟨(WittVector.truncate r).comp (WittVector.map (Ideal.Quotient.mk _)), fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      ext i
      rw [RingHom.comp_apply, coeff_truncate, map_coeff, ← coeff_truncate, hx]
      simp⟩

theorem reduce_coeff (r : ℕ) (z : TruncatedWittVector p r O) (i : Fin r) :
    (reduce p r z).coeff i = Ideal.Quotient.mk _ (z.coeff i) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p r O z
  rw [reduce, RingHom.liftOfSurjective_comp_apply, RingHom.comp_apply, coeff_truncate,
    map_coeff, coeff_truncate]

/-- `θ̃_r : A_inf(O) ≅ ℤ_p → ℤ/p^{2r} → W_r(O)`. -/
def thetaTilde (r : ℕ) : Ainf O p →+* TruncatedWittVector p r O :=
  (padicIntTo p (2 * r) (pow_eq_zero_trunc p r)).comp (toPadicInt p)

/-- The `θ̃`-family of `O = ℤ/p²`: `θ̃_r = (ℤ_p → ℤ/p^{2r} → W_r(ℤ/p²)) ∘ (A_inf(O) ≅ ℤ_p)`; a
mixed-characteristic instance (`O` of characteristic `p²`, `O♭ = 𝔽_p`, `A_inf(O) = ℤ_p`) in
which `F` is not the restriction. Not the source's `O = O_C`, and not perfectoid.
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
def thetaFamilyZModSq : Ainf.ThetaFamily (ZMod (p ^ 2)) p where
  thetaTilde := thetaTilde p
  frobenius_comp r := by
    rw [thetaTilde, thetaTilde, ← RingHom.comp_assoc]
    congr 1
    exact padicInt_ringHom_ext p (2 * r) (pow_eq_zero_trunc p r) _ _
  mk_coeff r x i := by
    rw [← reduce_coeff]
    have hM : (p : TruncatedWittVector p r (ModP O p)) ^ (2 * r) = 0 := by
      rw [← map_natCast (reduce p r), ← map_pow, pow_eq_zero_trunc, map_zero]
    have hx : (WittVector.truncate r).comp (WittVector.map (PreTilt.coeff r)) =
        ((WittVector.truncate r).comp ((WittVector.map (iota p)).comp
          ((WittVector.equiv p).symm : ℤ_[p] →+* WittVector p (ZMod p)))).comp (toPadicInt p) := by
      refine RingHom.ext fun y => ?_
      simp only [toPadicInt, RingHom.comp_apply]
      erw [RingEquiv.symm_apply_apply]
      congr 1
      ext n
      simp only [map_coeff, RingHom.comp_apply, iota_modPTo, preTilt_coeff_eq]
    have h := congrArg (fun f => f x) (congrArg (·.comp (toPadicInt p))
      (padicInt_ringHom_ext p (2 * r) hM
        ((reduce p r).comp (padicIntTo p (2 * r) (pow_eq_zero_trunc p r)))
        ((WittVector.truncate r).comp ((WittVector.map (iota p)).comp
          ((WittVector.equiv p).symm : ℤ_[p] →+* WittVector p (ZMod p))))))
    simp only [← hx] at h
    rw [thetaTilde, ← RingHom.comp_apply (reduce p r), ← RingHom.comp_assoc]
    rw [h, RingHom.comp_apply, coeff_truncate, map_coeff]

/-- The concrete instance at `p = 2`: `O = ℤ/4`, `A_inf(O) = W(𝔽_2) = ℤ_2`,
`θ̃_r : ℤ_2 → ℤ/2^{2r} → W_r(ℤ/4)`. An off-source witness, not the model: `ℤ/4` is not perfectoid,
so it is not the source's object (the source has `O` perfectoid, e.g. `O = O_C`). The model is
`PerfectoidIntegralSanity.thetaFamilyZMod` (BMS Example 3.15).
Catalogue: nt-def-the-maps-r-and-r-a-inf-w-r-o. -/
def thetaFamilyZ4 : Ainf.ThetaFamily (ZMod (2 ^ 2)) 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  thetaFamilyZModSq 2

end NT.Witnesses.RingTheory.Perfectoid.Integral
