import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris
import Canon.NumberTheory.PAdicHodge.Thickening
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.DividedPowers.Padic

universe u v w

open Ideal WittVector CategoryTheory
open scoped TensorProduct

noncomputable section

namespace AlgHom
variable {A : Type u} {D : Type w} {V : Type v} [CommRing A] [CommRing D] [CommRing V]
  [Algebra A D] [Algebra A V]

/-- `(D, θ, γ)` is a `π`-adic `A`-pd-thickening of `V`: `θ` is surjective and the divided powers
`γ` of `ker θ` are compatible with `γπ` on `(π)`: `aπ ∈ ker θ → γ_m(aπ) = a^m γπ_m(π)`.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
def IsPDThickening (π : A) (γπ : DividedPowers (span {π})) (θ : D →ₐ[A] V)
    (γ : DividedPowers (RingHom.ker θ)) : Prop :=
  Function.Surjective θ ∧ ∀ (a : D) (m : ℕ), a * algebraMap A D π ∈ RingHom.ker θ →
    γ m (a * algebraMap A D π) = a ^ m * algebraMap A D (γπ m π)

/-- A formal `π`-adic `A`-pd-thickening: a `π`-adic one with `D` `π`-adically separated, complete.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-formal-divided-power-thickening. -/
def IsFormalPDThickening (π : A) (γπ : DividedPowers (span {π})) (θ : D →ₐ[A] V)
    (γ : DividedPowers (RingHom.ker θ)) : Prop :=
  θ.IsPDThickening π γπ γ ∧ IsAdicComplete ((span {π}).map (algebraMap A D)) D

end AlgHom

/-- A `π`-adic `A`-pd-thickening `(D, θ, γ)` of `V`, as an object of their category.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
structure Algebra.PDThickening (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V]
    (π : A) (γπ : DividedPowers (span {π})) extends Algebra.Thickening.{u, v, w} A V where
  /-- The divided powers `γ` of `ker θ`. -/
  dpow : DividedPowers (RingHom.ker θ)
  isPDThickening : θ.IsPDThickening π γπ dpow

namespace Algebra.PDThickening
variable {A : Type u} {V : Type v} [CommRing A] [CommRing V] [Algebra A V] {π : A}
  {γπ : DividedPowers (span {π})}

/-- The category of `π`-adic `A`-pd-thickenings: `A`-algebra PD morphisms `α` with `θ ∘ α = θ`.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
instance : Category (Algebra.PDThickening.{u, v, w} A V π γπ) where
  Hom D E := {f : D.carrier →ₐ[A] E.carrier //
    E.θ.comp f = D.θ ∧ DividedPowers.IsDPMorphism D.dpow E.dpow f.toRingHom}
  id D := ⟨AlgHom.id A D.carrier, AlgHom.comp_id _,
    (DividedPowers.DPMorphism.id D.dpow).isDPMorphism⟩
  comp f g := ⟨g.1.comp f.1, by rw [← AlgHom.comp_assoc, g.2.1, f.2.1], g.2.2.comp _ f.2.2⟩
  id_comp f := Subtype.ext (AlgHom.comp_id f.1)
  comp_id f := Subtype.ext (AlgHom.id_comp f.1)
  assoc f g h := Subtype.ext (AlgHom.comp_assoc h.1 g.1 f.1).symm

/-- `D` is the universal `π`-adic `A`-pd-thickening of `V`: an initial object.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
def IsUniversal (D : Algebra.PDThickening.{u, v, w} A V π γπ) : Prop :=
  ∀ E, Nonempty (Unique (D ⟶ E))

/-- `D` is the universal formal `π`-adic `A`-pd-thickening: formal, initial among formal ones.
See more: fontaine-corps-periodes, 2.1.2.
Catalogue: nt-def-formal-divided-power-thickening. -/
def IsUniversalFormal (D : Algebra.PDThickening.{u, v, w} A V π γπ) : Prop :=
  D.θ.IsFormalPDThickening π γπ D.dpow ∧
    ∀ E : Algebra.PDThickening.{u, v, w} A V π γπ, E.θ.IsFormalPDThickening π γπ E.dpow →
      Nonempty (Unique (D ⟶ E))

end Algebra.PDThickening

/-- The `p`-adic completion of the envelope of `I ∋ p` compatible with `γ_n(p) = pⁿ/n!`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
abbrev CompatibleDividedPowerEnvelope.Completion {B : Type u} [CommRing B] (I : Ideal B) (p : ℕ)
    (hpI : (p : B) ∈ I) : Type u :=
  AdicCompletion (span {(p : CompatibleDividedPowerEnvelope I p hpI)})
    (CompatibleDividedPowerEnvelope I p hpI)

/-- The divided power `γ_n(x)` of `x ∈ I` in the completed compatible envelope.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def CompatibleDividedPowerEnvelope.Completion.dpow {B : Type u} [CommRing B] {I : Ideal B}
    {p : ℕ} {hpI : (p : B) ∈ I} (n : ℕ) (x : I) : Completion I p hpI :=
  algebraMap (CompatibleDividedPowerEnvelope I p hpI) _ (CompatibleDividedPowerEnvelope.dpow n x)

namespace CompatibleDividedPowerEnvelope.Completion

section Theta
variable (S : Type v) [CommRing S] (p : ℕ) [Fact p.Prime] [IsAdicComplete (span {(p : S)}) S]

/-- `ℤ_p → S` for `S` `p`-adically complete: `ℤ_p → ℤ/pⁿ → S/pⁿ`, compatible in `n`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def padicIntHom : ℤ_[p] →+* S :=
  IsAdicComplete.liftRingHom (span {(p : S)}) (fun n => (Ideal.quotientMap _ (Int.castRingHom S)
      (span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, mem_comap, span_singleton_pow, mem_span_singleton]
        exact ⟨1, by simp only [Nat.cast_pow, eq_intCast, Int.cast_pow, Int.cast_natCast,
          mul_one]⟩)))).comp
      ((Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom.comp (PadicInt.toZModPow n)))
    fun {m n} hmn => by
      rw [← PadicInt.zmod_cast_comp_toZModPow m n hmn]
      simp only [← RingHom.comp_assoc]
      congr 1
      exact Subsingleton.elim _ _

/-- `pⁿ/n! ∈ S`: the image of `γ_n(p) = pⁿ/n! ∈ ℤ_p` under `ℤ_p → S`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def dpowCoeff (n : ℕ) : S :=
  padicIntHom S p ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p]))

variable {S p} {B : Type u} [CommRing B] {I : Ideal B} (f : B →+* S)
  (hf : ∀ x ∈ I, f x ∈ span {(p : S)})

/-- A chosen `v ∈ S` with `f(x) = v p`, for `x ∈ I`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def divP (x : I) : S :=
  (mem_span_singleton'.1 (hf x x.2)).choose

/-- The `Γ` step of `θ`: `Γ_B(I) → S`, `γ_n(x) ↦ (pⁿ/n!) vⁿ` where `f(x) = v p`, well defined
because `pⁿ/n! ∈ pℤ_p` for `n ≥ 1` kills the `p`-torsion ambiguity of `v`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def thetaDividedPowerAlgebra : DividedPowerAlgebra B I →+* S :=
  letI : Algebra B S := f.toAlgebra
  haveI hdiv (x : I) : divP f hf x * p = f x := (mem_span_singleton'.1 (hf x x.2)).choose_spec
  haveI hpow (n : ℕ) {a b : S} (h : a * p = b * p) :
      dpowCoeff S p n * a ^ n = dpowCoeff S p n * b ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [pow_zero]
    obtain ⟨d, hd⟩ := mem_span_singleton'.1
      ((PadicInt.dividedPowers p).dpow_mem hn (mem_span_singleton_self (p : ℤ_[p])))
    obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow a b n
    have hab : (a - b) * p = 0 := by rw [sub_mul, h, sub_self]
    rw [← sub_eq_zero, ← mul_sub, he, dpowCoeff, ← hd, map_mul, map_natCast]
    calc padicIntHom S p d * p * ((a - b) * e) = padicIntHom S p d * e * ((a - b) * p) := by ring
      _ = 0 := by rw [hab, mul_zero]
  haveI hmul (m n : ℕ) :
      dpowCoeff S p m * dpowCoeff S p n = ((m + n).choose m : S) * dpowCoeff S p (m + n) := by
    rw [dpowCoeff, dpowCoeff, dpowCoeff, ← map_mul,
      (PadicInt.dividedPowers p).mul_dpow (mem_span_singleton_self _), map_mul, map_natCast]
  (DividedPowerAlgebra.lift' (f := fun nx : ℕ × I => dpowCoeff S p nx.1 * divP f hf nx.2 ^ nx.1)
    (fun _ => by
      rw [pow_zero, mul_one, dpowCoeff,
        (PadicInt.dividedPowers p).dpow_zero (mem_span_singleton_self _), map_one])
    (fun n r x => by
      have h : divP f hf (r • x) * p = (f r * divP f hf x) * p := by
        rw [hdiv, mul_assoc, hdiv, Submodule.coe_smul, smul_eq_mul, map_mul]
      rw [hpow n h, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_pow]
      ring)
    (fun m n x => by
      rw [nsmul_eq_mul]
      calc _ = (dpowCoeff S p m * dpowCoeff S p n) * divP f hf x ^ (m + n) := by ring
        _ = _ := by rw [hmul]; ring)
    (fun n x y => by
      have h : divP f hf (x + y) * p = (divP f hf x + divP f hf y) * p := by
        rw [hdiv, add_mul, hdiv, hdiv, Submodule.coe_add, map_add]
      simp only
      rw [hpow n h, (Commute.all _ _).add_pow', Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl => ?_
      obtain rfl : k + l = n := Finset.mem_antidiagonal.1 hkl
      have hc := hmul k l
      rw [nsmul_eq_mul]
      linear_combination (-(divP f hf x ^ k * divP f hf y ^ l)) * hc)).toRingHom

end Theta

end CompatibleDividedPowerEnvelope.Completion

section RelativeACris
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- The PD ideal `ker θ_A + (p)` of `A ⊗_ℤ W(R_V)` whose compatible envelope is `A_cris(V/A)`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def RelativeACris.pdIdeal : Ideal (A ⊗[ℤ] Ainf V p) :=
  RingHom.ker (fontaineThetaBaseChange A V p) ⊔ span {(p : A ⊗[ℤ] Ainf V p)}

/-- The PD ideal `ker θ + (p)` of `W(R_V)` whose compatible envelope is `A_cris(V)`.
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
def RelativeACris.Witt.pdIdeal : Ideal (Ainf V p) :=
  RingHom.ker (fontaineTheta V p) ⊔ span {(p : Ainf V p)}

variable (W O : Type*) [CommRing W] [CommRing O] [Algebra W O] [Algebra O V] [Algebra W V]
  [IsScalarTower W O V] [Algebra W (Ainf V p)]

/-- `θ_O : O ⊗_W W(R_V) → V`, `o ⊗ x ↦ o θ(x)`, for `θ` `W`-linear.
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
def WittVector.fontaineThetaTensor
    (h : ∀ w : W, fontaineTheta V p (algebraMap W _ w) = algebraMap W V w) :
    O ⊗[W] Ainf V p →ₐ[O] V :=
  Algebra.TensorProduct.lift (Algebra.ofId O V) { fontaineTheta V p with commutes' := h }
    fun _ _ => Commute.all _ _

/-- The PD ideal `ker θ_O + (p)` of `O ⊗_W W(R_V)` whose compatible envelope is `A_cris(V/O)`.
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
def RelativeACris.Tensor.pdIdeal
    (h : ∀ w : W, fontaineTheta V p (algebraMap W _ w) = algebraMap W V w) :
    Ideal (O ⊗[W] Ainf V p) :=
  RingHom.ker (fontaineThetaTensor V p W O h) ⊔ span {(p : O ⊗[W] Ainf V p)}

end RelativeACris

namespace CompatibleDividedPowerEnvelope.Completion

section Lift
variable {B : Type u} [CommRing B] {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I}

/-- A ring map `f` out of the compatible envelope maps `pⁿD` into `pⁿS`. Serves
`Completion.lift` (the maps `D/pⁿ → S/pⁿ`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
private theorem pow_le_comap {S : Type v} [CommRing S]
    (f : CompatibleDividedPowerEnvelope I p hpI →+* S) (n : ℕ) :
    span {(p : CompatibleDividedPowerEnvelope I p hpI)} ^ n ≤
      (span {(p : S)} ^ n).comap f :=
  map_le_iff_le_comap.mp (by rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast])

/-- The maps `D^∧ → D/pⁿ → S/pⁿ` induced by `f` are compatible in `n`. Serves `Completion.lift`
(the compatibility obligation of `IsAdicComplete.liftRingHom`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
private theorem factorPow_comp_quotientMap {S : Type v} [CommRing S]
    (f : CompatibleDividedPowerEnvelope I p hpI →+* S) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (span {(p : S)}) hle).comp
      ((Ideal.quotientMap _ f (pow_le_comap f n)).comp (AdicCompletion.evalₐ
        (span {(p : CompatibleDividedPowerEnvelope I p hpI)}) n).toRingHom) =
      (Ideal.quotientMap _ f (pow_le_comap f m)).comp (AdicCompletion.evalₐ _ m).toRingHom := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  have h := SModEq.sub_mem.mp (s.property hle)
  rw [smul_eq_mul, Ideal.mul_top] at h
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  exact pow_le_comap f m (by rw [← neg_sub]; exact neg_mem h)

end Lift

section Theta
variable (S : Type v) [CommRing S] (p : ℕ) [Fact p.Prime] [IsAdicComplete (span {(p : S)}) S]

/-- `(pⁿ/n!) aⁿ` depends only on `a p`: `pⁿ/n! ∈ pℤ_p` for `n ≥ 1`. Serves
`Completion.thetaEnvelope` (`γ_n(p) ↦ pⁿ/n!`, as `θ(p) = 1 · p`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem dpowCoeff_mul_pow_eq (n : ℕ) {a b : S} (h : a * p = b * p) :
    dpowCoeff S p n * a ^ n = dpowCoeff S p n * b ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero]
  obtain ⟨d, hd⟩ := mem_span_singleton'.1
    ((PadicInt.dividedPowers p).dpow_mem hn (mem_span_singleton_self (p : ℤ_[p])))
  obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow a b n
  have hab : (a - b) * p = 0 := by rw [sub_mul, h, sub_self]
  rw [← sub_eq_zero, ← mul_sub, he, dpowCoeff, ← hd, map_mul, map_natCast]
  calc padicIntHom S p d * p * ((a - b) * e) = padicIntHom S p d * e * ((a - b) * p) := by ring
    _ = 0 := by rw [hab, mul_zero]

/-- `γ_1(p) = p` in `S`. Serves `Completion.thetaDividedPowerEnvelope` (`θ(γ_1(x)) = θ(x)`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
private theorem dpowCoeff_one : dpowCoeff S p 1 = p := by
  rw [dpowCoeff, (PadicInt.dividedPowers p).dpow_one (mem_span_singleton_self _), map_natCast]

/-- `u_n γ_n(p) = p^(n - v_p(n!))` in `S`, `u_n = n!/p^(v_p(n!))`. Serves
`Completion.thetaEnvelope` (it kills the compatibility relations).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
private theorem natCast_mul_dpowCoeff (n : ℕ) :
    ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : S) * dpowCoeff S p n =
      (p : S) ^ (n - padicValNat p n.factorial) := by
  have hZ : ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) *
      (PadicInt.dividedPowers p).dpow n (p : ℤ_[p]) =
        (p : ℤ_[p]) ^ (n - padicValNat p n.factorial) := by
    apply Subtype.ext
    have hv : padicValNat p n.factorial ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [Nat.factorial_zero, padicValNat_one_right, le_refl]
      · exact (padicValNat_factorial_lt_of_ne_zero p hn).le
    have hmul : n.factorial / p ^ padicValNat p n.factorial * p ^ padicValNat p n.factorial =
        n.factorial := Nat.div_mul_cancel pow_padicValNat_dvd
    have hu : ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℚ_[p]) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      rintro h0
      rw [h0, zero_mul] at hmul
      exact n.factorial_ne_zero hmul.symm
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hfac : ((n.factorial : ℕ) : ℚ_[p]) =
        ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℚ_[p]) *
          (p : ℚ_[p]) ^ padicValNat p n.factorial := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hmul]
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow,
      PadicInt.coe_dpow_eq, dif_pos (mem_span_singleton_self (p : ℤ_[p])), Ring.inverse_eq_inv']
    rw [hfac, pow_sub₀ _ hp0 hv]
    field_simp
  rw [dpowCoeff, ← map_natCast (padicIntHom S p), ← map_mul, hZ, map_pow, map_natCast]

variable {S p} {B : Type u} [CommRing B] {I : Ideal B} (f : B →+* S)
  (hf : ∀ x ∈ I, f x ∈ span {(p : S)})

omit [Fact p.Prime] [IsAdicComplete (span {(p : S)}) S] in
/-- `f(x) = v p` for `v = divP f hf x`. Serves `Completion.thetaDividedPowerEnvelope` and
`Completion.thetaEnvelope`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem divP_mul (x : I) : divP f hf x * p = f x :=
  (mem_span_singleton'.1 (hf x x.2)).choose_spec

/-- `θ(γ_n(x)) = (pⁿ/n!) vⁿ` on `Γ_B(I)`. Serves `Completion.thetaDividedPowerEnvelope` and
`Completion.thetaEnvelope`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem thetaDividedPowerAlgebra_dp (n : ℕ) (x : I) :
    thetaDividedPowerAlgebra f hf (DividedPowerAlgebra.dp B n x) =
      dpowCoeff S p n * divP f hf x ^ n := by
  let _ : Algebra B S := f.toAlgebra
  rw [thetaDividedPowerAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    DividedPowerAlgebra.lift'_apply_dp]

/-- `θ` on `Γ_B(I)` restricts to `f` on `B`. Serves `Completion.thetaDividedPowerEnvelope`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem thetaDividedPowerAlgebra_algebraMap (b : B) :
    thetaDividedPowerAlgebra f hf (algebraMap B (DividedPowerAlgebra B I) b) = f b := by
  let _ : Algebra B S := f.toAlgebra
  rw [thetaDividedPowerAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

end Theta

end CompatibleDividedPowerEnvelope.Completion

section RelativeACris
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- `p ∈ ker θ_A + (p)`. Serves `RelativeACris` (and every construction on `A_cris(V/A)`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem RelativeACris.natCast_mem_pdIdeal :
    (p : A ⊗[ℤ] Ainf V p) ∈ RelativeACris.pdIdeal A V p :=
  mem_sup_right (mem_span_singleton_self _)

/-- `θ_A` maps the PD ideal `ker θ_A + (p)` into `pV`. Serves `RelativeACris.theta`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem RelativeACris.fontaineThetaBaseChange_mem_span (x : A ⊗[ℤ] Ainf V p)
    (hx : x ∈ RelativeACris.pdIdeal A V p) :
    (fontaineThetaBaseChange A V p).toRingHom x ∈ span {(p : V)} :=
  (sup_le (fun y hy => by rw [mem_comap, RingHom.mem_ker.1 hy]; exact zero_mem _)
    ((span_singleton_le_iff_mem _).2 (by
      rw [mem_comap, map_natCast]; exact mem_span_singleton_self _)) :
    RelativeACris.pdIdeal A V p ≤ (span {(p : V)}).comap (fontaineThetaBaseChange A V p)) hx

/-- `p ∈ ker θ + (p)`. Serves `RelativeACris.Witt` (and every construction on `A_cris(V)`).
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Witt.natCast_mem_pdIdeal :
    (p : Ainf V p) ∈ RelativeACris.Witt.pdIdeal V p :=
  mem_sup_right (mem_span_singleton_self _)

variable (W O : Type*) [CommRing W] [CommRing O] [Algebra W O] [Algebra O V] [Algebra W V]
  [IsScalarTower W O V] [Algebra W (Ainf V p)]

/-- `p ∈ ker θ_O + (p)`. Serves `RelativeACris.Tensor` (and every construction on `A_cris(V/O)`).
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Tensor.natCast_mem_pdIdeal
    (h : ∀ w : W, fontaineTheta V p (algebraMap W _ w) = algebraMap W V w) :
    (p : O ⊗[W] Ainf V p) ∈ RelativeACris.Tensor.pdIdeal V p W O h :=
  mem_sup_right (mem_span_singleton_self _)

end RelativeACris

namespace CompatibleDividedPowerEnvelope.Completion

section Lift
variable {B : Type u} [CommRing B] {I : Ideal B} {p : ℕ} {hpI : (p : B) ∈ I}

/-- The ring map `D^∧ → S` to a `p`-adically complete ring `S` extending `f : D → S` on the
compatible envelope `D` (the completion step of `θ`).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def lift (S : Type v) [CommRing S] [IsAdicComplete (span {(p : S)}) S]
    (f : CompatibleDividedPowerEnvelope I p hpI →+* S) : Completion I p hpI →+* S :=
  IsAdicComplete.liftRingHom (R := Completion I p hpI) (span {(p : S)})
    (fun n => (Ideal.quotientMap _ f (pow_le_comap f n)).comp (AdicCompletion.evalₐ _ n).toRingHom)
    (factorPow_comp_quotientMap f)

end Lift

section Theta
variable {S : Type v} [CommRing S] {p : ℕ} [Fact p.Prime] [IsAdicComplete (span {(p : S)}) S]
  {B : Type u} [CommRing B] {I : Ideal B} (f : B →+* S) (hf : ∀ x ∈ I, f x ∈ span {(p : S)})

/-- The envelope step of `θ`: `D_B(I) = Γ_B(I)/(γ_1(x) - x) → S`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def thetaDividedPowerEnvelope : DividedPowerEnvelope I →+* S :=
  Ideal.Quotient.lift _ (thetaDividedPowerAlgebra f hf) fun a ha => by
    refine (span_le (I := RingHom.ker _).mpr ?_) ha
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, thetaDividedPowerAlgebra_dp,
      thetaDividedPowerAlgebra_algebraMap, pow_one, dpowCoeff_one, mul_comm, divP_mul]

/-- The compatible-quotient step of `θ`: `D_B(I)/(u_n γ_n(p) - p^(n - v_p(n!))) → S`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def thetaEnvelope (hpI : (p : B) ∈ I) : CompatibleDividedPowerEnvelope I p hpI →+* S :=
  Ideal.Quotient.lift _ ((thetaDividedPowerEnvelope f hf).comp (Ideal.Quotient.mk _))
    fun a ha => by
      have hmk (b : DividedPowerAlgebra B I) : thetaDividedPowerEnvelope f hf
          (Ideal.Quotient.mk _ b) = thetaDividedPowerAlgebra f hf b :=
        Ideal.Quotient.lift_mk _ _ _
      rw [mem_comap] at ha
      rw [RingHom.comp_apply]
      refine RingHom.mem_ker.1 ((span_le (I := RingHom.ker _)).mpr ?_ ha)
      rintro _ ⟨n, rfl⟩
      have hv : divP f hf ⟨p, hpI⟩ * p = 1 * p := by rw [divP_mul, one_mul, map_natCast]
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_natCast, map_pow, map_natCast,
        DividedPowerEnvelope.dpow, hmk, thetaDividedPowerAlgebra_dp,
        dpowCoeff_mul_pow_eq S p n hv, one_pow, mul_one, natCast_mul_dpowCoeff, sub_self]

/-- `θ : D^∧ → S` on the completed compatible envelope of `I ∋ p`, for `f : B → S` with
`f(I) ⊆ pS` and `S` `p`-adically complete: `γ_n(x) ↦ (pⁿ/n!) vⁿ` where `f(x) = v p`, extended
`p`-adically.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def theta (hpI : (p : B) ∈ I) : Completion I p hpI →+* S :=
  Completion.lift S (thetaEnvelope f hf hpI)

end Theta

end CompatibleDividedPowerEnvelope.Completion

section RelativeACris
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- Fontaine's `A_cris(V/A)`: the `p`-adic completion of the envelope of `ker θ_A`,
`θ_A : A ⊗_ℤ W(R_V) → V`, compatible with the divided powers of `p`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
abbrev RelativeACris : Type (max u v) :=
  CompatibleDividedPowerEnvelope.Completion (RelativeACris.pdIdeal A V p) p
    (RelativeACris.natCast_mem_pdIdeal A V p)

/-- The laws of `θ : A_cris(V/A) → V`: it extends `θ_A` and kills `γ_n(x)`, `x ∈ ker θ_A`, `n ≥ 1`.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def RelativeACris.IsTheta (θ : RelativeACris A V p →+* V) : Prop :=
  (∀ x : A ⊗[ℤ] Ainf V p,
    θ (algebraMap (A ⊗[ℤ] Ainf V p) (RelativeACris A V p) x) = fontaineThetaBaseChange A V p x) ∧
  ∀ (x : A ⊗[ℤ] Ainf V p) (hx : x ∈ RingHom.ker (fontaineThetaBaseChange A V p)) (n : ℕ),
    n ≠ 0 → θ (CompatibleDividedPowerEnvelope.Completion.dpow (I := RelativeACris.pdIdeal A V p)
      (p := p) (hpI := RelativeACris.natCast_mem_pdIdeal A V p) n ⟨x, mem_sup_left hx⟩) = 0

/-- The ring maps `θ : A_cris(V/A) → V` with the laws `RelativeACris.IsTheta`;
`RelativeACris.theta` is one.
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
abbrev RelativeACris.Theta : Type (max u v) :=
  {θ : RelativeACris A V p →+* V // RelativeACris.IsTheta A V p θ}

/-- `θ : A_cris(V/A) → V`, built in stages (`Γ`, envelope, compatible quotient, completion):
`γ_n(x) ↦ (pⁿ/n!) vⁿ` where `θ_A(x) = v p`, then the `p`-adic extension (`V` is `p`-adically
complete).
See more: fontaine-corps-periodes, 2.2.2 (proof of Théorème 2.2.1).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def RelativeACris.theta : RelativeACris A V p →+* V :=
  CompatibleDividedPowerEnvelope.Completion.theta (fontaineThetaBaseChange A V p).toRingHom
    (RelativeACris.fontaineThetaBaseChange_mem_span A V p)
    (RelativeACris.natCast_mem_pdIdeal A V p)

/-- `A_cris(V) = A_cris(V/W)`, by 2.2.3 c) the completed envelope of `ker θ ⊆ W(R_V)`.
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
abbrev RelativeACris.Witt : Type v :=
  CompatibleDividedPowerEnvelope.Completion (RelativeACris.Witt.pdIdeal V p) p
    (RelativeACris.Witt.natCast_mem_pdIdeal V p)

variable (W O : Type*) [CommRing W] [CommRing O] [Algebra W O] [Algebra O V] [Algebra W V]
  [IsScalarTower W O V] [Algebra W (Ainf V p)]

/-- `A_cris(V/O)` (`O = O_K`): the completed compatible envelope of `ker θ_O ⊆ O ⊗_W W(R_V)`,
through the named PD ideal `RelativeACris.Tensor.pdIdeal`.
See more: fontaine-corps-periodes, 2.2.3 c).
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
abbrev RelativeACris.Tensor (h : ∀ w : W, fontaineTheta V p (algebraMap W _ w) = algebraMap W V w) :
    Type _ :=
  CompatibleDividedPowerEnvelope.Completion (RelativeACris.Tensor.pdIdeal V p W O h) p
    (RelativeACris.Tensor.natCast_mem_pdIdeal V p W O h)

/-- The Frobenius `φ` of `A_cris(V)`, from the Witt vector Frobenius, which preserves `ker θ + (p)`
when `θ` is onto (Fontaine's hypothesis on `V`) and fixes `p`.
See more: fontaine-corps-periodes, 2.2.3 d).
Catalogue: nt-con-frobenius-on-a-cris. -/
def RelativeACris.Witt.frobenius (hθ : Function.Surjective (fontaineTheta V p)) :
    RelativeACris.Witt V p →+* RelativeACris.Witt V p :=
  have hle : RelativeACris.Witt.pdIdeal V p ≤ (span {(p : V)}).comap (fontaineTheta V p) :=
    sup_le (fun y hy => by rw [mem_comap, RingHom.mem_ker.1 hy]; exact zero_mem _)
      ((span_singleton_le_iff_mem _).2 (by
        rw [mem_comap, map_natCast]; exact mem_span_singleton_self _))
  AdicCompletion.mapRingHom _ (CompatibleDividedPowerEnvelope.map
    (I := RelativeACris.Witt.pdIdeal V p) (p := p)
    (hpI := RelativeACris.Witt.natCast_mem_pdIdeal V p) WittVector.frobenius fun x hx => by
      have h1 : fontaineTheta V p x ∈ span {(p : V)} := hle hx
      have h := mk_fontaineTheta (WittVector.frobenius x)
      rw [coeff_frobenius_charP, map_pow, ← mk_fontaineTheta, Quotient.eq_zero_iff_mem.2 h1,
        zero_pow (Fact.out : p.Prime).ne_zero, Quotient.eq_zero_iff_mem,
        mem_span_singleton'] at h
      obtain ⟨v, hv⟩ := h
      obtain ⟨w, rfl⟩ := hθ v
      rw [← sub_add_cancel (WittVector.frobenius x) (p * w)]
      exact add_mem (mem_sup_left (RingHom.mem_ker.2 (by
        rw [map_sub, map_mul, map_natCast, ← hv, mul_comm, sub_self])))
        (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))) <| by
    rw [Ideal.map_span, Set.image_singleton]
    exact le_of_eq (congrArg (fun y => Ideal.span {y})
      (map_natCast (CompatibleDividedPowerEnvelope.map _ _) p))

end RelativeACris

section OneVariable
variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

local notation "𝒟X" => DividedPowerEnvelope (span {(Polynomial.X : Polynomial (WittVector p k))})

/-- `W{⟨X⟩}`: the `p`-adic completion of the divided power envelope of the ideal `(X) ⊆ W[X]`,
`W = W(k)`; its elements are `Σ a_m γ_m(X)`, `a_m → 0`.
See more: fontaine-corps-periodes, §5.2.2.
Catalogue: nt-def-divided-power-envelope. -/
abbrev WittVector.DividedPowerPolynomial : Type u := AdicCompletion (span {(p : 𝒟X)}) 𝒟X

/-- The divided power `γ_m(X) ∈ W{⟨X⟩}`.
See more: fontaine-corps-periodes, §5.2.2.
Catalogue: nt-def-divided-power-envelope. -/
def WittVector.DividedPowerPolynomial.gamma (m : ℕ) : WittVector.DividedPowerPolynomial p k :=
  algebraMap 𝒟X _ (DividedPowerEnvelope.dpow m ⟨Polynomial.X, mem_span_singleton_self _⟩)

end OneVariable

/-- `ν : W(R) → W(k)`, the Witt functor applied to the residue map `R → k` of a local ring `R`.
See more: fontaine-corps-periodes, §5.3.3.
Catalogue: nt-con-the-homomorphism-w-r-w-k-induced-by-the-residue-field-projec. -/
def WittVector.residueMap (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] :
    WittVector p R →+* WittVector p (IsLocalRing.ResidueField R) :=
  WittVector.map (IsLocalRing.residue R)

section ACris
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- `I^[r]A = {a ∈ A | φⁿ(a) ∈ Fil^r A_cris for every n ≥ 0}`, for a subring `A ⊆ A_cris` and the
Frobenius `φ` of `A_cris`. The source takes `A` stable by `φ`; any subring is allowed here. The
steps `I^[r+]A` that Fontaine puts between `I^[r]A` and `I^[r+1]A` are left out.
See more: fontaine-ouyang, §6.2.1, p. 123, prose.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
def ACrys.filBar (φ : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p)) (r : ℕ) : Ideal A :=
  (ComplementaryLemmas.frobeniusCore φ (ACrys.fil O p r)).comap A.subtype

/-- Fontaine's `λ : R^× → B⁺_cris`, `λ(x) = log[x σ(x̄)⁻¹]` with `σ : k^× → R^×` a section of the
residue map (`(σ a)‾ = a`, bundled; the source's inclusion `k^× ⊂ R^×`), so `λ = log[·]` on
`U_R^+` and `λ = 0` on `k^×`.
See more: fontaine-corps-periodes, n° 3.1.3.
Catalogue: nt-con-the-homomorphism-r-b-cris. -/
def PreTilt.fontaineLambda [IsLocalRing (PreTilt O p)]
    (σ : {σ : (IsLocalRing.ResidueField (PreTilt O p))ˣ →* (PreTilt O p)ˣ //
      ∀ a, Units.map (IsLocalRing.residue (PreTilt O p)).toMonoidHom (σ a) = a})
    (x : (PreTilt O p)ˣ) : ACrysRat O p :=
  PreTilt.fontaineLog O p
    ↑(x * (σ.1 (Units.map (IsLocalRing.residue (PreTilt O p)).toMonoidHom x))⁻¹)

end ACris

end
