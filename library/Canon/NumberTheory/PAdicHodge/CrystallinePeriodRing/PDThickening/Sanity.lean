import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Acris.Sanity
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening
import Mathlib.RingTheory.DividedPowers.Padic

universe u v w

open Ideal WittVector CategoryTheory
open scoped TensorProduct Nat

noncomputable section

/-- Transporting divided powers along an equality of ideals keeps `dpow`. -/
theorem DividedPowers.cast_apply {A : Type u} [CommRing A] {I J : Ideal A} (h : I = J)
    (γ : DividedPowers I) (m : ℕ) (x : A) :
    (cast (congrArg (fun K => DividedPowers K) h) γ) m x = γ m x := by
  subst h; rfl

section PDThickening
variable {A : Type u} [CommRing A] (π : A) (γπ : DividedPowers (span {π}))

/-- `γπ` on `ker (A → A/(π)) = (π)`. -/
def quotientDividedPowers : DividedPowers (RingHom.ker (Ideal.Quotient.mkₐ A (span {π}))) :=
  cast (congrArg (fun K => DividedPowers K)
    (Ideal.Quotient.mkₐ_ker (R₁ := A) (span {π}) :
      RingHom.ker (Ideal.Quotient.mkₐ A (span {π})) = span {π}).symm) γπ

/-- `quotientDividedPowers` computes as `γπ`. -/
theorem quotientDividedPowers_apply (m : ℕ) (x : A) : quotientDividedPowers π γπ m x = γπ m x :=
  DividedPowers.cast_apply (Ideal.Quotient.mkₐ_ker (R₁ := A) (span {π})).symm γπ m x

/-- `A → A/(π)`, with the divided powers `γπ` of `(π)` on its kernel, is a `π`-adic
`A`-pd-thickening of `A/(π)`.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem isPDThickening_quotient :
    (Ideal.Quotient.mkₐ A (span {π})).IsPDThickening π γπ (quotientDividedPowers π γπ) := by
  refine ⟨Ideal.Quotient.mkₐ_surjective (R₁ := A) _, fun a m _ => ?_⟩
  rw [quotientDividedPowers_apply, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply]
  exact γπ.dpow_mul (mem_span_singleton_self π)

/-- `ℤ → ℚ` is not a pd-thickening of `ℚ`, whatever the divided powers: `θ` is not onto.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem not_isPDThickening_intCast (γ₀ : DividedPowers (span {(0 : ℤ)}))
    (γ : DividedPowers (RingHom.ker (Algebra.ofId ℤ ℚ))) :
    ¬ (Algebra.ofId ℤ ℚ).IsPDThickening 0 γ₀ γ := by
  rintro ⟨hs, -⟩
  obtain ⟨n, hn⟩ := hs (1 / 2)
  rw [Algebra.ofId_apply, algebraMap_int_eq, eq_intCast] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn]; norm_num
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- If `π` is a unit and `V ≠ 0` there is no formal `π`-adic pd-thickening of `V`: `D ≠ 0` is
not `π`-adically separated.
Catalogue: nt-def-formal-divided-power-thickening. -/
theorem not_isFormalPDThickening_of_isUnit {D V : Type u} [CommRing D] [CommRing V]
    [Nontrivial V] [Algebra A D] [Algebra A V] (hπ : IsUnit π) (θ : D →ₐ[A] V)
    (γ : DividedPowers (RingHom.ker θ)) : ¬ θ.IsFormalPDThickening π γπ γ := by
  rintro ⟨-, hc⟩
  have htop : (span {π}).map (algebraMap A D) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact hπ.map _
  rw [htop] at hc
  have h1 : (1 : D) = 0 := hc.toIsHausdorff.haus 1 fun n => by
    rw [Ideal.top_pow, Submodule.top_smul]; exact SModEq.top
  have h2 := congrArg θ h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- For `A` `π`-adically complete, `A → A/(π)` is a formal `π`-adic pd-thickening.
Catalogue: nt-def-formal-divided-power-thickening. -/
theorem isFormalPDThickening_quotient [IsAdicComplete (span {π}) A] :
    (Ideal.Quotient.mkₐ A (span {π})).IsFormalPDThickening π γπ (quotientDividedPowers π γπ) := by
  refine ⟨isPDThickening_quotient π γπ, ?_⟩
  rw [Algebra.algebraMap_self, Ideal.map_id]
  infer_instance

end PDThickening

/-- The `2`-adic `ℤ₂`-pd-thickening `(ℤ₂, ℤ₂ → ℤ₂/(2), γ)` of `𝔽₂ = ℤ₂/(2)`, with `γ` the
divided powers `γ_n(x) = xⁿ/n!` of `(2) ⊆ ℤ₂` (Mathlib's `PadicInt.dividedPowers`) on
`ker θ = (2)`: Fontaine 2.1.2 with `A = D = W(𝔽₂)`, `π = 2`, `V = 𝔽₂`.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
def Algebra.PDThickening.padicIntTwo :
    Algebra.PDThickening.{0, 0, 0} ℤ_[2] (ℤ_[2] ⧸ span {((2 : ℕ) : ℤ_[2])}) ((2 : ℕ) : ℤ_[2])
      (PadicInt.dividedPowers 2) where
  carrier := ℤ_[2]
  θ := Ideal.Quotient.mkₐ ℤ_[2] (span {((2 : ℕ) : ℤ_[2])})
  dpow := quotientDividedPowers _ (PadicInt.dividedPowers 2)
  isPDThickening := isPDThickening_quotient _ (PadicInt.dividedPowers 2)

/-- The `2`-adic pd-thickening is nondegenerate: `θ(1) ≠ 0`, i.e. `V = ℤ₂/(2) ≠ 0`.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem Algebra.PDThickening.padicIntTwo_theta_one_ne_zero :
    Algebra.PDThickening.padicIntTwo.θ 1 ≠ 0 := by
  change Ideal.Quotient.mk _ (1 : ℤ_[2]) ≠ 0
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top]
  intro h
  have h1 := PadicInt.isUnit_iff.1 h
  rw [PadicInt.norm_p] at h1
  norm_num at h1

namespace Algebra.PDThickening
variable {A : Type u} {V : Type v} [CommRing A] [CommRing V] [Algebra A V] {π : A}
  {γπ : DividedPowers (span {π})}

/-- `D` is universal if and only if it is an initial object in the category of
pd-thickenings.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem isUniversal_iff_isInitial (D : Algebra.PDThickening.{u, v, w} A V π γπ) :
    D.IsUniversal ↔ Nonempty (Limits.IsInitial D) :=
  ⟨fun h => ⟨@Limits.IsInitial.ofUnique _ _ D fun E => (h E).some⟩,
    fun ⟨h⟩ E => ⟨⟨⟨h.to E⟩, fun _ => h.hom_ext _ _⟩⟩⟩

/-- Two universal pd-thickenings are isomorphic.
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem IsUniversal.nonempty_iso {D E : Algebra.PDThickening.{u, v, w} A V π γπ}
    (hD : D.IsUniversal) (hE : E.IsUniversal) : Nonempty (D ≅ E) := by
  obtain ⟨h⟩ := (isUniversal_iff_isInitial D).1 hD
  obtain ⟨h'⟩ := (isUniversal_iff_isInitial E).1 hE
  exact ⟨h.uniqueUpToIso h'⟩

/-- A universal pd-thickening that is formal is universal among formal ones.
Catalogue: nt-def-formal-divided-power-thickening. -/
theorem IsUniversal.isUniversalFormal {D : Algebra.PDThickening.{u, v, w} A V π γπ}
    (hD : D.IsUniversal) (hf : D.θ.IsFormalPDThickening π γπ D.dpow) : D.IsUniversalFormal :=
  ⟨hf, fun E _ => hD E⟩

/-- Two universal formal pd-thickenings are isomorphic.
Catalogue: nt-def-formal-divided-power-thickening. -/
theorem IsUniversalFormal.nonempty_iso {D E : Algebra.PDThickening.{u, v, w} A V π γπ}
    (hD : D.IsUniversalFormal) (hE : E.IsUniversalFormal) : Nonempty (D ≅ E) := by
  obtain ⟨f⟩ := hD.2 E hE.1
  obtain ⟨g⟩ := hE.2 D hD.1
  obtain ⟨e⟩ := hD.2 D hD.1
  obtain ⟨e'⟩ := hE.2 E hE.1
  exact ⟨⟨f.default, g.default, @Subsingleton.elim _ (@Unique.instSubsingleton _ e) _ _,
    @Subsingleton.elim _ (@Unique.instSubsingleton _ e') _ _⟩⟩

/-- Morphisms out of a universal formal pd-thickening into a formal one are unique.
Catalogue: nt-def-formal-divided-power-thickening. -/
theorem IsUniversalFormal.hom_ext {D E : Algebra.PDThickening.{u, v, w} A V π γπ}
    (hD : D.IsUniversalFormal) (hE : E.θ.IsFormalPDThickening π γπ E.dpow) (f g : D ⟶ E) :
    f = g := by
  obtain ⟨h⟩ := hD.2 E hE
  exact @Subsingleton.elim _ (@Unique.instSubsingleton _ h) _ _

end Algebra.PDThickening

section Envelope
variable {B : Type u} [CommRing B] (I : Ideal B) (q : ℕ) (hpI : (q : B) ∈ I)

/-- In the completed compatible envelope (`A_cris(V/A)` for `I = ker θ_A + (p)`) the divided powers
of `q ∈ I` are the canonical ones: `u_n γ_n(q) = q^{n - v_q(n!)}`, i.e. `γ_n(q) = qⁿ/n!`.
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem CompatibleDividedPowerEnvelope.Completion.natCast_mul_dpow_self (n : ℕ) :
    ((n ! / q ^ padicValNat q n ! : ℕ) : Completion I q hpI) *
      Completion.dpow (I := I) (p := q) (hpI := hpI) n ⟨(q : B), hpI⟩ =
      (q : Completion I q hpI) ^ (n - padicValNat q n !) := by
  have h0 : (Ideal.Quotient.mk _ (((n ! / q ^ padicValNat q n ! : ℕ) : DividedPowerAlgebra B I) *
      DividedPowerAlgebra.dp B n ⟨q, hpI⟩ - (q : DividedPowerAlgebra B I) ^
        (n - padicValNat q n !)) : CompatibleDividedPowerEnvelope I q hpI) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    simp only [map_sub, map_mul, map_natCast, map_pow]
    exact Ideal.subset_span ⟨n, rfl⟩
  rw [map_sub, map_mul, map_natCast, map_pow, map_natCast, sub_eq_zero] at h0
  have h1 : ((n ! / q ^ padicValNat q n ! : ℕ) : CompatibleDividedPowerEnvelope I q hpI) *
      CompatibleDividedPowerEnvelope.dpow n ⟨(q : B), hpI⟩ =
        (q : CompatibleDividedPowerEnvelope I q hpI) ^ (n - padicValNat q n !) := h0
  rw [Completion.dpow, ← map_natCast (algebraMap (CompatibleDividedPowerEnvelope I q hpI)
    (Completion I q hpI)) (n ! / q ^ padicValNat q n !), ← map_mul, h1, map_pow, map_natCast]

/-- In the completed compatible envelope, `n! γ_n(x) = xⁿ` for `x ∈ I`: `I` lies in the PD ideal.
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem CompatibleDividedPowerEnvelope.Completion.factorial_mul_dpow (n : ℕ) (x : I) :
    (n ! : Completion I q hpI) * Completion.dpow (I := I) (p := q) (hpI := hpI) n x =
      algebraMap B (Completion I q hpI) (x : B) ^ n := by
  have hD : (Ideal.Quotient.mk _ (DividedPowerAlgebra.dp B 1 x - algebraMap B _ (x : B)) :
      DividedPowerEnvelope I) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, rfl⟩)
  have h1 : (CompatibleDividedPowerEnvelope.dpow 1 x : CompatibleDividedPowerEnvelope I q hpI) =
      algebraMap B _ (x : B) := by
    rw [CompatibleDividedPowerEnvelope.dpow, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq,
      Ideal.mem_comap, hD]
    exact zero_mem _
  have h2 : ((n ! : ℕ) : CompatibleDividedPowerEnvelope I q hpI) *
      CompatibleDividedPowerEnvelope.dpow n x = (CompatibleDividedPowerEnvelope.dpow 1 x) ^ n := by
    rw [CompatibleDividedPowerEnvelope.dpow, CompatibleDividedPowerEnvelope.dpow, ← map_pow,
      ← DividedPowerAlgebra.natFactorial_mul_dp_eq, map_mul, map_natCast]
  rw [h1] at h2
  have hsc : algebraMap (CompatibleDividedPowerEnvelope I q hpI) (Completion I q hpI)
      (algebraMap B _ (x : B)) = algebraMap B (Completion I q hpI) (x : B) := rfl
  rw [Completion.dpow, ← hsc, ← map_natCast (algebraMap (CompatibleDividedPowerEnvelope I q hpI)
    (Completion I q hpI)) (n !), ← map_mul, ← map_pow, h2]

/-- The envelope map induced by `f` restricts to `f` on `B`. -/
theorem CompatibleDividedPowerEnvelope.map_algebraMap' (f : B →+* B) (hf : ∀ x ∈ I, f x ∈ I)
    (b : B) : CompatibleDividedPowerEnvelope.map (hpI := hpI) f hf (algebraMap B _ b) =
      algebraMap B _ (f b) := by
  have hD : DividedPowerEnvelope.map f hf (algebraMap B (DividedPowerEnvelope I) b) =
      algebraMap B _ (f b) := by
    rw [DividedPowerEnvelope.map, ← Ideal.Quotient.mk_algebraMap]
    erw [Ideal.Quotient.lift_mk]
    exact @AlgHom.commutes B (DividedPowerAlgebra B I) (DividedPowerEnvelope I) _ _ _ _
      ((algebraMap B (DividedPowerEnvelope I)).comp f).toAlgebra _ b
  rw [← Ideal.Quotient.mk_algebraMap]
  simp only [CompatibleDividedPowerEnvelope.map, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  rw [Ideal.Quotient.mk_algebraMap, hD]
  rfl

/-- `mapRingHom f` restricts to `f`. -/
theorem AdicCompletion.mapRingHom_of {D : Type u} [CommRing D] (J : Ideal D) (f : D →+* D)
    (hf : J.map f ≤ J) (x : D) :
    AdicCompletion.mapRingHom J f hf (AdicCompletion.of J D x) = AdicCompletion.of J D (f x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  dsimp only [AdicCompletion.mapRingHom]
  rw [AdicCompletion.evalₐ_liftRingHom]
  · simp [AdicCompletion.evalₐ_of]
  · intro m k hle
    ext y
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective J D y
    have h := SModEq.sub_mem.mp (s.property hle)
    rw [smul_eq_mul, Ideal.mul_top] at h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf m)
      (by rw [← neg_sub]; exact neg_mem h)

end Envelope

namespace CompatibleDividedPowerEnvelope

section Map
variable {B : Type u} [CommRing B] {I : Ideal B} {q : ℕ} {hpI : (q : B) ∈ I}

/-- The envelope map induced by `f` sends `γ_n(x)` to `γ_n(f x)`. -/
theorem map_dpow' (f : B →+* B) (hf : ∀ x ∈ I, f x ∈ I) (n : ℕ) (x : I) :
    CompatibleDividedPowerEnvelope.map (hpI := hpI) f hf (CompatibleDividedPowerEnvelope.dpow n x) =
      CompatibleDividedPowerEnvelope.dpow n ⟨f x, hf x x.2⟩ := by
  have hD : DividedPowerEnvelope.map f hf
      (Ideal.Quotient.mk _ (DividedPowerAlgebra.dp B n x) : DividedPowerEnvelope I) =
        Ideal.Quotient.mk _ (DividedPowerAlgebra.dp B n ⟨f x, hf _ x.2⟩) := by
    rw [DividedPowerEnvelope.map]
    erw [Ideal.Quotient.lift_mk]
    exact @DividedPowerAlgebra.lift'_apply_dp _ _ _ _ _ _ _
      ((algebraMap B (DividedPowerEnvelope I)).comp f).toAlgebra _ _ _ _ _ n x
  rw [CompatibleDividedPowerEnvelope.dpow, CompatibleDividedPowerEnvelope.map,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply, hD, Ideal.Quotient.factor_mk]
  rfl

/-- The completion map is `AdicCompletion.of`. -/
theorem Completion.algebraMap_eq_of (y : CompatibleDividedPowerEnvelope I q hpI) :
    algebraMap (CompatibleDividedPowerEnvelope I q hpI) (Completion I q hpI) y =
      AdicCompletion.of _ _ y := by
  rw [← Algebra.algebraMap_self_apply (R := CompatibleDividedPowerEnvelope I q hpI) y]
  exact AdicCompletion.algebraMap_apply _ _

/-- The completed envelope map sends `γ_n(x)` to `γ_n(f x)`. -/
theorem Completion.mapRingHom_dpow (f : B →+* B) (hf : ∀ x ∈ I, f x ∈ I) (h) (n : ℕ) (x : I) :
    AdicCompletion.mapRingHom (span {(q : CompatibleDividedPowerEnvelope I q hpI)})
      (CompatibleDividedPowerEnvelope.map f hf) h (Completion.dpow n x) =
      Completion.dpow n ⟨f x, hf x x.2⟩ := by
  rw [Completion.dpow, Completion.dpow, Completion.algebraMap_eq_of,
    Completion.algebraMap_eq_of, AdicCompletion.mapRingHom_of, map_dpow']

/-- `lift S f` extends `f`. -/
theorem Completion.lift_algebraMap (S : Type v) [CommRing S] [IsAdicComplete (span {(q : S)}) S]
    (f : CompatibleDividedPowerEnvelope I q hpI →+* S)
    (y : CompatibleDividedPowerEnvelope I q hpI) :
    Completion.lift S f (algebraMap _ (Completion I q hpI) y) = f y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := span {(q : S)}) _ fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub, sub_eq_zero, Completion.algebraMap_eq_of, Completion.lift,
    IsAdicComplete.mk_liftRingHom]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

variable {S : Type v} [CommRing S] [Fact q.Prime] [IsAdicComplete (span {(q : S)}) S]
  (f : B →+* S) (hf : ∀ x ∈ I, f x ∈ span {(q : S)})

/-- `θ` restricts to `f` on `B`. -/
theorem Completion.theta_algebraMap (b : B) :
    Completion.theta f hf hpI (algebraMap B (Completion I q hpI) b) = f b := by
  have hmk (a : DividedPowerAlgebra B I) : Completion.thetaDividedPowerEnvelope f hf
      (Ideal.Quotient.mk _ a) = Completion.thetaDividedPowerAlgebra f hf a :=
    Ideal.Quotient.lift_mk _ _ _
  rw [Completion.theta, IsScalarTower.algebraMap_apply B (CompatibleDividedPowerEnvelope I q hpI),
    Completion.lift_algebraMap, ← Ideal.Quotient.mk_algebraMap, Completion.thetaEnvelope,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, hmk,
    Completion.thetaDividedPowerAlgebra_algebraMap]

/-- `θ(γ_n(x)) = (qⁿ/n!) vⁿ` where `f(x) = v q`. -/
theorem Completion.theta_dpow (n : ℕ) (x : I) :
    Completion.theta f hf hpI (Completion.dpow n x) =
      Completion.dpowCoeff S q n * Completion.divP f hf x ^ n := by
  have hmk (a : DividedPowerAlgebra B I) : Completion.thetaDividedPowerEnvelope f hf
      (Ideal.Quotient.mk _ a) = Completion.thetaDividedPowerAlgebra f hf a :=
    Ideal.Quotient.lift_mk _ _ _
  rw [Completion.theta, Completion.dpow, Completion.lift_algebraMap,
    CompatibleDividedPowerEnvelope.dpow, Completion.thetaEnvelope, Ideal.Quotient.lift_mk,
    RingHom.comp_apply, hmk, Completion.thetaDividedPowerAlgebra_dp]

end Map

end CompatibleDividedPowerEnvelope

section RelativeACris
variable (A : Type u) (V : Type v) [CommRing A] [CommRing V] [Algebra A V] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : V)] [IsAdicComplete (span {(p : V)}) V]

/-- Any `θ : A_cris(V/A) → V` with Fontaine's laws is onto when `θ_A` is (it extends `θ_A`).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem RelativeACris.Theta.surjective (θ : RelativeACris.Theta A V p)
    (h : Function.Surjective (fontaineThetaBaseChange A V p)) : Function.Surjective θ.1 :=
  fun v => by
    obtain ⟨x, rfl⟩ := h v
    exact ⟨_, θ.2.1 x⟩

open CompatibleDividedPowerEnvelope.Completion in
/-- The constructed `θ : A_cris(V/A) → V` has Fontaine's laws: it extends `θ_A`, and it kills
`γ_n(x)` for `x ∈ ker θ_A`, `n ≥ 1` (there `θ_A(x) = 0 · p`, so `θ(γ_n(x)) = (pⁿ/n!) 0ⁿ`).
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
theorem RelativeACris.isTheta_theta :
    RelativeACris.IsTheta A V p (RelativeACris.theta A V p) := by
  refine ⟨fun x => theta_algebraMap _ _ x, fun x hx n hn => ?_⟩
  rw [RelativeACris.theta, theta_dpow]
  have h : divP _ (RelativeACris.fontaineThetaBaseChange_mem_span A V p) ⟨x, mem_sup_left hx⟩ *
      p = 0 * p := by
    rw [divP_mul, zero_mul]; exact hx
  rw [dpowCoeff_mul_pow_eq V p n h, zero_pow hn, mul_zero]

/-- `θ` with its laws: an element of `RelativeACris.Theta`, which is therefore inhabited.
Catalogue: nt-con-fontaine-s-crystalline-period-ring-a-cris-v-a. -/
def RelativeACris.Theta.canonical : RelativeACris.Theta A V p :=
  ⟨RelativeACris.theta A V p, RelativeACris.isTheta_theta A V p⟩

/-- `φ` restricts to the Witt vector Frobenius on `W(R_V)`: `φ(x) = F(x)`.
Catalogue: nt-con-frobenius-on-a-cris. -/
theorem RelativeACris.Witt.frobenius_algebraMap (hθ : Function.Surjective (fontaineTheta V p))
    (x : Ainf V p) :
    RelativeACris.Witt.frobenius V p hθ (algebraMap (Ainf V p) (RelativeACris.Witt V p) x) =
      algebraMap (Ainf V p) (RelativeACris.Witt V p) (WittVector.frobenius x) := by
  unfold RelativeACris.Witt.frobenius
  exact (AdicCompletion.mapRingHom_of _ _ _ _).trans (congrArg (AdicCompletion.of _ _)
    (CompatibleDividedPowerEnvelope.map_algebraMap' _ _ _ _ _ _))

/-- `φ(p) = p` in `A_cris(V)`.
Catalogue: nt-con-frobenius-on-a-cris. -/
theorem RelativeACris.Witt.frobenius_natCast (hθ : Function.Surjective (fontaineTheta V p)) :
    RelativeACris.Witt.frobenius V p hθ (p : RelativeACris.Witt V p) = p :=
  map_natCast _ p

/-- `φ` commutes with the divided powers: `φ(γ_n(x)) = γ_n(F x)` for `x ∈ ker θ + (p)`.
Catalogue: nt-con-frobenius-on-a-cris. -/
theorem RelativeACris.Witt.frobenius_dpow (hθ : Function.Surjective (fontaineTheta V p)) (n : ℕ)
    (x : RelativeACris.Witt.pdIdeal V p)
    (hx : WittVector.frobenius (x : Ainf V p) ∈ RelativeACris.Witt.pdIdeal V p) :
    RelativeACris.Witt.frobenius V p hθ
        (CompatibleDividedPowerEnvelope.Completion.dpow n x : RelativeACris.Witt V p) =
      CompatibleDividedPowerEnvelope.Completion.dpow n
        ⟨WittVector.frobenius (x : Ainf V p), hx⟩ := by
  unfold RelativeACris.Witt.frobenius
  exact CompatibleDividedPowerEnvelope.Completion.mapRingHom_dpow _ _ _ n x

/-- `φ` fixes the divided powers of `p`: `φ(γ_n(p)) = γ_n(p)` in `A_cris(V)`.
Catalogue: nt-con-frobenius-on-a-cris. -/
theorem RelativeACris.Witt.frobenius_dpow_natCast
    (hθ : Function.Surjective (fontaineTheta V p)) (n : ℕ) :
    RelativeACris.Witt.frobenius V p hθ (CompatibleDividedPowerEnvelope.Completion.dpow n
        ⟨(p : Ainf V p), RelativeACris.Witt.natCast_mem_pdIdeal V p⟩ : RelativeACris.Witt V p) =
      CompatibleDividedPowerEnvelope.Completion.dpow n
        ⟨(p : Ainf V p), RelativeACris.Witt.natCast_mem_pdIdeal V p⟩ := by
  have hF : WittVector.frobenius (p : Ainf V p) ∈ RelativeACris.Witt.pdIdeal V p := by
    rw [map_natCast]; exact RelativeACris.Witt.natCast_mem_pdIdeal V p
  refine (RelativeACris.Witt.frobenius_dpow V p hθ n
    ⟨(p : Ainf V p), RelativeACris.Witt.natCast_mem_pdIdeal V p⟩ hF).trans ?_
  exact congrArg (CompatibleDividedPowerEnvelope.Completion.dpow
    (I := RelativeACris.Witt.pdIdeal V p) (p := p)
    (hpI := RelativeACris.Witt.natCast_mem_pdIdeal V p) n)
    (Subtype.ext (map_natCast WittVector.frobenius p))

/-- In `A_cris(V)`, `n! γ_n(x) = xⁿ` for `x ∈ ker θ`: `ker θ` lies in the PD ideal `ker θ + (p)`
of `RelativeACris.Witt`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Witt.factorial_mul_dpow (n : ℕ) (x : Ainf V p)
    (hx : x ∈ RingHom.ker (fontaineTheta V p)) :
    ((n ! : ℕ) : RelativeACris.Witt V p) *
        CompatibleDividedPowerEnvelope.Completion.dpow n
          (⟨x, mem_sup_left hx⟩ : RelativeACris.Witt.pdIdeal V p) =
      algebraMap (Ainf V p) (RelativeACris.Witt V p) x ^ n :=
  CompatibleDividedPowerEnvelope.Completion.factorial_mul_dpow _ _ _ n _

variable (W O : Type*) [CommRing W] [CommRing O] [Algebra W O] [Algebra O V] [Algebra W V]
  [IsScalarTower W O V] [Algebra W (Ainf V p)]
  (h : ∀ w : W, fontaineTheta V p (algebraMap W _ w) = algebraMap W V w)

/-- `θ_O(o ⊗ x) = o θ(x)`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem WittVector.fontaineThetaTensor_tmul (o : O) (x : Ainf V p) :
    fontaineThetaTensor V p W O h (o ⊗ₜ x) = algebraMap O V o * fontaineTheta V p x := by
  rw [fontaineThetaTensor, Algebra.TensorProduct.lift_tmul]
  rfl

/-- `θ_O` restricts to `θ` on `W(R_V)`: `θ_O(1 ⊗ x) = θ(x)`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem WittVector.fontaineThetaTensor_one_tmul (x : Ainf V p) :
    fontaineThetaTensor V p W O h (1 ⊗ₜ x) = fontaineTheta V p x := by
  rw [fontaineThetaTensor_tmul, map_one, one_mul]

/-- In `A_cris(V/O)`, `n! γ_n(1 ⊗ x) = (1 ⊗ x)ⁿ` for `x ∈ ker θ`: `1 ⊗ x` lies in the PD ideal
`ker θ_O + (p)` of `RelativeACris.Tensor`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Tensor.factorial_mul_dpow (n : ℕ) (x : Ainf V p)
    (hx : x ∈ RingHom.ker (fontaineTheta V p)) :
    ((n ! : ℕ) : RelativeACris.Tensor V p W O h) *
        CompatibleDividedPowerEnvelope.Completion.dpow n
          (⟨(1 : O) ⊗ₜ[W] x, mem_sup_left (by
            rw [RingHom.mem_ker, fontaineThetaTensor_one_tmul]; exact hx)⟩ :
            RelativeACris.Tensor.pdIdeal V p W O h) =
      algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h) ((1 : O) ⊗ₜ[W] x) ^ n :=
  CompatibleDividedPowerEnvelope.Completion.factorial_mul_dpow _ _ _ n _

/-- `A_cris(V/O)` is built over `O ⊗_W W(R_V)`: `w ∈ W` moves across `⊗`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Tensor.algebraMap_algebraMap_tmul (w : W) (x : Ainf V p) :
    algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h) (algebraMap W O w ⊗ₜ x) =
      algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h)
        (1 ⊗ₜ (algebraMap W (Ainf V p) w * x)) := by
  refine congrArg _ ?_
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]

/-- `(o ⊗ 1)(1 ⊗ x) = o ⊗ x` in `A_cris(V/O)`.
Catalogue: nt-con-explicit-description-of-a-cris-v-a-for-a-w-k-or-a-o-k. -/
theorem RelativeACris.Tensor.algebraMap_tmul_mul (o : O) (x : Ainf V p) :
    algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h) (o ⊗ₜ 1) *
      algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h) (1 ⊗ₜ x) =
      algebraMap (O ⊗[W] Ainf V p) (RelativeACris.Tensor V p W O h) (o ⊗ₜ x) :=
  (map_mul _ _ _).symm.trans (congrArg _ (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]))

end RelativeACris

section OneVariable
variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- In `W{⟨X⟩}`, `X = γ_1(X)`.
Catalogue: nt-def-divided-power-envelope. -/
theorem WittVector.DividedPowerPolynomial.algebraMap_X :
    algebraMap (Polynomial (WittVector p k)) (DividedPowerPolynomial p k) Polynomial.X =
      DividedPowerPolynomial.gamma p k 1 := by
  rw [DividedPowerPolynomial.gamma, AdicCompletion.algebraMap_apply,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
  refine congrArg _ ?_
  have hD : (Ideal.Quotient.mk _ (DividedPowerAlgebra.dp (Polynomial (WittVector p k)) 1
      ⟨Polynomial.X, mem_span_singleton_self _⟩ - algebraMap _ (DividedPowerAlgebra
        (Polynomial (WittVector p k)) (span {(Polynomial.X : Polynomial (WittVector p k))}))
          Polynomial.X) :
        DividedPowerEnvelope (span {(Polynomial.X : Polynomial (WittVector p k))})) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, rfl⟩)
  rw [DividedPowerEnvelope.dpow, ← Ideal.Quotient.mk_algebraMap]
  rw [map_sub, sub_eq_zero] at hD
  exact hD.symm

/-- In `W{⟨X⟩}`, `γ_0(X) = 1` (the `m = 0` term of `Σ a_m γ_m(X)`).
Catalogue: nt-def-divided-power-envelope. -/
theorem WittVector.DividedPowerPolynomial.gamma_zero :
    DividedPowerPolynomial.gamma p k 0 = 1 := by
  rw [DividedPowerPolynomial.gamma, DividedPowerEnvelope.dpow, DividedPowerAlgebra.dp_zero,
    map_one, map_one]

/-- In `W{⟨X⟩}`, `γ_r(X) γ_s(X) = C(r+s, r) γ_{r+s}(X)`.
Catalogue: nt-def-divided-power-envelope. -/
theorem WittVector.DividedPowerPolynomial.gamma_mul_gamma (r s : ℕ) :
    DividedPowerPolynomial.gamma p k r * DividedPowerPolynomial.gamma p k s =
      ((r + s).choose r : DividedPowerPolynomial p k) *
        DividedPowerPolynomial.gamma p k (r + s) := by
  rw [DividedPowerPolynomial.gamma, DividedPowerPolynomial.gamma, DividedPowerPolynomial.gamma,
    ← map_mul, DividedPowerEnvelope.dpow, DividedPowerEnvelope.dpow, DividedPowerEnvelope.dpow,
    ← map_mul, DividedPowerAlgebra.dp_mul, nsmul_eq_mul, map_mul, map_mul, map_natCast,
    map_natCast]

end OneVariable

section Residue
variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R]

/-- `ν([x]) = [x̄]`.
Catalogue: nt-con-the-homomorphism-w-r-w-k-induced-by-the-residue-field-projec. -/
theorem WittVector.residueMap_teichmuller (x : R) :
    residueMap p R (teichmuller p x) = teichmuller p (IsLocalRing.residue R x) :=
  map_teichmuller p (IsLocalRing.residue R) x

/-- `ν : W(R) → W(k)` is onto.
Catalogue: nt-con-the-homomorphism-w-r-w-k-induced-by-the-residue-field-projec. -/
theorem WittVector.residueMap_surjective : Function.Surjective (residueMap p R) :=
  map_surjective _ IsLocalRing.residue_surjective

/-- `ν([x]) = 0` for `x` in the maximal ideal of `R`.
Catalogue: nt-con-the-homomorphism-w-r-w-k-induced-by-the-residue-field-projec. -/
theorem WittVector.residueMap_teichmuller_of_mem (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) :
    residueMap p R (teichmuller p x) = 0 := by
  rw [residueMap_teichmuller, (IsLocalRing.residue_eq_zero_iff x).2 hx, teichmuller_zero]

end Residue

section ACris
variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- `I^[0]A = A`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.filBar_zero (F : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p)) :
    ACrys.filBar O p F A 0 = ⊤ := by
  rw [ACrys.filBar, ACrys.fil_zero, eq_top_iff]
  exact fun a _ => ComplementaryLemmas.mem_frobeniusCore.mpr fun _ => Submodule.mem_top

/-- The filtration is decreasing: `I^[r]A ⊇ I^[s]A` for `r ≤ s`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.filBar_antitone (F : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p)) :
    Antitone (ACrys.filBar O p F A) := fun _ _ hrs =>
  Ideal.comap_mono (iInf_mono fun _ => Ideal.comap_mono (iInf_mono fun _ =>
    Ideal.comap_mono (Ideal.map_mono (Ideal.span_mono fun _ ⟨t, ht, hy⟩ => ⟨t, hrs.trans ht, hy⟩))))

/-- `I^[r]A ⊆ Fil^r A = A ∩ Fil^r A_cris`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.filBar_le_filSubring (F : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p))
    (r : ℕ) : ACrys.filBar O p F A r ≤ ACrys.filSubring O p A r := fun _ ha =>
  ComplementaryLemmas.mem_frobeniusCore.mp ha 0

/-- `F` maps `I^[r]A` into itself, for `A` stable by `F`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.map_mem_filBar (F : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p))
    (hA : ∀ a ∈ A, F a ∈ A) (r : ℕ) (a : A) (ha : a ∈ ACrys.filBar O p F A r) :
    (⟨F a, hA a a.2⟩ : A) ∈ ACrys.filBar O p F A r :=
  ComplementaryLemmas.frobeniusCore_le_comap F _ ha

/-- `Fil^r A_cris · Fil^s A_cris ⊆ Fil^(r+s) A_cris`. -/
private theorem mul_mem_fil {r s : ℕ} {x y : ACrys O p} (hx : x ∈ ACrys.fil O p r)
    (hy : y ∈ ACrys.fil O p s) : x * y ∈ ACrys.fil O p (r + s) := by
  simp only [ACrys.fil, Ideal.mem_iInf, Ideal.mem_comap] at hx hy ⊢
  intro n
  rw [map_mul]
  refine Ideal.map_mono (f := Ideal.Quotient.mk _) (I := DividedPowerEnvelope.pdFil _ r *
    DividedPowerEnvelope.pdFil _ s) ?_ (by rw [Ideal.map_mul]; exact mul_mem_mul (hx n) (hy n))
  rw [DividedPowerEnvelope.pdFil, DividedPowerEnvelope.pdFil, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨t, ht, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨t + u, by
    rw [Multiset.map_add, Multiset.sum_add]; exact add_le_add ht hu, by
    rw [Multiset.map_add, Multiset.prod_add]⟩

/-- `I^[r]A · I^[s]A ⊆ I^[r+s]A`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.mul_mem_filBar (F : ACrys O p →+* ACrys O p) (A : Subring (ACrys O p)) {r s : ℕ}
    {a b : A} (ha : a ∈ ACrys.filBar O p F A r) (hb : b ∈ ACrys.filBar O p F A s) :
    a * b ∈ ACrys.filBar O p F A (r + s) :=
  ComplementaryLemmas.mem_frobeniusCore.mpr fun n => by
    rw [map_mul, iterate_map_mul]
    exact mul_mem_fil O p (ComplementaryLemmas.mem_frobeniusCore.mp ha n)
      (ComplementaryLemmas.mem_frobeniusCore.mp hb n)

/-- `([ε] - 1)^r ∈ I^[r]A_cris` for `ε♯ = 1` and a `F` that extends the Witt vector Frobenius
(`([ε] - 1)^r` generates `I^[r]W(R)` for `O = 𝒪_C`, Fontaine–Ouyang, Proposition 6.18).
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.teichmuller_sub_one_pow_mem_filBar (F : ACrys O p →+* ACrys O p)
    (hF : ∀ w : WittVector p (PreTilt O p),
      F (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) w) =
        algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (WittVector.frobenius w))
    (ε : PreTilt O p) (hε : ε.untilt = 1) (r : ℕ) :
    (⟨algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (teichmuller p ε - 1),
      Subring.mem_top _⟩ : (⊤ : Subring (ACrys O p))) ^ r ∈ ACrys.filBar O p F ⊤ r := by
  induction r with
  | zero => rw [ACrys.filBar_zero]; exact Submodule.mem_top
  | succ r ih =>
    rw [pow_succ]
    refine ACrys.mul_mem_filBar O p F ⊤ ih ?_
    exact (Ideal.Quotient.eq_zero_iff_mem (I := ComplementaryLemmas.frobeniusCore F (ACrys.fil O p 1))).mp
      ((ACrys.mk_algebraMap_eq_zero_trunc_iff O p F hF 1 _).mpr
        (ACrys.mk_teichmuller_sub_one_wittTrunc_one O p ε hε))

/-- Where the Witt vector Frobenius moves an element out of `ker θ`, the ideal `I^[1]A` of
`A = A_cris`, for its Frobenius `F`, is smaller than `Fil¹ A`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.exists_not_mem_filBar_one (x : WittVector p (PreTilt O p))
    (hx : x ∈ RingHom.ker (fontaineTheta O p))
    (h : fontaineTheta O p (WittVector.frobenius x) ≠ 0) :
    ∃ F : ACrys O p →+* ACrys O p,
      (∀ w : WittVector p (PreTilt O p),
        F (algebraMap (WittVector p (PreTilt O p)) (ACrys O p) w) =
          algebraMap (WittVector p (PreTilt O p)) (ACrys O p) (WittVector.frobenius w)) ∧
      ∃ a ∈ ACrys.filSubring O p ⊤ 1, a ∉ ACrys.filBar O p F ⊤ 1 := by
  obtain ⟨F, hF, a, ha, h0⟩ := ACrys.exists_mk_ne_zero_trunc_one O p x hx h
  exact ⟨F, hF, ⟨a, Subring.mem_top a⟩, ha, fun h => h0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

open ComplementaryLemmas.PadicComplexIntegers in
/-- For the ring `O` of integers of `ℂ_p`, the Frobenius `F` of `A_cris` and `A = A_cris`, the ideal
`I^[1]A` is smaller than `Fil¹ A`.
Catalogue: nt-con-pd-filtration-on-the-crystalline-period-ring-a-cris. -/
theorem ACrys.exists_not_mem_filBar_one_padicComplex (p : ℕ) [Fact p.Prime] :
    ∃ F : ACrys (Integers p) p →+* ACrys (Integers p) p,
      (∀ w : WittVector p (PreTilt (Integers p) p),
        F (algebraMap (WittVector p (PreTilt (Integers p) p)) (ACrys (Integers p) p) w) =
          algebraMap (WittVector p (PreTilt (Integers p) p)) (ACrys (Integers p) p)
            (WittVector.frobenius w)) ∧
      ∃ a ∈ ACrys.filSubring (Integers p) p ⊤ 1, a ∉ ACrys.filBar (Integers p) p F ⊤ 1 :=
  ACrys.exists_not_mem_filBar_one (Integers p) p _ (teichmuller_flat_sub_mem_ker p)
    (fontaineTheta_frobenius_ne_zero p)

open scoped Classical in
/-- `log[1] = 0`.
Catalogue: nt-con-the-homomorphism-r-b-cris. -/
theorem PreTilt.fontaineLog_one_pdThickening : PreTilt.fontaineLog O p 1 = 0 := by
  have h0 : ACrys.logOneAdd O p 0 0 = 0 := by
    rw [ACrys.logOneAdd]
    convert map_zero (AdicCompletion.mk (span {(p : DividedPowerEnvelope
      (RingHom.ker (fontaineTheta O p)))}) (DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))))
    refine AdicCompletion.AdicCauchySequence.ext fun n => ?_
    change (∑ k ∈ Finset.range (p ^ n), _ :
      DividedPowerEnvelope (RingHom.ker (fontaineTheta O p))) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_eq_zero fun ij hij => ?_, mul_zero]
    rcases eq_or_ne ij.2 0 with h2 | h2
    · have h1 : ij.1 ≠ 0 := by
        have := Finset.mem_antidiagonal.1 hij; omega
      rw [DividedPowerEnvelope.dpow,
        DividedPowerAlgebra.dp_null_of_ne_zero h1, map_zero, zero_mul, zero_mul]
    · rw [map_zero, zero_pow h2, mul_zero]
  have hm : ∃ m, PreTilt.coeff 0 ((1 : PreTilt O p) ^ p ^ m) = 1 := ⟨0, by simp⟩
  have hy : teichmuller p ((1 : PreTilt O p) ^ p ^ Nat.find hm) - 1 ∈
      RingHom.ker (fontaineTheta O p) := by simp
  have hy0 : (⟨_, hy⟩ : RingHom.ker (fontaineTheta O p)) = 0 := Subtype.ext (by simp)
  rw [PreTilt.fontaineLog, dif_pos hm, dif_pos hy, hy0, h0, ACrysRat.divNat,
    IsLocalization.mk'_zero]

variable [IsLocalRing (PreTilt O p)]
  (σ : {σ : (IsLocalRing.ResidueField (PreTilt O p))ˣ →* (PreTilt O p)ˣ //
    ∀ a, Units.map (IsLocalRing.residue (PreTilt O p)).toMonoidHom (σ a) = a})

/-- `λ` is insensitive to the `k^×`-component: `λ(x σ(a)) = λ(x)`.
Catalogue: nt-con-the-homomorphism-r-b-cris. -/
theorem PreTilt.fontaineLambda_mul_section (x : (PreTilt O p)ˣ)
    (a : (IsLocalRing.ResidueField (PreTilt O p))ˣ) :
    PreTilt.fontaineLambda O p σ (x * σ.1 a) = PreTilt.fontaineLambda O p σ x := by
  rw [PreTilt.fontaineLambda, PreTilt.fontaineLambda, map_mul, σ.2, map_mul, mul_inv_rev,
    mul_assoc, mul_inv_cancel_left]

/-- `λ = 0` on `k^×`: `λ(σ(a)) = 0`.
Catalogue: nt-con-the-homomorphism-r-b-cris. -/
theorem PreTilt.fontaineLambda_section (a : (IsLocalRing.ResidueField (PreTilt O p))ˣ) :
    PreTilt.fontaineLambda O p σ (σ.1 a) = 0 := by
  rw [PreTilt.fontaineLambda, σ.2, mul_inv_cancel, Units.val_one,
    PreTilt.fontaineLog_one_pdThickening]

/-- `λ = log[·]` on units of residue `1`.
Catalogue: nt-con-the-homomorphism-r-b-cris. -/
theorem PreTilt.fontaineLambda_of_residue_eq_one (x : (PreTilt O p)ˣ)
    (hx : Units.map (IsLocalRing.residue (PreTilt O p)).toMonoidHom x = 1) :
    PreTilt.fontaineLambda O p σ x = PreTilt.fontaineLog O p x := by
  rw [PreTilt.fontaineLambda, hx, map_one, inv_one, mul_one]

end ACris

end
