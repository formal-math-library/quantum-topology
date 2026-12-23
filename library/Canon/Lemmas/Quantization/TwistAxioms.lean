import Canon.Lemmas.DrinfeldCategory.HexagonUnique
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.LegPair
import Canon.Lie.InvariantTensor

/-!
# A twist that trivialises an associator gives a quasitriangular coproduct

Let `Φ` be an associator of `(g, t)` and `F` an invertible series of the tensor square of `U(g)`
whose twist sends `Φ` to `1`.  Then the coproduct `x ↦ F Δ(x) F⁻¹` is coassociative and
`R = F₂₁ exp(ℏ t / 2) F⁻¹` satisfies `R Δ' = Δ'ᵒᵖ R`, `(Δ' ⊗ id)(R) = R₁₃ R₂₃` and
`(id ⊗ Δ')(R) = R₁₃ R₁₂`.  These are stated as identities of series over the tensor powers of
`U(g)`.

## Main results

* `UniversalEnvelopingAlgebra.twistAssociator_eq_of_twistedAssociator_inv`: `Φ` is the associator
  of `F`.
* `UniversalEnvelopingAlgebra.map_comulAt_twist_comul`: coassociativity.
* `UniversalEnvelopingAlgebra.twistRMatrix_mul_comul`,
  `UniversalEnvelopingAlgebra.comul_fst_twistRMatrix`,
  `UniversalEnvelopingAlgebra.comul_snd_twistRMatrix`: the three rules of `R`.
-/

open scoped TensorProduct

noncomputable section

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- A series that the twist by `F⁻¹` sends to `1` is `twistAssociator F`. -/
theorem twistAssociator_eq_of_twistedAssociator_inv (F : (PowerSeries (⨂[k] (_ : Fin 2),
      UniversalEnvelopingAlgebra k g))ˣ) {Φ : PowerSeries (⨂[k] (_ : Fin 3),
          UniversalEnvelopingAlgebra k g)}
    (h : twistedAssociator k g F⁻¹ Φ = 1) : twistAssociator k g F = Φ := by
  have e := twistedAssociator_inv_twistAssociator F
  rw [← h, twistedAssociator_inv, twistedAssociator_inv] at e
  have hu : IsUnit (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries (⨂[k] (_
        : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (comulAt k g 1).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
          UniversalEnvelopingAlgebra k g))) :=
    (F.isUnit.map (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom)).mul
      (F.isUnit.map (PowerSeries.map (comulAt k g 1).toRingHom))
  exact hu.mul_left_cancel (((F⁻¹).isUnit.map
    (PowerSeries.map (comulAt k g 0).toRingHom)).mul_right_cancel
      (((F⁻¹).isUnit.map (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom)).mul_right_cancel
        e))

/-- The two iterated coproducts agree. -/
theorem comulAt_one_comul (a : UniversalEnvelopingAlgebra k g) : comulAt k g 1 (comul k g a) =
      comulAt k g 0 (comul k g a) := by
  have h : (comulAt k g (1 : Fin 2)).comp (comul k g) = (comulAt k g 0).comp (comul k g) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g 1 (lift k _ (ι k x)) = comulAt k g 0 (lift k _ (ι k x))
    rw [lift_ι_apply, comulAt_one_two, comulAt_zero_two]
    exact (pull_diag k g _ (by decide) x).trans (pull_diag k g _ (by decide) x).symm
  exact AlgHom.congr_fun h a

/-- An invariant of the tensor cube commutes with the iterated coproduct of every element. -/
theorem commute_comulAt_comul_of_mem_invariants {z : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra
      k g)} (hz : z ∈ invariants k g 3) (a : UniversalEnvelopingAlgebra k g) :
    Commute z (comulAt k g 0 (comul k g a)) := by
  have h : (comulAt k g (0 : Fin 2)).comp (comul k g) = lift k (diag k g 3) := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g 0 (lift k _ (ι k x)) = lift k _ (ι k x)
    rw [lift_ι_apply, lift_ι_apply, comulAt_zero_two]
    exact pull_diag k g _ (by decide) x
  rw [invariants, Subalgebra.mem_centralizer_iff] at hz
  have h' := lift_mem_of_forall_mem (diag k g 3) (Subalgebra.centralizer k {z}) (fun y => by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (hz _ ⟨y, rfl⟩).symm) a
  rw [Subalgebra.mem_centralizer_iff] at h'
  rw [← AlgHom.comp_apply, h]
  exact h' z rfl

/-- An invariant of the tensor square commutes with the coproduct of every element. -/
theorem commute_comul_of_mem_invariants_two {z : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g)} (hz : z ∈ invariants k g 2) (a : UniversalEnvelopingAlgebra k g) :
    Commute z (comul k g a) := by
  rw [invariants, Subalgebra.mem_centralizer_iff] at hz
  have h' := lift_mem_of_forall_mem (diag k g 2) (Subalgebra.centralizer k {z}) (fun y => by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    exact (hz _ ⟨y, rfl⟩).symm) a
  rw [Subalgebra.mem_centralizer_iff] at h'
  exact h' z rfl

/-- In a monoid, if `b'` is a left inverse of `b`, and `c` commutes with `b₁' b₂' a₂ a₁`, then
the conjugates of `c` by `a₂ a₁` and by `b₂ b₁` agree. -/
private theorem conj_eq_of_commute {M : Type*} [Monoid M] {a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' c : M}
    (ha₁ : a₁ * a₁' = 1) (ha₂ : a₂ * a₂' = 1) (hb₁ : b₁ * b₁' = 1) (hb₂ : b₂ * b₂' = 1)
    (h : Commute c (b₁' * b₂' * a₂ * a₁)) :
    a₂ * (a₁ * c * a₁') * a₂' = b₂ * (b₁ * c * b₁') * b₂' := by
  have e : a₂ * a₁ = b₂ * b₁ * (b₁' * b₂' * a₂ * a₁) := by
    simp only [← mul_assoc]
    rw [mul_assoc b₂, hb₁, mul_one, hb₂, one_mul]
  calc a₂ * (a₁ * c * a₁') * a₂'
      = a₂ * a₁ * c * a₁' * a₂' := by simp only [mul_assoc]
    _ = b₂ * b₁ * (b₁' * b₂' * a₂ * a₁) * c * a₁' * a₂' := by rw [← e]
    _ = b₂ * b₁ * c * (b₁' * b₂' * a₂ * a₁) * a₁' * a₂' := by
        rw [mul_assoc (b₂ * b₁), ← h.eq, ← mul_assoc (b₂ * b₁)]
    _ = b₂ * (b₁ * c * b₁') * b₂' := by
        simp only [mul_assoc]
        rw [← mul_assoc a₁, ha₁, one_mul, ha₂, mul_one]

/-- **Coassociativity.**  If the twist by `F⁻¹` sends an invariant series `Φ` to `1`, then
`F₁₂ (Δ ⊗ id)(F Δ(a) F⁻¹) F₁₂⁻¹ = F₂₃ (id ⊗ Δ)(F Δ(a) F⁻¹) F₂₃⁻¹`. -/
theorem map_comulAt_twist_comul (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : twistedAssociator k g F⁻¹ Φ = 1) (hΦ : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3)
    (a : UniversalEnvelopingAlgebra k g) :
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
        UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom ((F : PowerSeries (⨂[k] (_ : Fin 2),
            UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (comul k g a) * ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2),
              UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (⨂[k] (_ : Fin 2),
                  UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
          UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom ((F : PowerSeries (⨂[k] (_ : Fin 2),
            UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (comul k g a) * ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2),
              UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (⨂[k] (_ : Fin 2),
                  UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have hc : Commute (PowerSeries.C (comulAt k g 0 (comul k g a))) (twistAssociator k g F) := by
    rw [twistAssociator_eq_of_twistedAssociator_inv F h]
    exact PowerSeries.commute_C_iff_forall_coeff.mpr fun n =>
      (commute_comulAt_comul_of_mem_invariants (hΦ n) a).symm
  simp only [map_mul, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [comulAt_one_comul]
  exact conj_eq_of_commute (PowerSeries.map_mul_map_inv _ F) (PowerSeries.map_mul_map_inv _ F)
    (PowerSeries.map_mul_map_inv _ F) (PowerSeries.map_mul_map_inv _ F) hc

section RMatrix

variable [Algebra ℚ k]

variable (k g) in
/-- The series `F₂₁ exp(ℏ t / 2) F⁻¹`. -/
def twistRMatrix (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (t : g
      ⊗[k] g) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * expHalf k g t * ((F⁻¹
          : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries (⨂[k]
              (_ : Fin 2), UniversalEnvelopingAlgebra k g))

/-- Carried back along `F`, the R-matrix is `exp(ℏ t / 2)`. -/
theorem twistBraiding_twistRMatrix (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra
      k g))ˣ) (t : g ⊗[k] g) :
    twistBraiding k g F (twistRMatrix k g F t) = expHalf k g t := by
  rw [twistBraiding, twistRMatrix]
  simp only [mul_assoc]
  rw [PowerSeries.map_inv_mul_map_mul, Units.inv_mul, mul_one]

/-- The R-matrix is invertible. -/
theorem isUnit_twistRMatrix (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) (t : g ⊗[k] g) :
    IsUnit (twistRMatrix k g F t) := by
  refine ((F.isUnit.map _).mul ?_).mul (F⁻¹).isUnit
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_expHalf]
  exact isUnit_one

/-- `R Δ'(a) = Δ'ᵒᵖ(a) R`. -/
theorem twistRMatrix_mul_comul (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) {t : g ⊗[k] g}
    (ht : ∀ x : g, ⁅x, t⁆ = 0) (a : UniversalEnvelopingAlgebra k g) :
    twistRMatrix k g F t * ((F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.C (comul k g a) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * PowerSeries.C
              (comul k g a) *
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
                PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        twistRMatrix k g F t := by
  have hs : tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (comul k g a) =
      comul k g a := by
    have h : (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).comp (comul k g) =
        comul k g := by
      refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
      change tensorPowerMap k g _ (lift k _ (ι k x)) = lift k _ (ι k x)
      rw [lift_ι_apply, tensorPowerMap_swap_two]
      exact pull_diag k g _ (by decide) x
    exact AlgHom.congr_fun h a
  have hc : Commute (expHalf k g t) (PowerSeries.C (comul k g a)) :=
    (PowerSeries.commute_C_iff_forall_coeff.mpr fun n =>
      (commute_comul_of_mem_invariants_two (coeff_expHalf_mem_invariants k g ht n) a).symm).symm
  simp only [map_mul, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hs,
    twistRMatrix]
  simp only [mul_assoc]
  rw [Units.inv_mul_cancel_left, ← AlgHom.toRingHom_eq_coe, PowerSeries.map_inv_mul_map_mul]
  rw [hc.left_comm]

/-- The converse of the derivation of the hexagon relation of a twist, for elements of a
monoid in place of the cabled series. -/
private theorem comul_snd_of_hexagon_expansions {M : Type*} [Monoid M]
    (a b r ρ : (Fin 3 → Option (Fin 2)) → M) (q : (Fin 3 → Option (Fin 3)) → M)
    (hq231 : q ![some 2, some 0, some 1] =
      b ![some 1, some 0, some 1] * b ![some 1, none, some 0] * a ![none, some 0, some 1] *
        a ![some 1, some 0, some 0])
    (hq213 : q ![some 1, some 0, some 2] =
      b ![some 1, some 0, some 1] * b ![some 0, none, some 1] * a ![some 1, some 0, none] *
        a ![some 0, some 0, some 1])
    (hq123 : q ![some 0, some 1, some 2] =
      b ![some 0, some 1, some 1] * b ![none, some 0, some 1] * a ![some 0, some 1, none] *
        a ![some 0, some 0, some 1])
    (hρ1 : ρ ![some 0, some 1, some 1] =
      b ![some 1, some 0, some 0] * r ![some 0, some 1, some 1] * a ![some 0, some 1, some 1])
    (hρ2 : ρ ![some 0, none, some 1] =
      b ![some 1, none, some 0] * r ![some 0, none, some 1] * a ![some 0, none, some 1])
    (hρ3 : ρ ![some 0, some 1, none] =
      b ![some 1, some 0, none] * r ![some 0, some 1, none] * a ![some 0, some 1, none])
    (hex : q ![some 2, some 0, some 1] * ρ ![some 0, some 1, some 1] *
        q ![some 0, some 1, some 2] =
      ρ ![some 0, none, some 1] * q ![some 1, some 0, some 2] * ρ ![some 0, some 1, none])
    (c1 : Commute (ρ ![some 0, none, some 1]) (b ![some 1, some 0, some 1]))
    (c2 : Commute (ρ ![some 0, some 1, none]) (a ![some 0, some 0, some 1]))
    (hab : ∀ e z, a e * (b e * z) = z) (hba : ∀ e z, b e * (a e * z) = z) :
    a ![none, some 0, some 1] * r ![some 0, some 1, some 1] * b ![none, some 0, some 1] =
      r ![some 0, none, some 1] * r ![some 0, some 1, none] := by
  have hL : q ![some 2, some 0, some 1] * ρ ![some 0, some 1, some 1] *
        q ![some 0, some 1, some 2] =
      b ![some 1, some 0, some 1] * (b ![some 1, none, some 0] * (a ![none, some 0, some 1] *
        (r ![some 0, some 1, some 1] * (b ![none, some 0, some 1] * (a ![some 0, some 1, none] *
          a ![some 0, some 0, some 1]))))) := by
    rw [hq231, hρ1, hq123]
    simp only [mul_assoc]
    rw [hab, hab]
  have hR : ρ ![some 0, none, some 1] * q ![some 1, some 0, some 2] *
        ρ ![some 0, some 1, none] =
      b ![some 1, some 0, some 1] * (b ![some 1, none, some 0] * (r ![some 0, none, some 1] *
        (r ![some 0, some 1, none] * (a ![some 0, some 1, none] *
          a ![some 0, some 0, some 1])))) := by
    rw [hq213]
    simp only [mul_assoc]
    rw [c1.left_comm, ← c2.eq, hρ2, hρ3]
    simp only [mul_assoc]
    rw [hab, hab]
  rw [hL, hR] at hex
  have e := congrArg (fun z => a ![some 1, none, some 0] * (a ![some 1, some 0, some 1] * z)) hex
  simp only [hab] at e
  have u : ∀ x, IsUnit (a x) := fun x => by
    refine ⟨⟨a x, b x, ?_, ?_⟩, rfl⟩
    · simpa only [mul_one] using hab x 1
    · simpa only [mul_one] using hba x 1
  refine (((u ![some 0, some 1, none]).mul (u ![some 0, some 0, some 1]))).mul_right_cancel ?_
  simpa only [mul_assoc] using e

omit [Algebra ℚ k] in
/-- If the braiding carried back along `F` has invariant coefficients and satisfies the hexagon
relation with `twistAssociator F`, then `F₂₃ (id ⊗ Δ)(R) F₂₃⁻¹ = R₁₃ R₁₂`. -/
theorem comul_snd_of_hexagon (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hinv : ∀ n, PowerSeries.coeff n (twistBraiding k g F R) ∈ invariants k g 2)
    (hex : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (twistAssociator k g F) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistBraiding k g F R) * twistAssociator k g F =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (twistBraiding k g F R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (twistAssociator k g F) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistBraiding k g F R)) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
        UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom R *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R := by
  have hinv : ∀ n, PowerSeries.coeff n (twistBraiding k g F R) ∈ invariantsOn k g (Fin 2) := hinv
  have hid : twistAssociator k g F = PowerSeries.map
      (pull k g (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3))).toRingHom
      (twistAssociator k g F) := by
    rw [show (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some from by decide,
      map_pull_some]
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two, ← pull_fin,
    ← pull_fin] at hex
  nth_rewrite 2 [hid] at hex
  rw [legs_succEmb_two, comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two]
  exact comul_snd_of_hexagon_expansions
    (fun e => PowerSeries.map (pull k g e).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
        UniversalEnvelopingAlgebra k g)))
    (fun e => PowerSeries.map (pull k g e).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun e => PowerSeries.map (pull k g e).toRingHom R)
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistBraiding k g F R))
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistAssociator k g F))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    hex
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hinv).symm
    (fun e z => PowerSeries.map_mul_map_inv_mul (pull k g e).toRingHom F z)
    (fun e z => PowerSeries.map_inv_mul_map_mul (pull k g e).toRingHom F z)

/-- `(id ⊗ Δ')(R) = R₁₃ R₁₂` for `R = F₂₁ exp(ℏ t / 2) F⁻¹`. -/
theorem comul_snd_twistRMatrix (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) {t : g ⊗[k] g} {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) (hΦ : LieAlgebra.IsAlgAssociator k g t Φ)
    (h : twistedAssociator k g F⁻¹ Φ = 1) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
        UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistRMatrix k g F t) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (twistRMatrix k g F t) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistRMatrix k g F t) := by
  refine comul_snd_of_hexagon F ?_ ?_
  · rw [twistBraiding_twistRMatrix]
    exact coeff_expHalf_mem_invariants k g ht.2
  · rw [twistBraiding_twistRMatrix, twistAssociator_eq_of_twistedAssociator_inv F h]
    exact hΦ.hexagon

/-- In a monoid, if `a y b = p q` then `a y⁻¹ b = q⁻¹ p⁻¹` for `a b = 1 = b a`. -/
private theorem inv_conj_eq' {M : Type*} [Monoid M] {a b y y' p p' q q' : M} (hab : a * b = 1)
    (hba : b * a = 1) (hy : y * y' = 1) (hp' : p' * p = 1) (hq' : q' * q = 1)
    (h : a * y * b = p * q) : a * y' * b = q' * p' := by
  have e1 : q' * p' * (p * q) = 1 := by rw [mul_assoc, ← mul_assoc p', hp', one_mul, hq']
  have e2 : a * y * b * (a * y' * b) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc b, hba, one_mul, ← mul_assoc y, hy, one_mul, hab]
  calc a * y' * b = q' * p' * (p * q) * (a * y' * b) := by rw [e1, one_mul]
    _ = q' * p' * (a * y * b * (a * y' * b)) := by rw [← h, mul_assoc]
    _ = q' * p' := by rw [e2, mul_one]

/-- `(Δ' ⊗ id)(R) = R₁₃ R₂₃` for `R = F₂₁ exp(ℏ t / 2) F⁻¹`. -/
theorem comul_fst_twistRMatrix (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
      g))ˣ) {t : g ⊗[k] g} {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) (hΦ : LieAlgebra.IsAlgAssociator k g t Φ)
    (h : twistedAssociator k g F⁻¹ Φ = 1) :
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries (⨂[k] (_ : Fin 2),
        UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom (twistRMatrix k g F t) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (twistRMatrix k g F t) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (twistRMatrix k g F t) := by
  obtain ⟨Ru, hRu⟩ := isUnit_twistRMatrix F t
  have hρ : twistBraiding k g F (Ru : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
        g)) = expHalf k g t := by
    rw [hRu, twistBraiding_twistRMatrix]
  have hsw : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (twistBraiding k g F (Ru : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k
            g))) = expHalf k g t := by
    rw [hρ, ← pull_fin]
    exact map_pull_swap_expHalf k g ht.1
  have h1 := map_swap_twistBraiding_mul k g F Ru
  have h2 := twistBraiding_mul_map_swap k g F Ru
  rw [hsw] at h1 h2
  -- the flip of the inverse satisfies the second rule
  have hs := comul_snd_of_hexagon F
    (coeff_inv_mem_invariantsOn k g (F := ⟨_, _, h1, h2⟩) (coeff_expHalf_mem_invariants k g ht.2))
    (by
      rw [twistAssociator_eq_of_twistedAssociator_inv F h]
      exact hexagon_inverse_of_mul_map_swap h1 h2 hΦ.mul_swap hΦ.swap_mul hΦ.hexagon)
  rw [legs_succEmb_two, comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two,
    tensorPowerMap_swap_two] at hs
  have e := congrArg (PowerSeries.map
    (pull k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom) hs
  simp only [map_mul, map_pull_map_pull] at e
  rw [← hRu, legs_castSuccEmb_two, comulAt_zero_two, legs_succAboveEmb_one_two, legs_succEmb_two]
  exact inv_conj_eq' (PowerSeries.map_mul_map_inv _ F) (PowerSeries.map_inv_mul_map _ F)
    (PowerSeries.map_inv_mul_map _ Ru) (PowerSeries.map_mul_map_inv _ Ru)
    (PowerSeries.map_mul_map_inv _ Ru) e

end RMatrix

end UniversalEnvelopingAlgebra

end
