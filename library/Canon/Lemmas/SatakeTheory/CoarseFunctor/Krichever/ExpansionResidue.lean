/-
Residues on a curve field and Laurent expansions.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Residues and expansions

Along an embedding of a curve field in the Laurent series which sends a uniformiser at a place to
the variable and the functions regular at the place to power series, the residue of `f dg` is the
coefficient in degree `-1` of the product of the expansion of `f` and the derivative of that of
`g`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_formExpansion`: expansions of forms.
* `SatakeTheory.CoarseFunctor.placeResidue_smul_D_eq_coeff`: expansions compute residues.
-/

open AlgebraicSet CurveField KaehlerDifferential Module LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Expansions of forms**: an expansion of the functions extends to the differentials. -/
theorem exists_formExpansion (e : K →+* k⸨X⸩)
    (he : ∀ c, e (algebraMap k K c) = HahnSeries.C c) :
    ∃ L : Ω[K⁄k] →+ k⸨X⸩, (∀ f ω, L (f • ω) = e f * L ω) ∧
      ∀ g, L (D k K g) = derivative k (e g) := by
  let : Module K k⸨X⸩ := Module.compHom _ e
  have hs (f : K) (a : k⸨X⸩) : f • a = e f * a := rfl
  have : IsScalarTower k K k⸨X⸩ := ⟨fun c f a => by
    rw [hs, hs, Algebra.smul_def, map_mul, he, mul_assoc, HahnSeries.C_mul_eq_smul]⟩
  let d : Derivation k K k⸨X⸩ := Derivation.mk'
    { toFun := fun g => derivative k (e g)
      map_add' := fun f g => by rw [map_add, map_add]
      map_smul' := fun c f => by
        rw [Algebra.smul_def, map_mul, he, HahnSeries.C_mul_eq_smul, map_smul, RingHom.id_apply] }
    fun f g => by
      change derivative k (e (f * g)) = e f * derivative k (e g) + e g * derivative k (e f)
      rw [map_mul, derivative_mul]
  exact ⟨d.liftKaehlerDifferential.toAddMonoidHom, d.liftKaehlerDifferential.map_smul,
    fun g => Derivation.liftKaehlerDifferential_comp_D _ g⟩

/-- Along an expansion the coefficient of `f dg` in degree `-1` only depends on the form. -/
theorem exists_linearMap_coeff (e : K →+* k⸨X⸩)
    (he : ∀ c, e (algebraMap k K c) = HahnSeries.C c) :
    ∃ l : Ω[K⁄k] →ₗ[k] k, ∀ f g, l (f • D k K g) = (e f * derivative k (e g)).coeff (-1) := by
  obtain ⟨L, hL, hD⟩ := exists_formExpansion e he
  refine ⟨{ toFun := fun ω => (L ω).coeff (-1)
            map_add' := fun ω ω' => by rw [map_add, HahnSeries.coeff_add]
            map_smul' := fun c ω => ?_ }, fun f g => ?_⟩
  · rw [← algebraMap_smul K c ω, hL, he, HahnSeries.C_mul_eq_smul]
    rfl
  · change (L (f • D k K g)).coeff (-1) = _
    rw [hL, hD]

variable [IsAlgClosed k] [CharZero k] [IsCurveField k K]

/-- **Expansions compute residues**: along an expansion of the functions in powers of a uniformiser
at a place, the residue of `f dg` is the coefficient in degree `-1`. -/
theorem placeResidue_smul_D_eq_coeff (P : Place k K) {π : K} (hπ : ord P π = 1) (e : K →+* k⸨X⸩)
    (he : ∀ c, e (algebraMap k K c) = HahnSeries.C c)
    (hreg : ∀ f ∈ P.ring, ∀ n : ℤ, n < 0 → (e f).coeff n = 0) (heπ : e π = HahnSeries.single 1 1)
    (f g : K) :
    placeResidue P (f • D k K g) = (e f * derivative k (e g)).coeff (-1) := by
  obtain ⟨l, hl⟩ := exists_linearMap_coeff e he
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hd : derivative k (e π) = 1 := by
    rw [heπ, derivative_apply, hasseDeriv_single]
    simp
  let u : Ω[K⁄k] →ₗ[k] k := placeResidue P - l
  have hu (h : K) : u (h • D k K π) = placeResidue P (h • D k K π) - (e h).coeff (-1) := by
    rw [LinearMap.sub_apply, hl, hd, mul_one]
  have hexact (g : K) : u (D k K g) = 0 := by
    rw [LinearMap.sub_apply, placeResidue_D, ← one_smul K (D k K g), hl, map_one, one_mul]
    simp
  have hpow (m : ℤ) : u (π ^ m • D k K π) = 0 := by
    rcases eq_or_ne m (-1) with rfl | hm
    · have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1) 1 :=
        inv_eq_of_mul_eq_one_right (by rw [HahnSeries.single_mul_single]; simp)
      rw [hu, zpow_neg_one, placeResidue_inv_smul_D P hπ, map_inv₀, heπ, hinv,
        HahnSeries.coeff_single_same, sub_self]
    · have h := hexact (π ^ (m + 1))
      rw [Derivation.leibniz_zpow, add_sub_cancel_right, map_zsmul, zsmul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast fun h => hm (by omega))
  have key (n : ℕ) : ∀ h : K, h * π ^ n ∈ P.ring → u (h • D k K π) = 0 := by
    induction n with
    | zero =>
      intro h hh
      rw [pow_zero, mul_one] at hh
      rw [hu, hreg h hh _ (by omega), placeResidue_smul_D,
        residue_regular_eq_zero hh (mem_ring_of_ord_nonneg P (by omega)), sub_zero]
    | succ n ih =>
      intro h hh
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos P hh
      have h₁ : (h - algebraMap k K c * π ^ (-(n + 1 : ℤ))) * π ^ n ∈ P.ring := by
        have e₁ : (h - algebraMap k K c * π ^ (-(n + 1 : ℤ))) * π ^ n =
            (h * π ^ (n + 1) - algebraMap k K c) * π⁻¹ := by
          rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, Nat.succ_eq_add_one, pow_succ]
          field_simp
        rw [e₁]
        rcases hc with hc | hc
        · rw [hc, sub_self, zero_mul]
          exact zero_mem _
        · refine mem_ring_of_ord_nonneg P ?_
          rw [ord_mul P (fun h0 => by simp [h0] at hc) (inv_ne_zero hπ0), ord_inv, hπ]
          omega
      have h₂ := ih _ h₁
      rwa [sub_smul, map_sub, ← Algebra.smul_def, smul_assoc, u.map_smul c, hpow, smul_zero,
        sub_zero] at h₂
  obtain ⟨h, hh⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one P hπ) (f • D k K g)
  rw [← hl, ← sub_eq_zero]
  change u _ = 0
  rw [← hh]
  refine key (-ord P h).toNat h ?_
  rcases eq_or_ne h 0 with rfl | h0
  · rw [zero_mul]
    exact zero_mem _
  · refine mem_ring_of_ord_nonneg P ?_
    rw [ord_mul P h0 (pow_ne_zero _ hπ0), ← zpow_natCast, ord_zpow, hπ]
    omega

end SatakeTheory.CoarseFunctor
