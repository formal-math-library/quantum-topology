import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Linearisation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Gauge
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Characters see no change of an R-matrix by gauging

An algebra map `χ` to a commutative algebra, defined on a subalgebra of `U(g)^{⊗2}` and carrying
the exchange of the legs to an involution, turns `F₂₁⁻¹ R F` into `χ R · r` with `r = χF / χF₂₁`,
and the involution inverts `r`. So if the gauged R-matrix is symmetric up to some degree and `χ R`
is fixed by the involution, then `χ` takes the same values on it and on `R` up to that degree.
Evaluation on a tensor product of two highest weight vectors is such a map.

## Main definitions

* `Canon.FiniteType.SwapCharacter`: such an algebra map.

## Main statements

* `Canon.FiniteType.SwapCharacter.eq_coeff_gaugedRMatrix`
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- An algebra map to a commutative algebra on a subalgebra of `U(g)^{⊗2}` that has the invariants,
carrying the exchange of the legs to an endomorphism of the target. -/
structure SwapCharacter (C : Type*) [CommRing C] [Algebra k C] where
  /-- The subalgebra on which the map is defined. -/
  domain : Subalgebra k (EnvelopingPower k g 2)
  /-- The map. -/
  toAlgHom : domain →ₐ[k] C
  /-- The action of the exchange of the legs on the values. -/
  swap : C →+* C
  invariant_mem : ∀ u, IsInvariant u → u ∈ domain
  swap_mem : ∀ u, u ∈ domain → legMap ![some 1, some 0] u ∈ domain
  map_swap : ∀ u (hu : u ∈ domain),
    toAlgHom ⟨_, swap_mem u hu⟩ = swap (toAlgHom ⟨u, hu⟩)

/-- A series whose square agrees with one below some degree, and which starts with one, agrees
with one there: two is a unit. -/
theorem agreeBelow_one_of_mul_self {C : Type*} [CommRing C] [Algebra ℚ C] {x : PowerSeries C}
    {m : ℕ} (h₀ : PowerSeries.coeff 0 x = 1) (h : AgreeBelow m (x * x) 1) : AgreeBelow m x 1 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases eq_or_ne i 0 with rfl | hi₀
    · rw [h₀, PowerSeries.coeff_one, if_pos rfl]
    have hx : AgreeBelow i x 1 := fun j hj ↦ ih j hj (hj.trans hi)
    have one₀ : PowerSeries.coeff 0 (1 : PowerSeries C) = 1 := by simp
    have e := AgreeBelow.coeff_mul_sub hi₀ hx hx one₀ one₀
    rw [one_mul, h i hi, sub_self, ← two_mul] at e
    obtain ⟨u, hu⟩ : IsUnit (2 : C) := by
      simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ C)
    rw [← hu] at e
    exact sub_eq_zero.1 ((Units.mul_right_eq_zero u).1 e.symm)

variable {C : Type*} [CommRing C] [Algebra k C]

/-- If the gauged R-matrix is symmetric up to degree `n` and the values of `R` are fixed by the
exchange, a swap character takes the same values on both up to that degree. -/
theorem SwapCharacter.eq_coeff_gaugedRMatrix [Algebra ℚ C] (χ : SwapCharacter k g C)
    {F R : (PowerSeries (EnvelopingPower k g 2))ˣ} (h : IsTrivialisedHopf F R)
    (hF : ∀ i, PowerSeries.coeff i F.val ∈ χ.domain)
    (hR : ∀ i, PowerSeries.coeff i R.val ∈ χ.domain)
    (hRswap : ∀ i, χ.swap (χ.toAlgHom ⟨_, hR i⟩) = χ.toAlgHom ⟨_, hR i⟩) {n : ℕ}
    (hsym : ∀ i ≤ n, legMap ![some 1, some 0] (PowerSeries.coeff i (gaugedRMatrix F R).val) =
      PowerSeries.coeff i (gaugedRMatrix F R).val) :
    χ.toAlgHom ⟨_, χ.invariant_mem _ (h.invariant_rMatrix n)⟩ = χ.toAlgHom ⟨_, hR n⟩ := by
  let V : PowerSeries χ.domain →+* PowerSeries (EnvelopingPower k g 2) :=
    PowerSeries.map χ.domain.val.toRingHom
  let swapS : χ.domain →+* χ.domain :=
    ((legMap ![some (1 : Fin 2), some 0]).comp χ.domain.val).toRingHom.codRestrict χ.domain
      fun u ↦ χ.swap_mem u.1 u.2
  have unitOf : ∀ u : (PowerSeries (EnvelopingPower k g 2))ˣ, PowerSeries.coeff 0 u.val = 1 →
      (∀ i, PowerSeries.coeff i u.val ∈ χ.domain) →
      ∃ u' : (PowerSeries χ.domain)ˣ, Units.map V.toMonoidHom u' = u := fun u h₀ hu ↦ by
    have hunit : IsUnit (PowerSeries.mk fun i ↦ (⟨_, hu i⟩ : χ.domain)) :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
          show (⟨_, hu 0⟩ : χ.domain) = 1 from Subtype.ext h₀]
        exact isUnit_one)
    refine ⟨hunit.unit, Units.ext (PowerSeries.ext fun i ↦ ?_)⟩
    simp [V]
  obtain ⟨F', hF'⟩ := unitOf F h.coeff_zero hF
  obtain ⟨R', hR'⟩ := unitOf R h.coeff_zero_rMatrix hR
  let σ := Units.map (PowerSeries.map swapS).toMonoidHom
  let ξ := Units.map (PowerSeries.map χ.toAlgHom.toRingHom).toMonoidHom
  let τ := Units.map (PowerSeries.map χ.swap).toMonoidHom
  let G := (σ F')⁻¹ * R' * F'
  have hG : Units.map V.toMonoidHom G = gaugedRMatrix F R := by
    have hσ : Units.map V.toMonoidHom (σ F') =
        legUnit ![some 1, some 0] (Units.map V.toMonoidHom F') := by
      refine Units.ext (PowerSeries.ext fun i ↦ ?_)
      simp [σ, V, swapS, legMapSeries]
    simp only [G, map_mul, map_inv, hσ, hF', hR', gaugedRMatrix]
  have hGi : ∀ i, (PowerSeries.coeff i G.val).val =
      PowerSeries.coeff i (gaugedRMatrix F R).val := fun i ↦ by
    rw [← hG]; simp [V]
  have hRi : ∀ i, (PowerSeries.coeff i R'.val).val = PowerSeries.coeff i R.val := fun i ↦ by
    rw [← hR']; simp [V]
  have coe_ξ : ∀ (u : (PowerSeries χ.domain)ˣ) i,
      PowerSeries.coeff i (ξ u).val = χ.toAlgHom (PowerSeries.coeff i u.val) := fun u i ↦ by
    simp [ξ]
  have hτσ : ∀ u, τ (ξ u) = ξ (σ u) := fun u ↦ by
    refine Units.ext (PowerSeries.ext fun i ↦ ?_)
    simp only [τ, σ, ξ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      PowerSeries.coeff_map]
    exact (χ.map_swap _ (PowerSeries.coeff i u.val).2).symm
  have hττ : τ (τ (ξ F')) = ξ F' := by
    rw [hτσ, hτσ]
    refine congrArg ξ (Units.ext (PowerSeries.ext fun i ↦ Subtype.ext ?_))
    simp only [σ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      PowerSeries.coeff_map]
    change legMap ![some (1 : Fin 2), some 0] (legMap ![some 1, some 0] _) = _
    rw [legMap_legMap, show (fun j ↦ ((![some (1 : Fin 2), some 0] : Fin 2 → _) j).bind
      ![some (1 : Fin 2), some 0]) = (some : Fin 2 → _) by decide, legMap_some_apply]
    rfl
  have hτR : τ (ξ R') = ξ R' := by
    refine Units.ext (PowerSeries.ext fun i ↦ ?_)
    simp only [τ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      PowerSeries.coeff_map, coe_ξ]
    rw [show PowerSeries.coeff i R'.val = ⟨_, hR i⟩ from Subtype.ext (hRi i)]
    exact hRswap i
  let r := (τ (ξ F'))⁻¹ * ξ F'
  have hy : ξ G = ξ R' * r := by
    simp only [G, r, map_mul, map_inv, hτσ]
    rw [mul_comm ((ξ (σ F'))⁻¹) (ξ R'), mul_assoc]
  have hr : τ r = r⁻¹ := by
    simp only [r, map_mul, map_inv, hττ]
    group
  have hsymy : AgreeBelow (n + 1) (ξ R' * r).val (ξ R' * r⁻¹).val := by
    intro i hi
    have hy' : τ (ξ G) = ξ R' * r⁻¹ := by rw [hy, map_mul, hτR, hr]
    rw [← hy, ← hy', hτσ, coe_ξ, coe_ξ]
    refine congrArg _ (Subtype.ext ?_)
    simp only [σ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      PowerSeries.coeff_map]
    change _ = legMap ![some (1 : Fin 2), some 0] _
    refine (hGi i).trans ((hsym i (Nat.lt_succ_iff.1 hi)).symm.trans ?_)
    exact congrArg (fun u ↦ legMap ![some (1 : Fin 2), some 0] u) (hGi i).symm
  have hr₀ : PowerSeries.coeff 0 r.val = 1 := by
    have hF₀ : PowerSeries.coeff 0 (ξ F').val = 1 := by
      rw [coe_ξ, show PowerSeries.coeff 0 F'.val = 1 from Subtype.ext (by
        have := congrArg (fun u ↦ PowerSeries.coeff 0 (Units.val u)) hF'
        simpa [V, h.coeff_zero] using this), map_one]
    have hτ₀ : PowerSeries.coeff 0 (τ (ξ F')).val = 1 := by
      simp only [τ, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        PowerSeries.coeff_map, hF₀, map_one]
    simp only [r, Units.val_mul]
    exact coeff_zero_mul_eq_one (AgreeBelow.coeff_zero_units_inv hτ₀) hF₀
  have hrr : AgreeBelow (n + 1) (r.val * r.val) 1 := by
    have := ((AgreeBelow.refl ((ξ R')⁻¹).val).mul hsymy).mul (AgreeBelow.refl r.val)
    simpa [← Units.val_mul] using this
  have := ((AgreeBelow.refl (ξ R').val).mul (agreeBelow_one_of_mul_self hr₀ hrr)) n
    (Nat.lt_succ_self n)
  rw [mul_one, ← Units.val_mul, ← hy, coe_ξ, coe_ξ] at this
  rw [show PowerSeries.coeff n G.val = ⟨_, χ.invariant_mem _ (h.invariant_rMatrix n)⟩ from
      Subtype.ext (hGi n),
    show PowerSeries.coeff n R'.val = ⟨_, hR n⟩ from Subtype.ext (hRi n)] at this
  exact this

end Canon.FiniteType

end
