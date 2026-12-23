import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.PolarMinors
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Automorphisms of the disc on Laurent series

For an invertible power series `u` the substitution `t ↦ t u(t)` is an automorphism of the power
series over a field, and it extends to the Laurent series. It keeps the order of the poles and
takes `tᵐ` to `tᵐ uᵐ`. So it carries lattices to lattices, and on their windows it is the
substitution truncated there.

## Main definitions and results

* `SatakeTheory.AutDisc.discAut`, with its values `SatakeTheory.AutDisc.discAut_single`.
* `SatakeTheory.AutDisc.discAut_mem_degreeGE_iff`: the order of the poles.
* `SatakeTheory.AutDisc.mem_span_truncatedColumn_discAut`: the windows.
-/

noncomputable section

open PowerSeries LaurentSeries Matrix

namespace SatakeTheory.AutDisc

variable {k : Type*} [Field k] (u : k⟦X⟧ˣ)

theorem isUnit_coeff_one_X_mul : IsUnit (coeff 1 (X * (u : k⟦X⟧))) := by
  have h : coeff 1 (X * (u : k⟦X⟧)) = constantCoeff (u : k⟦X⟧) := by simp
  exact h ▸ u.isUnit.map constantCoeff

/-- The substitution `t ↦ t u(t)` on power series. -/
def powerSeriesDiscAut : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
  have hθ : HasSubst (X * (u : k⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  have h1 := isUnit_coeff_one_X_mul u
  AlgEquiv.ofAlgHom (substAlgHom hθ) (substAlgHom (HasSubst.substInvOfIsUnit _ h1))
    (AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom,
        subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ h1) hθ,
        subst_substInvOfIsUnit_left _ (by simp), X_subst, AlgHom.id_apply])
    (AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, coe_substAlgHom, coe_substAlgHom,
        subst_comp_subst_apply hθ (HasSubst.substInvOfIsUnit _ h1),
        subst_substInvOfIsUnit_right _ (by simp), X_subst, AlgHom.id_apply])

theorem powerSeriesDiscAut_apply (f : k⟦X⟧) :
    powerSeriesDiscAut u f = f.subst (X * (u : k⟦X⟧)) :=
  congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp))) f

theorem powerSeriesDiscAut_X : powerSeriesDiscAut u X = X * (u : k⟦X⟧) := by
  rw [powerSeriesDiscAut_apply, subst_X (HasSubst.of_constantCoeff_zero' (by simp))]

/-- The automorphism of the Laurent series given by the substitution `t ↦ t u(t)`. -/
def discAut : LaurentSeries k ≃ₐ[k] LaurentSeries k :=
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv (A := k⟦X⟧) (B := k⟦X⟧)
    (K := LaurentSeries k) (L := LaurentSeries k) (powerSeriesDiscAut u).toRingEquiv) fun r => by
    have h : algebraMap k (LaurentSeries k) r = algebraMap k⟦X⟧ (LaurentSeries k)
      (algebraMap k k⟦X⟧ r) := ((ofPowerSeriesAlgHom k k).commutes r).symm
    rw [h, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg _ ((powerSeriesDiscAut u).commutes r)

/-- On power series it is the substitution. -/
theorem discAut_ofPowerSeries (f : k⟦X⟧) :
    discAut u (ofPowerSeriesAlgHom k k f) = ofPowerSeriesAlgHom k k (powerSeriesDiscAut u f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (powerSeriesDiscAut u).toRingEquiv f

theorem discAut_single_one :
    discAut u (HahnSeries.single 1 1) =
      HahnSeries.single 1 1 * ofPowerSeriesAlgHom k k (u : k⟦X⟧) := by
  have h : ofPowerSeriesAlgHom k k X = HahnSeries.single 1 1 := HahnSeries.ofPowerSeries_X
  rw [← h, discAut_ofPowerSeries, powerSeriesDiscAut_X, map_mul]

/-- The values on the powers of `t`. -/
theorem discAut_single (m : ℤ) :
    discAut u (HahnSeries.single m 1) =
      HahnSeries.single m 1 * ofPowerSeriesAlgHom k k ((u ^ m : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h : ofPowerSeriesAlgHom k k ((u ^ m : k⟦X⟧ˣ) : k⟦X⟧) =
      ofPowerSeriesAlgHom k k (u : k⟦X⟧) ^ m := by
    have := congrArg Units.val (map_zpow (Units.map (ofPowerSeriesAlgHom k k).toMonoidHom) u m)
    rwa [Units.val_zpow_eq_zpow_val] at this
  rw [h, RatFunc.single_zpow, map_zpow₀, discAut_single_one, mul_zpow]

theorem discAut_single_coeff (m : ℤ) (c : k) (d : ℤ) :
    (discAut u (HahnSeries.single m c)).coeff d =
      c * (ofPowerSeriesAlgHom k k ((u ^ m : k⟦X⟧ˣ) : k⟦X⟧)).coeff (d - m) := by
  have h : HahnSeries.single m c =
      ofPowerSeriesAlgHom k k (algebraMap k k⟦X⟧ c) * HahnSeries.single m 1 := by
    refine Eq.trans ?_ (congrArg (· * _) (HahnSeries.ofPowerSeries_C c).symm)
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have h' : ofPowerSeriesAlgHom k k (algebraMap k k⟦X⟧ c) * HahnSeries.single m 1 =
    HahnSeries.single m c := h.symm
  rw [h, map_mul, discAut_ofPowerSeries, AlgEquiv.commutes, discAut_single, ← mul_assoc, h',
    HahnSeries.coeff_single_mul]

/-- The order of a pole is kept. -/
theorem discAut_mem_degreeGE_iff {q : ℤ} {f : LaurentSeries k} :
    discAut u f ∈ degreeGE q ↔ f ∈ degreeGE q := by
  have hmul : ∀ (p : ℤ) (g : LaurentSeries k),
      g ∈ degreeGE p ↔ ∃ h, ofPowerSeriesAlgHom k k h * HahnSeries.single p 1 = g := fun p g => by
    constructor
    · intro hg
      obtain ⟨h, hh⟩ := mem_degreeGE_zero_iff.1 (show HahnSeries.single (-p) 1 * g ∈ degreeGE 0
        from fun m hm => by rw [HahnSeries.coeff_single_mul, hg _ (by omega), mul_zero])
      exact ⟨h, by rw [hh, mul_comm, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
        mul_one, HahnSeries.single_zero_one, one_mul]⟩
    · rintro ⟨h, rfl⟩
      exact fun m hm => coeff_ofPowerSeries_mul_eq_zero _
        (fun d hd => HahnSeries.coeff_single_of_ne (by omega)) hm
  have hσ : ∀ h : k⟦X⟧, discAut u (ofPowerSeriesAlgHom k k h * HahnSeries.single q 1) =
      ofPowerSeriesAlgHom k k (powerSeriesDiscAut u h * (u ^ q : k⟦X⟧ˣ)) *
        HahnSeries.single q 1 := fun h => by
    rw [map_mul, discAut_ofPowerSeries, discAut_single, map_mul]
    ring
  rw [hmul, hmul]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨(powerSeriesDiscAut u).symm (h * (u ^ (-q) : k⟦X⟧ˣ)), (discAut u).injective ?_⟩
    rw [hσ, AlgEquiv.apply_symm_apply, ← hh, mul_assoc, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, mul_one]
  · rintro ⟨h, rfl⟩
    exact ⟨_, (hσ h).symm⟩

/-- The inverse of such a substitution is one. -/
theorem exists_discAut_discAut : ∃ v : k⟦X⟧ˣ, ∀ f, discAut u (discAut v f) = f := by
  have h1 := isUnit_coeff_one_X_mul u
  obtain ⟨v, hv⟩ : ∃ v : k⟦X⟧ˣ, X * (v : k⟦X⟧) = (X * (u : k⟦X⟧)).substInvOfIsUnit h1 := by
    obtain ⟨v, hv⟩ := X_dvd_iff.2 (constantCoeff_substInvOfIsUnit (X * (u : k⟦X⟧)) h1)
    have h : IsUnit (constantCoeff v) := by
      have := congrArg (coeff 1) hv
      rw [coeff_one_substInvOfIsUnit] at this
      have h2 : coeff 1 (X * v) = constantCoeff v := by simp
      exact (this.trans h2) ▸ (h1.unit⁻¹).isUnit
    exact ⟨(isUnit_iff_constantCoeff.2 h).unit, hv.symm⟩
  have hps : ∀ f, powerSeriesDiscAut u (powerSeriesDiscAut v f) = f := fun f => by
    rw [powerSeriesDiscAut_apply v, hv]
    refine Eq.trans (congrArg _ ?_) ((powerSeriesDiscAut u).apply_symm_apply f)
    exact (congrFun (coe_substAlgHom (HasSubst.substInvOfIsUnit _ h1)) f).symm
  refine ⟨v, fun f => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k⟦X⟧) f
  have h : ∀ a : k⟦X⟧, discAut u (discAut v (algebraMap k⟦X⟧ (LaurentSeries k) a)) =
      algebraMap k⟦X⟧ (LaurentSeries k) a := fun a =>
    ((congrArg _ (discAut_ofPowerSeries v a)).trans (discAut_ofPowerSeries u _)).trans
      (congrArg _ (hps a))
  rw [map_div₀, map_div₀, h, h]

variable {n N : ℕ}

/-- **A substitution carries the window of a lattice to that of the substituted lattice.** -/
theorem mem_span_truncatedColumn_discAut {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (h : A * A' = 1) (h' : A' * A = 1) (hA : ∀ i j, A i j ∈ degreeGE (-N : ℤ))
    (hA' : ∀ i j, A' i j ∈ degreeGE (-N : ℤ)) {y : Fin n × Fin (2 * N) → k} :
    truncate N (fun i => discAut u (windowVec N y i)) ∈
        Submodule.span k (Set.range (truncatedColumn N (A.map (discAut u)))) ↔
      y ∈ Submodule.span k (Set.range (truncatedColumn N A)) := by
  have hmap : ∀ {B C : Matrix (Fin n) (Fin n) (LaurentSeries k)}, B * C = 1 →
      B.map (discAut u) * C.map (discAut u) = 1 := fun {B C} hBC => by
    rw [← Matrix.map_mul, hBC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hdeg : ∀ {B : Matrix (Fin n) (Fin n) (LaurentSeries k)},
      (∀ i j, B i j ∈ degreeGE (-N : ℤ)) → ∀ i j, B.map (discAut u) i j ∈ degreeGE (-N : ℤ) :=
    fun hB i j => (discAut_mem_degreeGE_iff u).2 (hB i j)
  rw [mem_span_truncatedColumns_iff (hmap h) (hmap h') (hdeg hA) (hdeg hA'),
    mem_span_truncatedColumns_iff h h' hA hA']
  set v : Fin n → LaurentSeries k := fun i => discAut u (windowVec N y i) with hv
  have hvb : v ∈ bound (-N : ℤ) := fun i =>
    (discAut_mem_degreeGE_iff u).2 (windowVec_mem_bound y i)
  have h1 := mulVec_mem_bound (hdeg hA') (q := 0) (by omega) (sub_windowVec_truncate_mem hvb)
  have h2 : A'.map (discAut u) *ᵥ v = fun i => discAut u ((A' *ᵥ windowVec N y) i) :=
    funext fun i => by simp [hv, Matrix.mulVec, dotProduct]
  have h3 : A'.map (discAut u) *ᵥ v ∈ bound 0 ↔ A' *ᵥ windowVec N y ∈ bound 0 := by
    rw [h2]
    exact forall_congr' fun i => discAut_mem_degreeGE_iff u
  rw [← h3]
  rw [Matrix.mulVec_sub] at h1
  exact ⟨fun h4 => by simpa using add_mem h1 h4, fun h4 => by simpa using sub_mem h4 h1⟩

end SatakeTheory.AutDisc

end
