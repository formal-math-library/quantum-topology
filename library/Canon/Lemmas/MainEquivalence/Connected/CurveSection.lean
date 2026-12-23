/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Connected.TorusOrders
import Canon.Lemmas.FurtherProofs.CurveTorsor.AffineCurve

/-!
# Torsors under semisimple groups on affine curves are trivial

A torsor on a smooth affine curve over an algebraically closed field has a section over the function
field. It differs from sections over the formal discs by loops. A torus point makes the types of
these loops sums of coroots, and then a product of root elements moves the section to one without
poles.

## Main results

* `HopfAlgebra.CellDatum.exists_section_of_forall_exists_act_eq`
* `HopfAlgebra.CellDatum.exists_section_of_charZero`: **torsors under a semisimple group on a smooth
  affine curve have sections.**
-/

noncomputable section

open IsDedekindDomain LaurentSeries WithConv
open AlgebraicGeometry (LoopGroup ArcGroup)
open Multiplicative (ofAdd)
open scoped PowerSeries

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) {A K : Type u} [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Field K] [Algebra A K] [Algebra k K] [IsScalarTower k A K] [IsFractionRing A K]
  {φ : HeightOneSpectrum A → (A →ₐ[k] k⟦X⟧)}
  (hφ : ∀ v (n : ℕ) a, PowerSeries.X ^ n ∣ φ v a ↔ a ∈ v.asIdeal ^ n)
  {ψ : HeightOneSpectrum A → (K →ₐ[k] LaurentSeries k)}
  (hψ : ∀ v a, ψ v (algebraMap A K a) = ofPowerSeriesAlgHom k k (φ v a)) (T : AffineTorsor k H A)

include hφ hψ in
/-- A torsor with a section over the function field that products of root elements move to sections
over all formal discs has a section. -/
theorem exists_section_of_forall_exists_act_eq (s : T.A →ₐ[A] K)
    (hs : ∀ v, ∃ e ∈ D.elementary (LaurentSeries k), ∃ t : T.A →ₐ[k] k⟦X⟧,
      T.isAlgebraCoaction.act ((ψ v).comp (s.restrictScalars k))
        (e : WithConv (H →ₐ[k] LaurentSeries k)) = (ofPowerSeriesAlgHom k k).comp t) :
    Nonempty (T.A →ₐ[A] A) := by
  classical
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have := T.isTorsor.finitePresentation
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  -- the section has a common denominator
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType A T.A).out
  obtain ⟨⟨b, hb⟩, hbS⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (S.image s)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).2 (IsFractionRing.injective A K)
  obtain ⟨g, i, -, hgi⟩ := CurveTorsor.exists_algHom_away_of_mul s hS hb0 fun x hx => by
    obtain ⟨a, ha⟩ := hbS (s x) (Finset.mem_image_of_mem s hx)
    exact ⟨a, ha.trans (Algebra.smul_def b (s x))⟩
  let ψ' (v : {v : HeightOneSpectrum A // b ∈ v.asIdeal}) :
      Localization.Away b →ₐ[k] LaurentSeries k := (ψ v).comp (i.restrictScalars k)
  have hψ' (v) (a : A) : ψ' v (algebraMap A _ a) = j (φ v a) := by
    rw [← hψ]
    exact congrArg (ψ v) (i.commutes a)
  have hfin : {v : HeightOneSpectrum A | b ∈ v.asIdeal}.Finite := by
    simpa [Ideal.dvd_span_singleton] using
      Ideal.finite_factors (I := Ideal.span {b}) (by simpa using hb0)
  have : Finite {v : HeightOneSpectrum A // b ∈ v.asIdeal} := hfin
  -- a point that approximates the loops
  choose e he t ht using hs
  obtain ⟨γ, -, hγ⟩ := D.exists_approximation_conj ψ'
    (exists_away_sub_mem_degreeGE (φ := fun v : {v // b ∈ HeightOneSpectrum.asIdeal v} => φ v)
      (fun v => MainEquivalence.map_ne_zero_of_expansion hφ v hb0)
      (fun v => by simpa using (hφ v 1 b).2 (by rw [pow_one]; exact v.2))
      (fun f n => by
        obtain ⟨a, ha⟩ := MainEquivalence.exists_forall_pow_dvd_sub hφ hfin
          (fun v => if h : b ∈ v.asIdeal then f ⟨v, h⟩ else 0) n
        exact ⟨a, fun v => by simpa [v.2] using ha v v.2⟩) hψ')
    (h := fun v => e v) (fun v => he v) 1
  choose κ hκ using hγ
  replace hκ (v) : pointsMap k H (ψ' v) γ = e v * ArcGroup.toLoopGroup k H k (κ v) := by
    rw [hκ]
    simp
  -- the section moved by this point has no poles
  let s' : T.A →ₐ[k] Localization.Away b :=
    hP.act (g.restrictScalars k) (γ : WithConv (H →ₐ[k] Localization.Away b))
  have hs' (a : A) : s' (algebraMap A T.A a) = algebraMap A _ a :=
    (hP.act_algebraMap T.isTorsor.isInvariantOver _ _ a).trans (g.commutes a)
  have hreg (v) : (ψ' v).comp s' = j.comp (hP.act (t v) (κ v : WithConv (H →ₐ[k] k⟦X⟧))) := by
    have h₁ : (ψ' v).comp (g.restrictScalars k) = (ψ v).comp (s.restrictScalars k) :=
      AlgHom.ext fun a => congrArg (ψ v) (hgi a)
    have h₂ := hP.act_act ((ψ v).comp (s.restrictScalars k))
      (e v : WithConv (H →ₐ[k] LaurentSeries k))
      (ArcGroup.toLoopGroup k H k (κ v) : WithConv (H →ₐ[k] LaurentSeries k))
    rw [← Units.val_mul, ← hκ, ht] at h₂
    refine (hP.comp_act (ψ' v) _ _).trans ?_
    rw [h₁]
    exact h₂.symm.trans (hP.comp_act j (t v) _).symm
  have hrange (z) : ∃ a, algebraMap A _ a = s' z := by
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers b) (s' z)
    obtain ⟨c, rfl⟩ := MainEquivalence.pow_dvd_of_forall_dvd hφ hb0 (a := a) (n := n) fun v hv =>
      ⟨hP.act (t v) (κ ⟨v, hv⟩ : WithConv (H →ₐ[k] k⟦X⟧)) z, hj <| by
        rw [← hψ' ⟨v, hv⟩, ← ha, map_mul, hψ', mul_comm, map_mul j, map_pow, map_pow]
        exact congrArg _ (DFunLike.congr_fun (hreg ⟨v, hv⟩) z)⟩
    refine ⟨c, (IsLocalization.map_units (Localization.Away b)
      (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)).mul_left_injective ?_⟩
    show algebraMap A _ c * algebraMap A _ (b ^ n) = s' z * algebraMap A _ (b ^ n)
    rw [ha, ← map_mul, mul_comm]
  have hinj : Function.Injective (algebraMap A (Localization.Away b)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb0)
  choose r hr using hrange
  exact ⟨{
    toFun := r
    map_one' := hinj (by rw [hr, map_one, map_one])
    map_mul' := fun z w => hinj (by rw [hr, map_mul, map_mul, hr, hr])
    map_zero' := hinj (by rw [hr, map_zero, map_zero])
    map_add' := fun z w => hinj (by rw [hr, map_add, map_add, hr, hr])
    commutes' := fun a => hinj (by rw [hr, hs']; rfl) }⟩

omit [Algebra.FiniteType k H] [IsDedekindDomain A] [IsFractionRing A K] in
include hφ hψ in
/-- A section where `b ≠ 0` differs from sections over the formal discs by products of root elements
and translations, and only at the zeros of `b`. -/
theorem exists_act_mul_tpow_eq [IsAlgClosed k] [Algebra.Smooth k H] [Module.Finite ℤ X] {b : A}
    (s : T.A →ₐ[A] Localization.Away b) (i : Localization.Away b →ₐ[A] K)
    (v : HeightOneSpectrum A) :
    ∃ e ∈ D.elementary (LaurentSeries k), ∃ (y : Y) (t : T.A →ₐ[k] k⟦X⟧),
      T.isAlgebraCoaction.act ((ψ v).comp ((i.comp s).restrictScalars k))
        ((e * D.tpow (ofAdd y) : LoopGroup k H k) : WithConv (H →ₐ[k] LaurentSeries k)) =
          (ofPowerSeriesAlgHom k k).comp t ∧ (b ∉ v.asIdeal → y = 0) := by
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := ofPowerSeriesAlgHom k k
  let x : T.A →ₐ[k] LaurentSeries k := (ψ v).comp ((i.comp s).restrictScalars k)
  by_cases hv : b ∈ v.asIdeal
  · obtain ⟨t, ht⟩ := T.exists_section_disc (φ v)
    have hxt (a : A) : x (algebraMap A T.A a) = j.comp t (algebraMap A T.A a) := by
      refine (congrArg (ψ v) ((i.comp s).commutes a)).trans ?_
      rw [hψ]
      exact congrArg j (ht a).symm
    let g : LoopGroup k H k := .ofAlgHom k H (T.isTorsor.translation x (j.comp t) hxt).ofConv
    have hg : hP.act x (g : WithConv (H →ₐ[k] LaurentSeries k)) = j.comp t :=
      T.isTorsor.act_translation x (j.comp t) hxt
    obtain ⟨e, he, y, a, h⟩ := D.exists_eq_mul_tpow_mul g
    refine ⟨e, he, y, hP.act t ((a⁻¹ : ArcGroup k H k) : WithConv (H →ₐ[k] k⟦X⟧)), ?_,
      fun h' => (h' hv).elim⟩
    have h₁ := hP.act_act x (g : WithConv (H →ₐ[k] LaurentSeries k))
      ((ArcGroup.toLoopGroup k H k a⁻¹ : LoopGroup k H k) : WithConv (H →ₐ[k] LaurentSeries k))
    rw [← Units.val_mul, hg, h, map_inv, mul_inv_cancel_right, ← map_inv] at h₁
    exact h₁.symm.trans (hP.comp_act j t _).symm
  · have hu : IsUnit (φ v b) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h
      exact hv (by simpa using (hφ v 1 b).1 (by simpa using PowerSeries.X_dvd_iff.2 h))
    let φ' : Localization.Away b →ₐ[k] k⟦X⟧ := IsLocalization.liftAlgHom (M := .powers b)
      (f := φ v) fun ⟨_, n, hn⟩ => by
        subst hn
        simpa using hu.pow n
    have hφ' : ((ψ v).comp (i.restrictScalars k) : Localization.Away b →+* LaurentSeries k) =
        (j.comp φ' : Localization.Away b →+* LaurentSeries k) :=
      IsLocalization.ringHom_ext (.powers b) <| RingHom.ext fun a =>
        (congrArg (ψ v) (i.commutes a)).trans
          ((hψ v a).trans (congrArg j (IsLocalization.lift_eq _ a).symm))
    refine ⟨1, one_mem _, 0, φ'.comp (s.restrictScalars k), ?_, fun _ => rfl⟩
    rw [ofAdd_zero, map_one, mul_one, Units.val_one, hP.act_one]
    exact AlgHom.ext fun a => DFunLike.congr_fun hφ' (s a)

/-- **Torsors under a semisimple group on a smooth affine curve have sections.** -/
theorem exists_section_of_charZero [CharZero k] [IsAlgClosed k]
    [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]
    [Module.Finite ℤ X] [Algebra.FiniteType k A] {n : ℕ} (hn : n ≠ 0)
    (hD : ∀ y, n • y ∈ Submodule.span ℤ (Set.range D.P.coroot)) :
    Nonempty (T.A →ₐ[A] A) := by
  have : Algebra.Smooth k H := smooth_of_charZero
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  obtain ⟨b, hb, ⟨s₀⟩⟩ := CurveTorsor.exists_section_away T
  let K := FractionRing A
  choose φ hφ using exists_expansion (k := k) (A := A)
  have hψ (v : HeightOneSpectrum A) : ∃ ψ : K →ₐ[k] LaurentSeries k,
      ∀ a, ψ (algebraMap A K a) = j (φ v a) :=
    ⟨IsLocalization.liftAlgHom (M := nonZeroDivisors A) (f := j.comp (φ v)) fun a =>
      isUnit_iff_ne_zero.2 fun h => MainEquivalence.map_ne_zero_of_expansion hφ v
        (nonZeroDivisors.ne_zero a.2) (hj (h.trans (map_zero j).symm)), IsLocalization.lift_eq _⟩
  choose ψ hψ using hψ
  let i : Localization.Away b →ₐ[A] K := IsLocalization.liftAlgHom (M := .powers b)
    (f := Algebra.ofId A K) fun ⟨_, n, hn⟩ => by
      subst hn
      exact isUnit_iff_ne_zero.2 fun h => pow_ne_zero n hb
        (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  choose e he y t ht hy using D.exists_act_mul_tpow_eq hφ hψ T s₀ i
  have hfin : {v : HeightOneSpectrum A | b ∈ v.asIdeal}.Finite := by
    simpa [Ideal.dvd_span_singleton] using
      Ideal.finite_factors (I := Ideal.span {b}) (by simpa using hb)
  obtain ⟨θ, hθ⟩ := D.exists_tor_eq_tpow_mul (K := K) hφ hψ (n := n) (by exact_mod_cast hn)
    (hfin.subset fun v (hv : y v ≠ 0) => by_contra fun h => hv (hy v h))
  let s : T.A →ₐ[k] K := (i.comp s₀).restrictScalars k
  refine D.exists_section_of_forall_exists_act_eq hφ hψ T
    { hP.act s (D.tor θ : WithConv (H →ₐ[k] K)) with
      commutes' := fun a => (hP.act_algebraMap T.isTorsor.isInvariantOver _ _ a).trans
        ((i.comp s₀).commutes a) } fun v => ?_
  obtain ⟨y', c, hc, h⟩ := hθ v
  obtain ⟨a, rfl⟩ := D.torusArcs_le_range hc
  let τ : LoopGroup k H k := D.tor ((ψ v : K →* LaurentSeries k).comp θ)
  let q : LoopGroup k H k := D.tpow (ofAdd (n • y'))
  have hq : q ∈ D.elementary (LaurentSeries k) := D.tpow_mem_elementary (hD y')
  have he' : τ⁻¹ * e v * τ ∈ D.elementary (LaurentSeries k) := by
    have h₁ := D.tor_mul_mul_inv_mem_elementary
      (((ψ v : K →* LaurentSeries k).comp θ).comp invMonoidHom) (he v)
    rwa [← D.inv_tor, inv_inv] at h₁
  have hτ : τ * (τ⁻¹ * e v * τ * q⁻¹) =
      e v * D.tpow (ofAdd (y v)) * ArcGroup.toLoopGroup k H k a := by
    have h₁ : q * ArcGroup.toLoopGroup k H k a * q⁻¹ = _ := D.tpow_torusArcs (n • y') hc
    have h₂ : τ = D.tpow (ofAdd (y v)) * (q * ArcGroup.toLoopGroup k H k a) := by
      rw [← mul_assoc, ← map_mul, ← ofAdd_add]
      exact h
    rw [mul_assoc, mul_assoc, mul_inv_cancel_left, h₂]
    simp only [mul_assoc]
    rw [← mul_assoc q, h₁]
  refine ⟨_, mul_mem he' (inv_mem hq), hP.act (t v) (a : WithConv (H →ₐ[k] k⟦X⟧)), ?_⟩
  have h₁ : (ψ v).comp (hP.act s (D.tor θ : WithConv (H →ₐ[k] K))) =
      hP.act ((ψ v).comp s) (τ : WithConv (H →ₐ[k] LaurentSeries k)) := by
    rw [show τ = pointsMap k H (ψ v) (D.tor θ) from (D.map_tor (ψ v) θ).symm]
    exact hP.comp_act (ψ v) s (D.tor θ : WithConv (H →ₐ[k] K))
  have h₂ := hP.act_act ((ψ v).comp s) (τ : WithConv (H →ₐ[k] LaurentSeries k))
    ((τ⁻¹ * e v * τ * q⁻¹ : LoopGroup k H k) : WithConv (H →ₐ[k] LaurentSeries k))
  have h₃ := hP.act_act ((ψ v).comp s)
    ((e v * D.tpow (ofAdd (y v)) : LoopGroup k H k) : WithConv (H →ₐ[k] LaurentSeries k))
    (ArcGroup.toLoopGroup k H k a : WithConv (H →ₐ[k] LaurentSeries k))
  rw [← h₁, ← Units.val_mul, hτ] at h₂
  rw [← Units.val_mul, ht v] at h₃
  exact h₂.trans (h₃.symm.trans (hP.comp_act j (t v) _).symm)

end HopfAlgebra.CellDatum

end
