import Canon.Lemmas.MainEquivalence.Nilpotency.Residue

/-!
# Linear forms that kill arcs

A covector of a bundle on a curve gives a linear form on the tangent vectors with poles at a point
that kills the integral ones.

## Main results

* `HopfAlgebra.CellDatum.exists_smul_eq_integral`: tangent vectors have finite order.
* `HopfAlgebra.CellDatum.baseChange_eq_zero`: forms over larger algebras.
* `HopfAlgebra.CellDatum.eq_of_forall_single`: the values on constant vectors with a pole.
-/

noncomputable section

universe u

open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

/-- Multiples of integral tangent vectors by power series are integral. -/
theorem smul_integral {k H A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    [Algebra k A] (p : A⟦X⟧) (v : tangentSpace k H A⟦X⟧) :
    (HahnSeries.ofPowerSeries ℤ A p : A⸨X⸩) • integral v = integral (p • v) := by
  rw [integral, integral, tangentBaseChange_smul]
  rfl

open LaurentSeries in
/-- Base change of integral tangent vectors. -/
theorem tangentBaseChange_integral {k H A B : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (v : tangentSpace k H A⟦X⟧) : tangentBaseChange (mapCoeffAlgHom f) (integral v) =
      integral (tangentBaseChange (PowerSeries.mapAlgHom f) v) := by
  have h : (mapCoeffAlgHom f).comp (ofPowerSeriesAlgHom k A) =
      (ofPowerSeriesAlgHom k B).comp (PowerSeries.mapAlgHom f) :=
    AlgHom.ext fun p => HahnSeries.ext (funext fun n => by
      change f ((HahnSeries.ofPowerSeries ℤ A p).coeff n) =
        (HahnSeries.ofPowerSeries ℤ B _).coeff n
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      split_ifs
      · exact map_zero f
      · simp [PowerSeries.mapAlgHom_apply])
  exact congrArg (tangentBaseChange · v) h

namespace CellDatum

variable {k H : Type u} {ι Λ Y A B : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) [Finite ι] [Module.Finite ℤ Λ]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

include D in
/-- Tangent vectors with poles have finite order. -/
theorem exists_smul_eq_integral (w : tangentSpace k H A⸨X⸩) :
    ∃ (n : ℕ) (v : tangentSpace k H A⟦X⟧),
      (HahnSeries.ofPowerSeries ℤ A (PowerSeries.X ^ n) : A⸨X⸩) • w = integral v := by
  have hw := (D.span_tangentBaseChange A⸨X⸩).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | zero => exact ⟨0, 0, by simpa using (smul_integral (0 : A⟦X⟧) (0 : tangentSpace k H A⟦X⟧))⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, v, hv⟩ := hx
    obtain ⟨m, w, hw⟩ := hy
    refine ⟨n + m, (PowerSeries.X ^ m : A⟦X⟧) • v + (PowerSeries.X ^ n : A⟦X⟧) • w, ?_⟩
    rw [pow_add, map_mul, smul_add, mul_smul, mul_smul, hw, smul_comm, hv, smul_integral,
      smul_integral]
    exact (tangentBaseChange_add _ _ _).symm
  | smul f x _ hx =>
    obtain ⟨n, v, hv⟩ := hx
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : A⟦X⟧)) f
    refine ⟨n + m, p • v, ?_⟩
    have h₁ : HahnSeries.ofPowerSeries ℤ A (PowerSeries.X ^ m) * f =
        HahnSeries.ofPowerSeries ℤ A p := (mul_comm _ _).trans h
    rw [pow_add, map_mul, mul_smul, ← mul_smul _ f, h₁, smul_comm, hv, smul_integral]
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨0, tangentBaseChange (Algebra.ofId k A⟦X⟧) v, ?_⟩
    simpa using (integral_smul_ofId (1 : A⟦X⟧) v).symm

open LaurentSeries in
include D in
/-- Forms that kill arcs: if all multiples of a vector by power series are killed, then so are those
of its base change. -/
theorem baseChange_eq_zero (f : A →ₐ[k] B) {θ : tangentSpace k H A⸨X⸩ →+ A}
    {θ' : tangentSpace k H B⸨X⸩ →+ B}
    (hθ' : ∀ (c : B) v, θ' ((HahnSeries.C c : B⸨X⸩) • v) = c * θ' v)
    (h₀ : ∀ v, θ' (integral v) = 0)
    (h : ∀ v, θ' (tangentBaseChange (mapCoeffAlgHom f) v) = f (θ v)) {w : tangentSpace k H A⸨X⸩}
    (hw : ∀ p : A⟦X⟧, θ ((HahnSeries.ofPowerSeries ℤ A p : A⸨X⸩) • w) = 0) (p : B⟦X⟧) :
    θ' ((HahnSeries.ofPowerSeries ℤ B p : B⸨X⸩) • tangentBaseChange (mapCoeffAlgHom f) w) = 0 := by
  obtain ⟨n, v, hv⟩ := D.exists_smul_eq_integral w
  induction n generalizing w p with
  | zero =>
    obtain rfl : w = integral v := by simpa using hv
    rw [tangentBaseChange_integral, smul_integral, h₀]
  | succ n ih =>
    have hX : HahnSeries.ofPowerSeries ℤ B PowerSeries.X • tangentBaseChange (mapCoeffAlgHom f) w =
        tangentBaseChange (mapCoeffAlgHom f) (HahnSeries.ofPowerSeries ℤ A PowerSeries.X • w) := by
      rw [tangentBaseChange_smul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_X]
      exact congrArg (· • _) ((HahnSeries.map_single f.toRingHom.toAddMonoidHom.toZeroHom).trans
        (congrArg _ (map_one f))).symm
    have hp := PowerSeries.eq_shift_mul_X_add_const p
    rw [hp, map_add, map_mul, add_smul, mul_smul, hX, map_add, ih, HahnSeries.ofPowerSeries_C, hθ',
      h]
    · have h₁ := hw 1
      rw [map_one, one_smul] at h₁
      rw [h₁, map_zero, mul_zero, add_zero]
    · intro q
      rw [← mul_smul, ← map_mul, hw]
    · rw [← mul_smul, ← map_mul, ← pow_succ, hv]

include D in
/-- **Linear forms that kill arcs** are determined by their values on constant vectors with a
pole. -/
theorem eq_of_forall_single {θ θ' : tangentSpace k H A⸨X⸩ →+ A}
    (hθ : ∀ (c : A) v, θ ((HahnSeries.C c : A⸨X⸩) • v) = c * θ v)
    (hθ' : ∀ (c : A) v, θ' ((HahnSeries.C c : A⸨X⸩) • v) = c * θ' v)
    (h₀ : ∀ v, θ (integral v) = 0) (h₀' : ∀ v, θ' (integral v) = 0)
    (h : ∀ (n : ℤ) (v : tangentSpace k H k),
      θ ((HahnSeries.single n 1 : A⸨X⸩) • tangentBaseChange (Algebra.ofId k A⸨X⸩) v) =
        θ' ((HahnSeries.single n 1 : A⸨X⸩) • tangentBaseChange (Algebra.ofId k A⸨X⸩) v)) :
    θ = θ' := by
  refine AddMonoidHom.ext fun w => ?_
  suffices key : ∀ f : A⸨X⸩, θ (f • w) = θ' (f • w) by simpa using key 1
  have hw := (D.span_tangentBaseChange A⸨X⸩).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul f x _ hx => exact fun g => by rw [smul_smul]; exact hx _
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine DFunLike.congr_fun (f := AddMonoidHom.mk'
      (fun f : A⸨X⸩ => θ (f • tangentBaseChange (Algebra.ofId k A⸨X⸩) v)) fun f g => by
        rw [add_smul, map_add]) (g := AddMonoidHom.mk'
      (fun f : A⸨X⸩ => θ' (f • tangentBaseChange (Algebra.ofId k A⸨X⸩) v)) fun f g => by
        rw [add_smul, map_add]) (LaurentSeries.addMonoidHom_ext (fun f => ?_) fun n a => ?_)
    · rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, ← integral_smul_ofId, h₀, h₀']
    · have ha : (HahnSeries.single (-(n + 1 : ℤ)) a : A⸨X⸩) =
          HahnSeries.C a * HahnSeries.single (-(n + 1 : ℤ)) 1 := by
        simp [HahnSeries.C_apply]
      rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, ha, mul_smul, hθ, hθ', h]

end CellDatum

end HopfAlgebra

end
