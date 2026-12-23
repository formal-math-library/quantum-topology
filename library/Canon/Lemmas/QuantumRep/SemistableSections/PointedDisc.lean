/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.SemistableSections.Coordinate
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered

/-!
# The disc of the marked point on the half-plane

A smooth projective curve that is covered by the upper half-plane has two charts the first of which
is the complement of the image of `i`.  The functions on the overlap are functions on the
half-plane.  Their expansions in powers of `z - i` become those in powers of a uniformiser by a
change of variable.

## Main results

* `UnitaryBundles.exists_isRegularOffOrbit_iff`: the functions on the first chart.
* `UnitaryBundles.exists_isPointed_disc`: the charts, the disc and the change of variable.
-/

noncomputable section

open Filter UpperHalfPlane CategoryTheory AlgebraicGeometry CurveField CurveField.Complex
open ClassicalLanglands.Picard FlatConnection LaszloLoops QuantumRep.SUn
open FurtherProofs.LaszloSection StackVerlinde.Bridge
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {P : ℂ → Surface (RationalFunctions X)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {C : TwoChartCover X.hom}

/-- The values of a function on the overlap are those of a rational function. -/
theorem Cover.IsInduced.apply [Nonempty C.U₀] [Nonempty (C.U₀ ⊓ C.U₁ : X.left.Opens)]
    {U : Cover (mirrorHom h) C.toTwoChartCurve} (hU : U.IsInduced P) (z : {z // z ∉ U.D₀ ∪ U.D₁})
    (a : Γ(X.left, C.U₀ ⊓ C.U₁)) : U.v z a = value (P z.1) (toRational (C.U₀ ⊓ C.U₁) a) := by
  have hmem (b : Γ(X.left, C.U₀)) : toRational C.U₀ b ∈ (P z.1).place.ring :=
    toRational_mem (not_not.1 fun hz => z.2 (.inl ((hU.mem_iff₀ z.1).2 hz))) b
  have hv' (b : Γ(X.left, C.U₀)) :
      U.v z (C.toTwoChartCurve.i₀ b) = value (P z.1) (toRational C.U₀ b) :=
    (U.apply_i₀ z b).trans (hU.apply₀ _ b)
  have ht0 : value (P z.1) (toRational C.U₀ C.t) ≠ 0 := fun h => by
    have h1 := congrArg (U.v z) C.toTwoChartCurve.mul_eq_one
    rw [map_mul, map_one] at h1
    exact one_ne_zero (h1.symm.trans (mul_eq_zero_of_left ((hv' C.t).trans h) _))
  have ht : toRational C.U₀ C.t ≠ 0 ∧ ord (P z.1).place (toRational C.U₀ C.t) = 0 := by
    have h1 := mt (value_eq_zero_iff (hmem C.t)).2 ht0
    push Not at h1
    exact ⟨h1.1, h1.2.antisymm ((mem_ring_iff _ h1.1).1 (hmem C.t))⟩
  obtain ⟨n, b, hb⟩ := C.toTwoChartCurve.exists_pow₀ a
  have h1 : toRational C.U₀ b = toRational C.U₀ C.t ^ (n : ℤ) * toRational (C.U₀ ⊓ C.U₁) a := by
    refine (toRational_map inf_le_left b).symm.trans ((congrArg (toRational (C.U₀ ⊓ C.U₁))
      hb).trans ((map_mul (toRational (C.U₀ ⊓ C.U₁)) _ a).trans (congrArg (· * _) ?_)))
    exact (map_pow (toRational (C.U₀ ⊓ C.U₁)) _ n).trans ((congrArg (· ^ n)
      (toRational_map inf_le_left C.t)).trans (zpow_natCast _ n).symm)
  have h2 : toRational (C.U₀ ⊓ C.U₁) a =
      toRational C.U₀ C.t ^ (-n : ℤ) * toRational C.U₀ b := by
    rw [h1, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ ht.1)]
  have h3 : value (P z.1) (toRational C.U₀ b) =
      value (P z.1) (toRational C.U₀ C.t) ^ n * U.v z a :=
    (hv' b).symm.trans ((congrArg (U.v z) hb).trans ((map_mul (U.v z) _ _).trans
      (congrArg (· * _) ((map_pow (U.v z) _ n).trans (congrArg (· ^ n) (hv' C.t))))))
  rw [h2, value_mul (mem_ring_of_ord_nonneg _ (by rw [ord_zpow, ht.2, mul_zero])) (hmem b),
    value_zpow ht.1 ht.2, zpow_neg, zpow_natCast]
  exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n ht0)).2 h3.symm

/-- **The functions regular off the orbit of `i`** are those on the first chart. -/
theorem exists_isRegularOffOrbit_iff [Nonempty C.U₀] (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) (hx : P Complex.I = ratPlace x)
    (hC : C.U₀ = puncture x) (c : LaurentSeries ℂ) :
    (∃ f, IsRegularOffOrbit (mirrorMarking h) f ∧
        c.IsExpansionAtZero fun s => f (Complex.I + s)) ↔
      ∃ a : Γ(X.left, C.U₀),
        c.IsExpansionAtZero fun s => value (P (Complex.I + s)) (toRational C.U₀ a) := by
  obtain ⟨Q, hpt, hco⟩ := hP.exists_insertionData Unit
  have hr : Set.range Q.point = {P Complex.I} := by rw [Set.range_unique, hpt]
  have hmem (y : Surface (RationalFunctions X)) :
      (closedPoint y : X.left) ∈ C.U₀ ↔ y ∉ Set.range Q.point := by
    rw [hC, closedPoint_mem_puncture_iff, ← hx, hr, Set.mem_singleton_iff]
  rw [← hP.mem_expansions_iff (mirrorMarking_centre hh) hpt (.of_forall hco) fun _ => c]
  constructor
  · rintro ⟨F, hF, hc⟩
    obtain ⟨k, hk⟩ := exists_forall_value_eq (U := (Set.range Q.point)ᶜ) (by simp [hr])
      (Q.meromorphicOn_of_expansion hF hc) fun y hy => (hF y hy).continuousAt
    obtain ⟨a, rfl⟩ := exists_toRational_eq (U := C.U₀) fun y hy => (hk y ((hmem y).1 hy)).1
    refine ⟨a, (hc ()).of_eventuallyEq ?_⟩
    filter_upwards [hP.eventually_notMem_markedOrbit] with s hs
    rw [← hco]
    refine (hk _ fun h => hs.2 ?_).2.symm
    rw [hr, Set.mem_singleton_iff, hco] at h
    exact (hP.eq_iff_mem_markedOrbit ⟨_, hs.1⟩).1 h
  · rintro ⟨a, hc⟩
    refine ⟨(value · (toRational C.U₀ a)), fun y hy =>
      mdifferentiableAt_value (toRational_mem ((hmem y).2 hy) a), fun _ => ?_⟩
    exact hc.of_eventuallyEq (.of_forall fun s => congrArg (value · _) (hco s).symm)

/-- **The disc of the marked point** and the coordinate of the half-plane. -/
theorem exists_isPointed_disc (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) (hx : P Complex.I = ratPlace x)
    (ht : IsUniformizerAt x t) (hC : C.U₀ = puncture x) :
    ∃ (U : Cover (mirrorHom h) C.toTwoChartCurve) (d : ℕ) (E : C.toTwoChartCurve.Disc)
      (σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ) (L : C.toTwoChartCurve.A → LaurentSeries ℂ),
      U.IsPointed d ∧ U.IsInduced P ∧
      (∀ M, ∀ f ∈ LaurentSeries.orderFrom ℂ M, σ f ∈ LaurentSeries.orderFrom ℂ M) ∧
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 ∧
      (∀ a (f : ℂ → ℂ), (∀ z, U.v z a = f z.1) →
        (L a).IsExpansionAtZero fun s => f (Complex.I + s)) ∧ (∀ a, σ (L a) = E.exp a) ∧
      ∀ c : LaurentSeries ℂ, (∃ f, IsRegularOffOrbit (mirrorMarking h) f ∧
        c.IsExpansionAtZero fun s => f (Complex.I + s)) ↔
          ∃ a, L (C.toTwoChartCurve.i₀ a) = c := by
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  obtain ⟨U, hU⟩ := exists_isInduced hg hh hP C
  obtain ⟨E, hE⟩ := exists_disc ht hC
  obtain ⟨σ, hσ, hσ1, hσe⟩ := exists_changeOfVariable hP hx (ord_germToRational ht)
    (isExpansion_laurentExpansion ht)
  have hmer (f : RationalFunctions X) :
      MeromorphicAt (fun s => value (P (Complex.I + s)) f) 0 := by
    have h1 := (hP.meromorphicAt_apply (value · f) I).1 (meromorphicAt_value _ _)
    exact MeromorphicAt.comp_analyticAt (f := (value · f) ∘ P) (g := fun s => Complex.I + s)
      (by simpa using h1) (analyticAt_const.add analyticAt_id)
  choose L hL using fun a : Γ(X.left, C.U₀ ⊓ C.U₁) =>
    LaurentSeries.exists_isExpansionAtZero_of_meromorphicAt (hmer (toRational (C.U₀ ⊓ C.U₁) a))
  refine ⟨U, (-ord (P I).place (toRational C.U₀ C.t)).toNat, E, σ, L, ?_, hU, hσ, hσ1,
    fun a f hf => ?_, fun a => (hσe _ _ (hL a)).trans (hE a).symm, fun c =>
      (exists_isRegularOffOrbit_iff hh hP hx hC c).trans (exists_congr fun a => ?_)⟩
  · set τ := toRational C.U₀ C.t with hτ
    have hy : τ ∉ (P I).place.ring := by
      obtain ⟨y, hy⟩ := exists_toRational_notMem C.transcendental₀
      rwa [coe_I, hx, ← not_not.1 fun h =>
        hy (toRational_mem (hC ▸ (closedPoint_mem_puncture_iff x).2 h) _)]
    have h0 : τ ≠ 0 := fun h => hy (h ▸ zero_mem _)
    rw [mem_ring_iff _ h0, not_le] at hy
    refine ⟨fun z => ?_, by omega, (value · τ) ∘ P, fun z => hU.apply₀ z C.t, ?_⟩
    · rw [hU.mem_iff₀, hC, closedPoint_mem_puncture_iff, not_not, ← hx, ← coe_I, eq_comm]
      exact apply_eq_iff hg hh hP I z
    · rw [← coe_I, ← hP.order_apply, order_value h0, coe_I]
      exact_mod_cast (by omega : ord (P I).place τ = -((-ord (P I).place τ).toNat : ℤ))
  · refine (hL a).of_eventuallyEq ?_
    obtain ⟨S, hS, -, hD⟩ := U.isChart.exists_finite
    have h1 := eventually_notMem (isProperCocompact_mirrorHom hg hh) hS hD I
    rw [← add_zero ((I : ℍ) : ℂ), ← map_add_left_nhdsNE, eventually_map] at h1
    filter_upwards [h1] with s ⟨z, hz, hs⟩
    rw [← coe_I, ← hs]
    exact (hU.apply ⟨z, hz⟩ a).symm.trans (hf ⟨z, hz⟩)
  · have h1 := hL (C.toTwoChartCurve.i₀ a)
    rw [show toRational (C.U₀ ⊓ C.U₁) (C.toTwoChartCurve.i₀ a) = toRational C.U₀ a from
      toRational_map inf_le_left a] at h1
    exact ⟨h1.eq_series, fun h => h ▸ h1⟩

end UnitaryBundles
