/-
Spherical flag surfaces are simply connected.
-/
import Canon.Lemmas.LinkPoly.Contraction
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.EvenExact
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Spherical flag surfaces

On a finite flag surface all of whose components are spheres every cocycle in a group is exact,
first for finite commutative groups and so, as exactness modulo two suffices, for all groups.
Exchanging points and polygons keeps spheres, so a translation of the polygons that comes from
positions of the points is the difference of a sheet on the flags and the lifted classes are
finite.  A surface with an infinite class in its lift is therefore not spherical.

## Main results

* `NormalSurfaces.FlagMove.IsSpherical.isExactSurface`: spherical surfaces are exact.
* `NormalSurfaces.FlagMove.IsSpherical.finite_liftClass`: their lifted classes are finite.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove.IsSpherical

variable {Φ : Type} [Finite Φ] {r₀ r₁ r₂ : Perm Φ}

/-- **Spherical surfaces are exact.** -/
theorem isExactSurface (h : IsFlagSurface r₀ r₁ r₂) (hs : IsSpherical r₀ r₁ r₂) :
    Haken.IsExactSurface r₀ r₁ r₂ := by
  refine Haken.isExactSurface_of_exponent_two h fun H _ hH F hF₁ hF₂ => ?_
  -- the finitely many values generate a finite group
  let K := AddSubgroup.closure (Set.range fun φ => Additive.ofMul (F φ))
  have : Finite K := by
    have hfg : AddGroup.FG K := (AddGroup.fg_iff_addSubgroup_fg _).2
      ((AddSubgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩)
    refine AddCommGroup.finite_of_fg_isAddTorsion K fun k => ?_
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, two_nsmul]
    exact congrArg Additive.ofMul (hH (Additive.toMul (k : Additive H)))
  let f : Φ → K := fun φ => ⟨Additive.ofMul (F φ), AddSubgroup.subset_closure ⟨φ, rfl⟩⟩
  let c : Φ → K := fun φ => f (r₀ φ) - f φ
  have hf₁ : ∀ φ, f (r₁ φ) = f φ := fun φ => Subtype.ext (congrArg Additive.ofMul (hF₁ φ))
  have hc : IsCochain r₀ r₂ c := by
    refine ⟨fun φ => by simp [c, h.invol₀], fun φ => Subtype.ext (Additive.toMul.injective ?_)⟩
    have e := hF₂ φ
    rw [mul_comm, mul_comm (F φ)⁻¹] at e
    simpa [c, f, sub_eq_add_neg] using e
  have hcl : FlagSurface.IsClosed r₀ r₁ c := fun φ s s' e => by
    have hle : circleSetoid (liftPerm r₀ c) (liftPerm r₁ (0 : Φ → K)) ≤
        Setoid.ker fun z : Φ × K => z.2 - f z.1 :=
      circleSetoid_le (fun z => by simp [Setoid.ker_def, c]; abel) fun z => by
        simp [Setoid.ker_def, hf₁]
    exact sub_left_inj.1 (hle e)
  obtain ⟨P, hP₁, hP₂, hP⟩ := hs.exists_potential h hc hcl
  refine ⟨fun φ => Additive.toMul (P φ : Additive H), fun φ => by simp only [hP₁],
    fun φ => by simp only [hP₂], fun φ => ?_⟩
  have e := congrArg (fun k : K => Additive.toMul (k : Additive H)) (hP φ)
  simp only [c, f, sub_eq_add_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, toMul_add,
    toMul_neg, toMul_ofMul] at e
  rw [mul_comm, ← e, mul_comm]

omit [Finite Φ] in
/-- Exchanging points and polygons keeps spheres. -/
theorem dual (hs : IsSpherical r₀ r₁ r₂) : IsSpherical r₂ r₁ r₀ := by
  have e : flagSetoid r₂ r₁ r₀ = flagSetoid r₀ r₁ r₂ := by
    rw [flagSetoid, flagSetoid, Contraction.circleSetoid_comm r₂,
      Contraction.circleSetoid_comm r₁ r₀, sup_comm]
  unfold IsSpherical defect eulerChar at *
  rw [e, Contraction.numCircles_comm r₁ r₀, Contraction.numCircles_comm r₂ r₀,
    Contraction.numCircles_comm r₂ r₁]
  omega

/-- **The lifted classes of a spherical surface are finite.** -/
theorem finite_liftClass (h : IsFlagSurface r₀ r₁ r₂) (hs : IsSpherical r₀ r₁ r₂) {G : Type}
    [Group G] {shift U : Φ → G} (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹)
    (hUτ : ∀ φ, U (r₁ φ) = U φ) (hshift : ∀ φ, shift (r₀ φ) = shift φ) {Ψ : Type*}
    {s₀ s₁ s₂ : Perm Ψ} (π : Ψ → Φ × G) (hπ : Function.Injective π)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1)) (ψ : Ψ) :
    {ψ' | flagSetoid s₀ s₁ s₂ ψ ψ'}.Finite := by
  have hd : IsFlagSurface r₂ r₁ r₀ :=
    { invol₀ := h.invol₂
      invol₁ := h.invol₁
      invol₂ := h.invol₀
      ne₀ := h.ne₂
      ne₁ := h.ne₁
      ne₂ := h.ne₀
      comm := fun φ => (h.comm φ).symm
      ne₀₂ := fun φ e => h.ne₀₂ φ e.symm }
  have hc : ∀ φ, (U φ)⁻¹⁻¹ * (U (r₂ φ))⁻¹ = shift φ := fun φ => by rw [inv_inv, hU]
  obtain ⟨P, hP₁, hP₀, hP⟩ := isExactSurface hd hs.dual G (fun φ => (U φ)⁻¹)
    (fun φ => by rw [hUτ]) fun φ => by rw [hc, hc, hshift]
  have hle : flagSetoid s₀ s₁ s₂ ≤ Setoid.ker fun ψ => (π ψ).2 * (P (π ψ).1)⁻¹ :=
    flagSetoid_le (fun ψ => by simp [Setoid.ker_def, h₀, hP₀])
      (fun ψ => by simp [Setoid.ker_def, h₁, hP₁]) fun ψ => by
      have e := (hP (π ψ).1).trans (hc _)
      rw [Setoid.ker_def, h₂]
      simp only [← e]
      group
  refine (Set.finite_range fun φ => (φ, (π ψ).2 * (P (π ψ).1)⁻¹ * P φ)).preimage
    hπ.injOn |>.subset fun ψ' hψ' => ⟨(π ψ').1, ?_⟩
  exact Prod.ext rfl (by
    show (π ψ).2 * (P (π ψ).1)⁻¹ * P (π ψ').1 = (π ψ').2
    rw [show (π ψ).2 * (P (π ψ).1)⁻¹ = (π ψ').2 * (P (π ψ').1)⁻¹ from hle hψ',
      inv_mul_cancel_right])

end NormalSurfaces.FlagMove.IsSpherical
