/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.BigonCollarFamily
import Canon.Lemmas.Skein.BigonGermValue

/-!
# The values of the collars of an exchange parametrisation

A germ of a tangle of the thickened strip and, for every small width, its collar at the time `1`
have the same values: the collars at the times of `[0, 1]` form a family of germs
(`Skein.Bigon.exists_collarWidth`), and the value is constant along a family of germs.  For the
two systems of an exchange parametrisation (`Skein.Bigon.IsExchangeParam`) this gives the
values of the collars of their clamped germs; the arcs of the second system may be replaced
first by those of any other parametrisation of the same tangle, since the clamped germs of two
parametrisations of one tangle have the same values.

## Main statements

* `Skein.Bigon.exists_forall_isGermValue_collar`: the values of a germ are values of its
  collars of every small width.
* `Skein.Bigon.IsExchangeParam.exists_collar_value`: the values of the collars of the two
  systems of an exchange parametrisation.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R]

/-- **The values of a germ are values of its collars.**  Every small width is a collar width of
the germ, and the collar of this width at the time `1` has the values of the germ. -/
theorem exists_forall_isGermValue_collar {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (w : Rˣ) (b : Bool) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, IsCollarWidth c a δ ∧
      ∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x →
        IsGermValue w b (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) s t x := by
  obtain ⟨δ₀, hpos, hle, hfam⟩ := exists_collarWidth hg.isTangleGermFamily_const
  refine ⟨δ₀, hpos, hle, fun δ hδ => ⟨⟨hδ.1, hδ.2.trans hle, fun δ' hδ' => ?_⟩,
    fun s t x hx => ?_⟩⟩
  · -- the collars of the smaller widths are germs
    exact (hfam (fun _ => δ') (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
      contDiff_const (fun _ => ⟨hδ'.1, hδ'.2.trans hδ.2⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
        fun _ => ⟨le_rfl, zero_le_one⟩).isTangleGerm (u := 0) ⟨le_rfl, zero_le_one⟩
  · -- the family of the collars of the width `δ` at the times of `[0, 1]`
    have hF := hfam (fun _ => δ) Real.smoothTransition (fun _ => 0) contDiff_const
      Real.smoothTransition.contDiff contDiff_const (fun _ => hδ)
      (fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)
      fun _ => ⟨le_rfl, zero_le_one⟩
    have hx0 : IsGermValue w b (fun i => collarClosed (Real.smoothTransition 0) (c i))
        (fun j => collarArc δ (Real.smoothTransition 0) (a j)) s t x := by
      simpa only [Real.smoothTransition.zero, collarClosed_zero, collarArc_zero] using hx
    simpa only [Real.smoothTransition.one] using IsGermValue.of_isTangleGermFamily hF hx0

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ v : ℝ}

/-- **The values of the collars of an exchange parametrisation.**  The values of the clamped
germs of the two systems of an exchange parametrisation are, for every small width, values of
their collars at the time `1`, the arcs of the second system replaced by those of another
parametrisation of the same tangle. -/
theorem IsExchangeParam.exists_collar_value
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v)
    {a₃' : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃')
    (hset : bandSystemSet c₃ a₃' = bandSystemSet c₃ a₃) (w : Rˣ) (b : Bool) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      IsCollarWidth c₁ (clampArc a₁) δ ∧ IsCollarWidth c₃ (clampArc a₃') δ ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c₁ (clampArc a₁) s t x →
        IsGermValue w b (fun i => collarClosed 1 (c₁ i))
          (fun j => collarArc δ 1 (clampArc a₁ j)) s t x) ∧
      ∀ (s t : List ℤˣ) (x : R), IsGermValue w b c₃ (clampArc a₃) s t x →
        IsGermValue w b (fun i => collarClosed 1 (c₃ i))
          (fun j => collarArc δ 1 (clampArc a₃' j)) s t x := by
  obtain ⟨δ₁, hpos₁, hle₁, h₁⟩ :=
    exists_forall_isGermValue_collar (R := R) hx.strand.param.isTangleGerm_clampArc w b
  obtain ⟨δ₃, hpos₃, -, h₃'⟩ :=
    exists_forall_isGermValue_collar (R := R) h₃.isTangleGerm_clampArc w b
  refine ⟨min δ₁ δ₃, lt_min hpos₁ hpos₃, (min_le_left _ _).trans hle₁, fun δ hδ => ?_⟩
  obtain ⟨hw₁, hv₁⟩ := h₁ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨hw₃, hv₃⟩ := h₃' δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  exact ⟨hw₁, hw₃, hv₁, fun s t x hx' =>
    hv₃ s t x (hx'.of_bandSystemSet_eq hx.param₃ h₃ hset.symm)⟩

end Skein.Bigon
