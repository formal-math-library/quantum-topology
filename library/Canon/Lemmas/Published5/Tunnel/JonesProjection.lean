import Canon.Subfactor.JonesTower

/-!
# Elementary properties of a Jones projection

Let `e` be the Jones projection of star-subalgebras `A₀ ⊆ A₁` of a star-algebra for a functional
`tr` that is tracial on `A₁` (`Subfactor.IsJonesProjection`).

* `Published5.IsJonesProjection.isStarProjection`: `e` is a self-adjoint idempotent.
* `Published5.IsJonesProjection.mul_mul_eq`: `e * x * e = y * e` when `y` is the value at `x` of the
  conditional expectation of `A₁` onto `A₀` that preserves the trace.
* `Published5.IsJonesProjection.mul_comm_of_mem`: `e` commutes with `A₀`.
* `Published5.IsJonesProjection.tr_star_mul_self_eq_zero`: an element `y` of `A₁` with `y * e = 0`
  has `tr (star y * y) = 0`.
* `Published5.IsJonesProjection.congr`: only the values of the functional on `A₁` matter.
-/

open scoped InnerProductSpace

namespace Published5

open Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {A₀ A₁ : StarSubalgebra ℂ B} {e : B} {tr tr' : B →ₗ[ℂ] ℂ}

/-- A Jones projection depends only on the values of the functional on the larger algebra. -/
theorem IsJonesProjection.congr (h : IsJonesProjection A₀ A₁ e tr)
    (htr : ∀ x ∈ A₁, tr' x = tr x) : IsJonesProjection A₀ A₁ e tr' := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, hrest⟩ := h
  exact ⟨K, _, _, _, π, Ω, hinj, fun x hx => by rw [hΩ x hx, htr x hx], hrest⟩

/-- A Jones projection is a self-adjoint idempotent. -/
theorem IsJonesProjection.isStarProjection (h : IsJonesProjection A₀ A₁ e tr) :
    IsStarProjection e := by
  obtain ⟨K, _, _, _, π, Ω, hinj, -, -, p, hp, hpe, -⟩ := h
  have h1 : p * p = p := hinj (by rw [map_mul, hp.isIdempotentElem.eq])
  have h2 : star p = p := hinj (by rw [map_star, hp.isSelfAdjoint.star_eq])
  rw [← hpe]
  exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- An element `y` of the larger algebra with `y * e = 0` has `tr (star y * y) = 0`. -/
theorem IsJonesProjection.tr_star_mul_self_eq_zero (h : IsJonesProjection A₀ A₁ e tr) {y : B}
    (hy : y ∈ A₁) (hye : y * e = 0) : tr (star y * y) = 0 := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, -, p, hp, hpe, hrange⟩ := h
  set y' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) :=
    ⟨y, StarAlgebra.subset_adjoin ℂ _ (Or.inl hy)⟩ with hy'
  obtain ⟨η, hη⟩ : Ω ∈ Set.range (π p) := by
    rw [hrange]
    exact subset_closure ⟨1, by rw [map_one, one_apply_eq_self], one_mem A₀⟩
  have hpη : π p Ω = Ω := by rw [← hη, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have h1 : y' * p = 0 := Subtype.ext (by rw [MulMemClass.coe_mul, hpe, hye]; rfl)
  have h2 : π y' Ω = 0 := by
    rw [← hpη, ← mul_apply_eq_comp, ← map_mul, h1, map_zero, zero_apply]
  have h3 := hΩ (star y' * y') (mul_mem (star_mem hy) hy)
  rw [map_mul, mul_apply_eq_comp, h2, map_zero, inner_zero_right] at h3
  exact h3.symm

/-- **A Jones projection implements the conditional expectation.** If `y` in `A₀` has the same
traces against `A₀` as `x` in `A₁`, then `e * x * e = y * e`. -/
theorem IsJonesProjection.mul_mul_eq (h : IsJonesProjection A₀ A₁ e tr) (h01 : A₀ ≤ A₁)
    (htr : ∀ a ∈ A₁, ∀ b ∈ A₁, tr (a * b) = tr (b * a)) {x y : B} (hx : x ∈ A₁) (hy : y ∈ A₀)
    (hyz : ∀ z ∈ A₀, tr (y * z) = tr (x * z)) : e * x * e = y * e := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, -, p, hp, hpe, hrange⟩ := h
  have hsub : ∀ a ∈ A₁, a ∈ StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) := fun a ha =>
    StarAlgebra.subset_adjoin ℂ _ (Or.inl ha)
  set x' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) := ⟨x, hsub x hx⟩ with hx'
  set y' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) := ⟨y, hsub y (h01 hy)⟩ with hy'
  set S : Set K := {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ A₀} with hS
  have hpp : ∀ ξ, π p (π p ξ) = π p ξ := fun ξ => by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have hadj : ∀ ξ η, ⟪π p ξ, η⟫_ℂ = ⟪ξ, π p η⟫_ℂ := fun ξ η => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hp.isSelfAdjoint.star_eq]
  have hmem : ∀ ξ, π p ξ ∈ closure S := fun ξ => by rw [← hrange]; exact ⟨ξ, rfl⟩
  have hfix : ∀ η ∈ closure S, π p η = η := by
    intro η hη
    rw [← hrange] at hη
    obtain ⟨ξ, rfl⟩ := hη
    exact hpp ξ
  -- the space `L²(A₀)` is invariant under `A₀`
  have hinv : ∀ η ∈ closure S, π y' η ∈ closure S := fun η hη =>
    map_mem_closure (π y').continuous hη (by
      rintro _ ⟨b, rfl, hb⟩
      exact ⟨y' * b, by rw [map_mul, mul_apply_eq_comp], mul_mem hy hb⟩)
  -- `x` and its expectation `y` have the same matrix coefficients on `L²(A₀)`
  have hcoef : ∀ ζ ∈ closure S, ∀ η ∈ closure S, ⟪ζ, π x' η⟫_ℂ = ⟪ζ, π y' η⟫_ℂ := by
    intro ζ hζ η hη
    refine closure_minimal (s := S) (t := {ζ | ⟪ζ, π x' η⟫_ℂ = ⟪ζ, π y' η⟫_ℂ}) ?_
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) hζ
    rintro _ ⟨a, rfl, ha⟩
    refine closure_minimal (s := S) (t := {η | ⟪π a Ω, π x' η⟫_ℂ = ⟪π a Ω, π y' η⟫_ℂ}) ?_
      (isClosed_eq (continuous_const.inner (π x').continuous)
        (continuous_const.inner (π y').continuous)) hη
    rintro _ ⟨b, rfl, hb⟩
    have key : ∀ w : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}), (w : B) ∈ A₁ →
        ⟪π a Ω, π w (π b Ω)⟫_ℂ = tr ((w : B) * (b * star (a : B))) := by
      intro w hw
      have h1 := hΩ (star a * (w * b)) (mul_mem (star_mem (h01 ha)) (mul_mem hw (h01 hb)))
      rw [map_mul, map_star, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h1
      rw [h1]
      show tr (star (a : B) * ((w : B) * b)) = _
      rw [htr _ (star_mem (h01 ha)) _ (mul_mem hw (h01 hb)), mul_assoc]
    show ⟪π a Ω, π x' (π b Ω)⟫_ℂ = ⟪π a Ω, π y' (π b Ω)⟫_ℂ
    rw [key x' hx, key y' (h01 hy)]
    exact (hyz _ (mul_mem hb (star_mem ha))).symm
  have hfinal : p * x' * p = y' * p := hinj (by
    ext ξ
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
    have hη := hmem ξ
    set η := π p ξ
    set v := π p (π x' η) - π y' η with hv
    have hpv : π p v = v := by rw [hv, map_sub, hpp, hfix _ (hinv η hη)]
    have h1 : ⟪v, v⟫_ℂ = 0 := by
      have h2 : ⟪v, π p (π x' η)⟫_ℂ = ⟪v, π x' η⟫_ℂ := by rw [← hadj, hpv]
      conv_lhs => rw [hv, inner_sub_right, ← hv]
      rw [h2, hcoef v (by rw [← hpv]; exact hmem v) η hη, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h1))
  have h4 := congrArg Subtype.val hfinal
  rw [← hpe]
  exact h4

/-- A Jones projection commutes with the smaller algebra. -/
theorem IsJonesProjection.mul_comm_of_mem (h : IsJonesProjection A₀ A₁ e tr) (h01 : A₀ ≤ A₁)
    (htr : ∀ a ∈ A₁, ∀ b ∈ A₁, tr (a * b) = tr (b * a)) {x : B} (hx : x ∈ A₀) : e * x = x * e := by
  have he := (IsJonesProjection.isStarProjection h).isSelfAdjoint.star_eq
  have h1 := IsJonesProjection.mul_mul_eq h h01 htr (h01 hx) hx fun _ _ => rfl
  have h2 := congrArg star (IsJonesProjection.mul_mul_eq h h01 htr (h01 (star_mem hx)) (star_mem hx)
    fun _ _ => rfl)
  rw [star_mul, star_mul, star_mul, star_star, he, ← mul_assoc] at h2
  rw [← h2, h1]

end Published5
