/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Flag surfaces whose lifts are simply connected

The flags of a surface in a space with a covering are lifted to the pairs of a flag and a
translation; changing the polygon moves the translation by the shift of the flag.  The surface
develops when every edge cocycle on the lifts is the coboundary of a potential on the lifted
points, that is, when every component of the lifts is simply connected.  Developing survives the
exchanges of sides by which gaps are filled, and it forbids the exchanges that would turn a
surface which is not a union of spheres into one.

* `NormalSurfaces.FlagMove.Develops`: every component of the lifts is simply connected.
* `NormalSurfaces.FlagMove.Develops.repair_of_point_split`,
  `NormalSurfaces.FlagMove.Develops.repair_of_polygon_split`: exchanges keep it.
* `NormalSurfaces.FlagMove.Develops.not_flagSetoid_repair`: an exchange that adds a point inside
  one polygon separates the two new points into two components.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ G : Type*} [Group G]

/-- Every component of the lifted surface is simply connected: a function on the lifted flags
that is unchanged by changing the side and has the same difference along an edge seen from both
polygons has, along every edge, the difference of a function of the lifted points. -/
def Develops (r₀ r₁ r₂ : Perm Φ) (shift : Φ → G) : Prop :=
  ∀ (H : Type) [Group H] (F : Φ → G → H), (∀ φ h, F (r₁ φ) h = F φ h) →
    (∀ φ h, (F (r₂ φ) (h * shift φ))⁻¹ * F (r₀ (r₂ φ)) (h * shift φ) =
      (F φ h)⁻¹ * F (r₀ φ) h) →
    ∃ P : Φ → G → H, (∀ φ h, P (r₁ φ) h = P φ h) ∧ (∀ φ h, P (r₂ φ) (h * shift φ) = P φ h) ∧
      ∀ φ h, (P φ h)⁻¹ * P (r₀ φ) h = (F φ h)⁻¹ * F (r₀ φ) h

/-- A function of the lifted points, read at the position of the flag. -/
theorem potential_eq_of_circle {r₂ τ : Perm Φ} {shift U : Φ → G}
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (τ φ) = U φ) {X : Type*}
    {P : Φ → G → X} (hP₁ : ∀ φ h, P (τ φ) h = P φ h)
    (hP₂ : ∀ φ h, P (r₂ φ) (h * shift φ) = P φ h) {x y : Φ} (e : circleSetoid r₂ τ x y) :
    ∀ k, P x (k * (U x)⁻¹) = P y (k * (U y)⁻¹) := by
  induction e with
  | rel x y e =>
    rcases e with rfl | rfl <;> intro k
    · rw [← hP₂ x (k * (U x)⁻¹), hU]
      group
    · rw [hP₁, hUτ]
  | refl x => exact fun _ => rfl
  | symm _ _ _ ih => exact fun k => (ih k).symm
  | trans _ _ _ _ _ ih ih' => exact fun k => (ih k).trans (ih' k)

omit [Group G] in
/-- The quotient of a potential by the function it integrates is constant on a polygon. -/
theorem div_eq_of_circle {r₀ τ : Perm Φ} {H : Type*} [Group H] {P F : Φ → G → H}
    (hP : ∀ φ h, P (τ φ) h = P φ h) (hF : ∀ φ h, F (τ φ) h = F φ h)
    (hd : ∀ φ h, (P φ h)⁻¹ * P (r₀ φ) h = (F φ h)⁻¹ * F (r₀ φ) h) {x y : Φ}
    (e : circleSetoid r₀ τ x y) (h : G) :
    P x h * (F x h)⁻¹ = P y h * (F y h)⁻¹ := by
  induction e with
  | rel x y e =>
    rcases e with rfl | rfl
    · rw [show P (r₀ x) h = P x h * ((F x h)⁻¹ * F (r₀ x) h) by rw [← hd, mul_inv_cancel_left]]
      group
    · rw [hP, hF]
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable [DecidableEq Φ] {r₀ r₂ τ : Perm Φ} {a b : Φ}

/-- What is unchanged by the old pairing and agrees at the two flags is unchanged by the new
one. -/
theorem map_repair_eq (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) {X : Type*}
    {P : Φ → X} (hP : ∀ x, P (τ x) = P x) (e : P a = P b) (x : Φ) :
    P (repair τ a b x) = P x := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
  by_cases e1 : x = a
  · subst e1; rw [v1]; exact e.symm
  by_cases e2 : x = τ a
  · subst e2; rw [v3, hP, hP, e]
  by_cases e3 : x = b
  · subst e3; rw [v2]; exact e
  by_cases e4 : x = τ b
  · subst e4; rw [v4, hP, hP, e]
  rw [repair_of_ne hτ e1 e2 e3 e4, hP]

variable [Finite Φ] {shift U : Φ → G}

/-- **An exchange that adds a point keeps a developing surface developing.** -/
theorem Develops.repair_of_point_split (hD : Develops r₀ τ r₂ shift)
    (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (hUτ : ∀ φ, U (τ φ) = U φ) (hUab : U a = U b)
    (hsep : ¬ circleSetoid r₂ (repair τ a b) a (τ a)) :
    Develops r₀ (repair τ a b) r₂ shift := by
  classical
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₁ h.ne₁ hab
  have hold : circleSetoid r₂ τ a b := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
      ⟨-, -, e⟩ | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    exacts [absurd e hsep, e, absurd e hsep]
  set σ := repair τ a b with hσdef
  have hUσ : ∀ x, U (σ x) = U x := map_repair_eq h.invol₁ h.ne₁ hab hUτ hUab
  intro H _ F' hF₁ hF₂
  let K : Φ → Prop := fun x => circleSetoid r₂ σ (τ a) x
  have hKσ : ∀ x, K (σ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right r₂ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_right r₂ σ x)⟩
  have hK₂ : ∀ x, K (r₂ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left r₂ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_left r₂ σ x)⟩
  have hKa : ¬ K a := fun e => hsep (Setoid.symm' _ e)
  have hKa' : K (τ a) := Setoid.refl' _ _
  -- the factor on the circle that carries the value at `τ a` to that at `a`
  let z : G → H := fun k => (F' (τ a) (k * (U (τ a))⁻¹))⁻¹ * F' a (k * (U (τ a))⁻¹)
  let c : Φ → G → H := fun x t => if K x then z (t * U x) else 1
  have hcσ : ∀ x t, c (σ x) t = c x t := fun x t => by simp only [c, hKσ, hUσ]
  have hc₂ : ∀ x t, c (r₂ x) (t * shift x) = c x t := fun x t => by
    simp only [c, hK₂, hU]
    group
  have hc₀ : ∀ x t, c (r₀ (r₂ x)) (t * shift x) = c (r₀ x) t := fun x t => by
    rw [h.comm, ← hshift x, hc₂]
  let F : Φ → G → H := fun x t => F' x t * c x t
  have hFa : ∀ t, F (τ a) t = F a t := fun t => by
    simp [F, c, z, hKa, hKa', mul_inv_cancel_left]
  have hF : ∀ x t, F (τ x) t = F x t := by
    intro x t
    have hFσ : ∀ y, F (σ y) t = F y t := fun y => by simp only [F, hF₁, hcσ]
    have hb : F (τ b) t = F b t := by
      rw [← v3, hFσ, hFa, ← hFσ a, v1]
    by_cases e1 : x = a
    · subst e1; exact hFa t
    by_cases e2 : x = τ a
    · subst e2; rw [h.invol₁]; exact (hFa t).symm
    by_cases e3 : x = b
    · subst e3; exact hb
    by_cases e4 : x = τ b
    · subst e4; rw [h.invol₁]; exact hb.symm
    rw [← repair_of_ne h.invol₁ e1 e2 e3 e4]
    exact hFσ x
  have hdiff : ∀ x t, (F (r₂ x) (t * shift x))⁻¹ * F (r₀ (r₂ x)) (t * shift x) =
      (F x t)⁻¹ * F (r₀ x) t := fun x t => by
    calc (F (r₂ x) (t * shift x))⁻¹ * F (r₀ (r₂ x)) (t * shift x)
        = (c x t)⁻¹ * ((F' (r₂ x) (t * shift x))⁻¹ * F' (r₀ (r₂ x)) (t * shift x)) *
            c (r₀ x) t := by simp only [F, hc₂, hc₀]; group
      _ = _ := by rw [hF₂]; simp only [F]; group
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H F hF hdiff
  have hPab : ∀ t, P a t = P b t := fun t => by
    have := potential_eq_of_circle hU hUτ hP₁ hP₂ hold (t * U a)
    rwa [mul_inv_cancel_right, hUab, mul_inv_cancel_right] at this
  refine ⟨fun x t => P x t * (c x t)⁻¹, fun x t => ?_, fun x t => ?_, fun x t => ?_⟩
  · show P (σ x) t * (c (σ x) t)⁻¹ = _
    rw [hcσ, map_repair_eq h.invol₁ h.ne₁ hab (P := fun y => P y t) (fun y => hP₁ y t) (hPab t)]
  · simp only [hP₂, hc₂]
  · calc (P x t * (c x t)⁻¹)⁻¹ * (P (r₀ x) t * (c (r₀ x) t)⁻¹)
        = c x t * ((P x t)⁻¹ * P (r₀ x) t) * (c (r₀ x) t)⁻¹ := by group
      _ = _ := by rw [hP]; simp only [F]; group

/-- **An exchange that cuts a polygon in two keeps a developing surface developing.** -/
theorem Develops.repair_of_polygon_split (hD : Develops r₀ τ r₂ shift)
    (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hsep : ¬ circleSetoid r₀ (repair τ a b) a (τ a)) :
    Develops r₀ (repair τ a b) r₂ shift := by
  classical
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₁ h.ne₁ hab
  have hold : circleSetoid r₀ τ a b := by
    rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab hab' with
      ⟨-, -, e⟩ | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    exacts [absurd e hsep, e, absurd e hsep]
  set σ := repair τ a b with hσdef
  intro H _ F' hF₁ hF₂
  let K : Φ → Prop := fun x => circleSetoid r₀ σ (τ a) x
  have hKσ : ∀ x, K (σ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right r₀ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_right r₀ σ x)⟩
  have hK₀ : ∀ x, K (r₀ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left r₀ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_left r₀ σ x)⟩
  have hKa : ¬ K a := fun e => hsep (Setoid.symm' _ e)
  have hKa' : K (τ a) := Setoid.refl' _ _
  -- the factor on the new polygon
  let c : Φ → G → H := fun x t => if K x then F' a t * (F' (τ a) t)⁻¹ else 1
  have hcσ : ∀ x t, c (σ x) t = c x t := fun x t => by simp only [c, hKσ]
  have hc₀ : ∀ x t, c (r₀ x) t = c x t := fun x t => by simp only [c, hK₀]
  let F : Φ → G → H := fun x t => c x t * F' x t
  have hFa : ∀ t, F (τ a) t = F a t := fun t => by
    simp [F, c, hKa, hKa']
  have hF : ∀ x t, F (τ x) t = F x t := by
    intro x t
    have hFσ : ∀ y, F (σ y) t = F y t := fun y => by simp only [F, hF₁, hcσ]
    have hb : F (τ b) t = F b t := by
      rw [← v3, hFσ, hFa, ← hFσ a, v1]
    by_cases e1 : x = a
    · subst e1; exact hFa t
    by_cases e2 : x = τ a
    · subst e2; rw [h.invol₁]; exact (hFa t).symm
    by_cases e3 : x = b
    · subst e3; exact hb
    by_cases e4 : x = τ b
    · subst e4; rw [h.invol₁]; exact hb.symm
    rw [← repair_of_ne h.invol₁ e1 e2 e3 e4]
    exact hFσ x
  have hd : ∀ x t, (F x t)⁻¹ * F (r₀ x) t = (F' x t)⁻¹ * F' (r₀ x) t := fun x t => by
    simp only [F, hc₀]; group
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H F hF fun x t => by rw [hd, hd, hF₂]
  refine ⟨P, fun x t => ?_, hP₂, fun x t => by rw [hP, hd]⟩
  refine map_repair_eq h.invol₁ h.ne₁ hab (P := fun y => P y t) (fun y => hP₁ y t) ?_ x
  have he := div_eq_of_circle hP₁ hF hP hold t
  have hFσ : F b t = F a t := by
    rw [← v1]
    simp only [F, hF₁, hcσ]
  rwa [hFσ, mul_left_inj] at he

/-- The indicator of a corner and its partner. -/
private def cornerPair (σ : Perm Φ) (x z : Φ) : ZMod 2 :=
  if z = x ∨ z = σ x then 1 else 0

omit [Finite Φ] in
/-- Two flags of one component bound, with their partners, a cochain on the new sides whose jumps
across the old sides agree on both sheets. -/
private theorem exists_cochain_of_flagSetoid {σ : Perm Φ}
    (hσσ : ∀ x, σ (σ x) = x) (nσ : ∀ x, σ x ≠ x) (h₀ : ∀ x, r₀ (r₀ x) = x)
    (n₀ : ∀ x, r₀ x ≠ x) (h₂ : ∀ x, r₂ (r₂ x) = x) (n₂ : ∀ x, r₂ x ≠ x)
    (hcomm : ∀ x, r₀ (r₂ x) = r₂ (r₀ x)) {x y : Φ} (hxy : flagSetoid r₀ σ r₂ x y) :
    ∃ F : Φ → ZMod 2, (∀ z, F (r₂ z) + F (r₀ (r₂ z)) = F z + F (r₀ z)) ∧
      ∀ z, F z + F (σ z) = cornerPair σ x z + cornerPair σ y z := by
  let f : (Φ → ZMod 2) → Φ → ZMod 2 := fun F x => F x + F (r₀ x)
  let R : Φ → Φ → Prop := fun x y => ∃ F : Φ → ZMod 2,
    (∀ z, f F (r₂ z) = f F z) ∧ ∀ z, F z + F (σ z) = cornerPair σ x z + cornerPair σ y z
  have two : ∀ u : ZMod 2, u + u = 0 := by decide
  let S : Setoid Φ := ⟨R, fun x => ⟨0, fun _ => rfl, fun z => by simp [two]⟩,
    fun ⟨F, h1, h2⟩ => ⟨F, h1, fun z => (h2 z).trans (add_comm _ _)⟩,
    fun {x y w} ⟨F, h1, h2⟩ ⟨F₁, h1', h2'⟩ => ⟨F + F₁, fun z => by
      have e := congrArg₂ (· + ·) (h1 z) (h1' z)
      simp only [f, Pi.add_apply] at e ⊢
      linear_combination e, fun z => by
      have e := congrArg₂ (· + ·) (h2 z) (h2' z)
      simp only [Pi.add_apply] at e ⊢
      linear_combination e + two (cornerPair σ y z)⟩⟩
  -- the indicator of a pair that is closed under one of the two polygon maps
  have hpair : ∀ (ρ : Perm Φ), (∀ z, ρ (ρ z) = z) → (∀ z, ρ z ≠ z) → ∀ x,
      (∀ z, f (fun y => if y = x ∨ y = ρ x then 1 else 0) (r₂ z) =
        f (fun y => if y = x ∨ y = ρ x then 1 else 0) z) → S x (ρ x) := by
    intro ρ hρ hρ' x hf
    refine ⟨fun y => if y = x ∨ y = ρ x then 1 else 0, hf, fun z => ?_⟩
    have e1 : ∀ w, (if z = w ∨ z = σ w then (1 : ZMod 2) else 0) =
        (if z = w then 1 else 0) + (if σ z = w then 1 else 0) := fun w => by
      have hne : σ w ≠ w := nσ w
      by_cases p : z = w
      · subst p; simp [hne]
      · by_cases q : z = σ w
        · subst q; simp [hσσ, hne]
        · have : σ z ≠ w := fun e => q (by rw [← e, hσσ])
          simp [p, q, this]
    have e2 : ∀ w, (if w = x ∨ w = ρ x then (1 : ZMod 2) else 0) =
        (if w = x then 1 else 0) + (if w = ρ x then 1 else 0) := fun w => by
      by_cases p : w = x
      · subst p; simp [(hρ' w).symm]
      · simp [p]
    simp only [cornerPair, e1, e2]
    ring
  have hle : flagSetoid r₀ σ r₂ ≤ S := by
    refine flagSetoid_le (fun x => hpair r₀ h₀ n₀ x fun z => ?_) (fun x => ?_)
      fun x => hpair r₂ h₂ n₂ x fun z => ?_
    · have : ∀ y, (r₀ y = x ∨ r₀ y = r₀ x) ↔ (y = x ∨ y = r₀ x) := fun y => by
        rw [r₀.injective.eq_iff, or_comm]
        exact or_congr_right ⟨fun e => by rw [← e, h₀], fun e => by rw [e, h₀]⟩
      simp only [f, this, two]
    · refine ⟨0, fun _ => rfl, fun z => ?_⟩
      simp only [cornerPair, Pi.zero_apply, hσσ, or_comm (a := z = σ x), two]
    · have : ∀ y, (r₂ y = x ∨ r₂ y = r₂ x) ↔ (y = x ∨ y = r₂ x) := fun y => by
        rw [r₂.injective.eq_iff, or_comm]
        exact or_congr_right ⟨fun e => by rw [← e, h₂], fun e => by rw [e, h₂]⟩
      simp only [f, hcomm, this]
  exact hle hxy

/-- **An exchange that adds a point inside one polygon of a developing surface separates the two
new points**: otherwise a cocycle would count the crossings of a loop with itself. -/
theorem Develops.not_flagSetoid_repair (hD : Develops r₀ τ r₂ shift)
    (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (τ φ) = U φ) (hUab : U a = U b)
    (hsep : ¬ circleSetoid r₂ (repair τ a b) a (τ a)) (hsame : circleSetoid r₀ τ a b) :
    ¬ flagSetoid r₀ (repair τ a b) r₂ a (τ a) := by
  classical
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply h.invol₁ h.ne₁ hab
  have hold : circleSetoid r₂ τ a b := by
    rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
      ⟨-, -, e⟩ | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    exacts [absurd e hsep, e, absurd e hsep]
  set σ := repair τ a b with hσdef
  have hσσ : ∀ x, σ (σ x) = x := repair_repair h.invol₁
  have two : ∀ u : ZMod 2, u + u = 0 := by decide
  intro hflag
  obtain ⟨F, hF₂, hF⟩ := exists_cochain_of_flagSetoid hσσ (repair_ne h.ne₁) h.invol₀ h.ne₀
    h.invol₂ h.ne₂ h.comm hflag
  -- the cochain, changed on the circle of the second point
  let K : Φ → Prop := fun x => circleSetoid r₂ σ (τ a) x
  have hKσ : ∀ x, K (σ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right r₂ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_right r₂ σ x)⟩
  have hK₂ : ∀ x, K (r₂ x) ↔ K x := fun x =>
    ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left r₂ σ x)),
      fun e => Setoid.trans' _ e (circleSetoid_left r₂ σ x)⟩
  have hKa : ¬ K a := fun e => hsep (Setoid.symm' _ e)
  let E : Φ → ZMod 2 := fun x => F x + if K x then F (τ a) + F a else 0
  have hEσ : ∀ x, E x + E (σ x) = cornerPair σ a x + cornerPair σ (τ a) x := fun x => by
    simp only [E, hKσ]
    linear_combination hF x + two (if K x then F (τ a) + F a else 0)
  have hE₂ : ∀ x, E (r₂ x) + E (r₀ (r₂ x)) = E x + E (r₀ x) := fun x => by
    have := hF₂ x
    simp only [E, hK₂, h.comm] at this ⊢
    linear_combination this
  have hEa : E (τ a) = E a := by
    have hKa' : K (τ a) := Setoid.refl' _ _
    simp only [E, hKa, hKa', if_false, if_true]
    linear_combination two (F (τ a))
  have n1 : τ a ≠ a := h.ne₁ a
  have n2 : τ b ≠ b := h.ne₁ b
  have n3 : τ b ≠ a := fun e => hab' (by rw [← e, h.invol₁])
  have n4 : τ a ≠ τ b := fun e => hab (τ.injective e)
  have ea : E a + E b = 1 := by
    have := hEσ a
    rw [v1] at this
    simpa [cornerPair, v1, v3, n1.symm, n3.symm] using this
  have ea' : E (τ a) + E (τ b) = 1 := by
    have := hEσ (τ a)
    rw [v3] at this
    simpa [cornerPair, v1, v3, n1, hab'] using this
  have hE : ∀ x, E (τ x) = E x := by
    intro x
    have hb : E (τ b) = E b := by linear_combination ea' - ea - hEa
    by_cases e1 : x = a
    · subst e1; exact hEa
    by_cases e2 : x = τ a
    · subst e2; rw [h.invol₁]; exact hEa.symm
    by_cases e3 : x = b
    · subst e3; exact hb
    by_cases e4 : x = τ b
    · subst e4; rw [h.invol₁]; exact hb.symm
    have := hEσ x
    rw [hσdef, repair_of_ne h.invol₁ e1 e2 e3 e4] at this
    have e5 : cornerPair σ a x + cornerPair σ (τ a) x = 0 := by
      simp [cornerPair, v1, v3, e1, e2, e3, e4]
    linear_combination this + e5 - two (E x)
  -- as a cocycle on the lifts it has no potential
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD (Multiplicative (ZMod 2)) (fun x _ => Multiplicative.ofAdd (E x))
    (fun x _ => by simp only [hE]) fun x _ => by
      simp only [← ofAdd_neg, ← ofAdd_add, ZMod.neg_eq_self_mod_two]
      exact congrArg Multiplicative.ofAdd (hE₂ x)
  have hPab : P a 1 = P b 1 := by
    have := potential_eq_of_circle hU hUτ hP₁ hP₂ hold (U a)
    rwa [mul_inv_cancel, hUab, mul_inv_cancel] at this
  have he := div_eq_of_circle hP₁ (F := fun x _ => Multiplicative.ofAdd (E x))
    (fun x _ => by simp only [hE]) hP hsame 1
  rw [hPab, mul_right_inj, inv_inj] at he
  have he' : E a = E b := Multiplicative.ofAdd.injective he
  rw [he', two] at ea
  exact absurd ea (by decide)

end NormalSurfaces.FlagMove
