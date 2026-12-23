/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBandSplit

/-!
# Cuts at the two sides that follow a pair

An exchange inside one circle makes one circle more.  Of two cuts at the two sides that follow a
pair of points, one keeps a given flag with the pair.

## Main results

* `NormalSurfaces.FlagMove.numCircles_repair_of_circle`: a cut makes one circle more.
* `NormalSurfaces.FlagMove.circle_repair_or`: one of two neighbouring cuts keeps a flag.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*} [DecidableEq Φ] {α τ : Perm Φ} {a b : Φ} [Finite Φ]

/-- An exchange inside one circle with a sign that alternates makes one circle more. -/
theorem numCircles_repair_of_circle (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) (hab' : τ a ≠ b)
    {ε : Φ → Bool} (hεα : ∀ x, ε (α x) = !ε x) (hετ : ∀ x, ε (τ x) = !ε x) (hne : ε a ≠ ε b)
    (h : circleSetoid α τ a b) :
    numCircles α (repair τ a b) = numCircles α τ + 1 ∧
      ¬ circleSetoid α (repair τ a b) a (τ a) := by
  rcases numCircles_repair hα hα' hτ hτ' hab hab' with ⟨-, e, -⟩ | ⟨hF, -, e⟩ | ⟨-, -, -, e⟩
  · exact absurd h e
  · exact ⟨hF, e⟩
  · exact absurd ⟨ε, hεα, hετ, hne⟩ e

/-- **One of two neighbouring cuts keeps a flag**: a flag of the circle of a pair stays with the
pair either after the cut at it or after the cut at its mates. -/
theorem circle_repair_or (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hατ : ∀ x, α x ≠ τ x) (hab : a ≠ b)
    (hab' : τ a ≠ b) (hαab : α a ≠ b) (hαab' : τ (α a) ≠ b) (hαba' : τ (α b) ≠ a)
    {ε : Φ → Bool} (hεα : ∀ x, ε (α x) = !ε x) (hετ : ∀ x, ε (τ x) = !ε x) (hne : ε a ≠ ε b)
    (h : circleSetoid α τ a b) {x : Φ} (hx : circleSetoid α τ a x) :
    circleSetoid α (repair τ a b) a x ∨
      circleSetoid α (repair τ (α a) (α b)) (α a) x := by
  obtain ⟨-, hcut⟩ := numCircles_repair_of_circle hα hα' hτ hτ' hab hab' hεα hετ hne h
  obtain ⟨h1, -, h3, -⟩ := repair_apply hτ hτ' hab
  set s := repair τ a b with hs
  set t := repair τ (α a) (α b)
  obtain ⟨g1, -, -, -⟩ := repair_apply hτ hτ' (α.injective.ne hab : α a ≠ α b)
  have hl := circleSetoid_apply_left α s
  have hr := circleSetoid_apply_right α s
  have hl' := circleSetoid_apply_left α t
  have hr' := circleSetoid_apply_right α t
  have hsab : circleSetoid α s a b := h1 ▸ hr a
  rcases circle_or_of_repair hτ hτ' hab hx with e | ⟨-, e⟩ | ⟨e, -⟩
  · exact Or.inl e
  swap
  · exact absurd e hcut
  right
  -- the other piece avoids the neighbouring sides
  have hta : t a = τ a := repair_of_ne hτ (hα' a).symm
    (fun e => hατ a (Eq.symm ((congrArg τ e).trans (hτ _))))
    (fun e => hαab ((congrArg α e).trans (hα b))) fun e => hαba' e.symm
  have htb : t b = τ b := repair_of_ne hτ (Ne.symm hαab) (fun e => hαab' e.symm) (hα' b).symm
    fun e => hατ b (Eq.symm ((congrArg τ e).trans (hτ _)))
  have htab : circleSetoid α t a b := Setoid.trans' _ (hl' a)
    (Setoid.trans' _ (g1 ▸ hr' (α a)) (Setoid.symm' _ (hl' b)))
  refine Setoid.trans' _ (Setoid.symm' _ (hl' a)) ?_
  refine Setoid.trans' _ (hta ▸ hr' a) ?_
  suffices ∀ y, circleSetoid α s (τ a) y → circleSetoid α t (τ a) y from this x e
  let T : Setoid Φ := circleSetoid α t
  intro y hy
  refine (circleSetoid_le (r := ⟨fun u v => circleSetoid α s u v ∧
    (circleSetoid α s (τ a) u → T u v), fun u => ⟨Setoid.refl' _ u, fun _ => Setoid.refl' _ u⟩,
    fun {u v} e => ⟨Setoid.symm' _ e.1,
      fun hv => Setoid.symm' _ (e.2 (Setoid.trans' _ hv (Setoid.symm' _ e.1)))⟩,
    fun {u v w} e e' => ⟨Setoid.trans' _ e.1 e'.1, fun hu => Setoid.trans' _ (e.2 hu)
      (e'.2 (Setoid.trans' _ hu e.1))⟩⟩) (fun u => ⟨hl u, fun _ => hl' u⟩)
    (fun u => ⟨hr u, fun hu => ?_⟩) hy).2 (Setoid.refl' _ _)
  by_cases e1 : u = τ a
  · subst e1
    rw [h3]
    exact Setoid.trans' _ (Setoid.symm' _ (hta ▸ hr' a)) (Setoid.trans' _ htab (htb ▸ hr' b))
  by_cases e2 : u = τ b
  · subst e2
    rw [(repair_apply hτ hτ' hab).2.2.2]
    exact Setoid.trans' _ (Setoid.symm' _ (htb ▸ hr' b))
      (Setoid.trans' _ (Setoid.symm' _ htab) (hta ▸ hr' a))
  have na : ∀ {v}, circleSetoid α s a v → u ≠ v := fun hv e =>
    hcut (Setoid.trans' _ hv (Setoid.symm' _ (e ▸ hu)))
  have na' := na (Setoid.refl' _ a)
  have nb' := na hsab
  rw [hs, repair_of_ne hτ na' e1 nb' e2]
  have hsa : s (α a) = τ (α a) := repair_of_ne hτ (hα' a) (hατ a) hαab fun e =>
    hαab' ((congrArg τ e).trans (hτ b))
  have hsb : s (α b) = τ (α b) := repair_of_ne hτ
    (fun e => hαab ((congrArg α e).symm.trans (hα b)))
    (fun e => hαba' ((congrArg τ e).trans (hτ a))) (hα' b) (hατ b)
  have n1 := na (hl a)
  have n2 := na (Setoid.trans' _ (hl a) (hsa ▸ hr (α a)))
  have n3 := na (Setoid.trans' _ hsab (hl b))
  have n4 := na (Setoid.trans' _ hsab (Setoid.trans' _ (hl b) (hsb ▸ hr (α b))))
  rw [← repair_of_ne hτ n1 n2 n3 n4]
  exact hr' u

end NormalSurfaces.FlagMove
