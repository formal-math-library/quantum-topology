/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Bands which run along other bands

Two stated tangles that belong to one picture of a relation of the stated skein module coincide
outside the ball of the picture.  To move them together, their parametrisations must be
compared there: near a parameter of a core, the bands of the first are *lengthwise pieces* of
bands of the second, with the same transversals in the same direction.

## Main definitions and results

* `Skein.KRel.IsLengthwisePieceAt b b' s s'`: near the parameter `s`, the band `b` is the band
  `b'` near `s'`, up to an affine change of the lengthwise variable.
* `Skein.KRel.RunsAlongAt c a c' a' k s`: near the parameter `s` of its component `k`, the system
  of bands `(c, a)` is a lengthwise piece of a band of the system `(c', a')`, at an interior
  parameter of that band.
* `Skein.KRel.IsLengthwisePieceAt.refl`, `Skein.KRel.IsLengthwisePieceAt.trans`,
  `Skein.KRel.IsLengthwisePieceAt.comp_left`, and the same for `Skein.KRel.RunsAlongAt`.
-/

open scoped Topology
open Set Filter

namespace Skein.KRel

variable {M N : Type*}

/-- Near the parameter `s`, the band `b` is a *lengthwise piece* of the band `b'` near the
parameter `s'`, with the same transversals run through in the same direction: for some `w ≠ 0`,
`b' (s' + w (s₁ - s), t) = b (s₁, t)` for all `s₁` near `s` and all `t` in `[-1, 1]`. -/
def IsLengthwisePieceAt (b b' : ℝ × ℝ → M) (s s' : ℝ) : Prop :=
  ∃ w : ℝ, w ≠ 0 ∧ ∀ᶠ s₁ in 𝓝 s, ∀ t ∈ Icc (-1 : ℝ) 1, b' (s' + w * (s₁ - s), t) = b (s₁, t)

/-- Near the parameter `s` of its component `k`, the system of bands `(c, a)` *runs along* the
system `(c', a')`: it is a lengthwise piece of a band of `(c', a')`, near an interior parameter
of that band. -/
def RunsAlongAt {n m n' m' : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)
    (c' : Fin n' → ℝ × ℝ → M) (a' : Fin m' → ℝ × ℝ → M) (k : Fin n ⊕ Fin m) (s : ℝ) : Prop :=
  ∃ (k' : Fin n' ⊕ Fin m') (s' : ℝ), s' ∈ interior (coreDom (n := n') (m := m') k') ∧
    IsLengthwisePieceAt (Sum.elim c a k) (Sum.elim c' a' k') s s'

/-- A band is a lengthwise piece of itself. -/
theorem IsLengthwisePieceAt.refl (b : ℝ × ℝ → M) (s : ℝ) : IsLengthwisePieceAt b b s s :=
  ⟨1, one_ne_zero, Eventually.of_forall fun s₁ t _ => by rw [one_mul, add_sub_cancel]⟩

/-- Being a lengthwise piece is symmetric. -/
theorem IsLengthwisePieceAt.symm {b b' : ℝ × ℝ → M} {s s' : ℝ}
    (h : IsLengthwisePieceAt b b' s s') : IsLengthwisePieceAt b' b s' s := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w⁻¹, inv_ne_zero hw, ?_⟩
  have hc : ContinuousAt (fun s₂ : ℝ => s + w⁻¹ * (s₂ - s')) s' := by fun_prop
  have h' : ∀ᶠ s₁ in 𝓝 (s + w⁻¹ * (s' - s')), ∀ t ∈ Icc (-1 : ℝ) 1,
      b' (s' + w * (s₁ - s), t) = b (s₁, t) := by
    simpa using h
  filter_upwards [hc.eventually h'] with s₂ hs₂ t ht
  rw [← hs₂ t ht]
  congr 2
  field_simp
  ring

/-- Lengthwise pieces of lengthwise pieces are lengthwise pieces. -/
theorem IsLengthwisePieceAt.trans {b b' b'' : ℝ × ℝ → M} {s s' s'' : ℝ}
    (h : IsLengthwisePieceAt b b' s s') (h' : IsLengthwisePieceAt b' b'' s' s'') :
    IsLengthwisePieceAt b b'' s s'' := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w' * w, mul_ne_zero hw' hw, ?_⟩
  have hc : ContinuousAt (fun s₁ : ℝ => s' + w * (s₁ - s)) s := by fun_prop
  have h'' : ∀ᶠ s₂ in 𝓝 (s' + w * (s - s)), ∀ t ∈ Icc (-1 : ℝ) 1,
      b'' (s'' + w' * (s₂ - s'), t) = b' (s₂, t) := by
    simpa using h'
  filter_upwards [h, hc.eventually h''] with s₁ h1 h2 t ht
  rw [← h1 t ht, ← h2 t ht]
  congr 2
  ring

/-- The image of a lengthwise piece under a map is a lengthwise piece of the image. -/
theorem IsLengthwisePieceAt.comp_left {b b' : ℝ × ℝ → M} {s s' : ℝ}
    (h : IsLengthwisePieceAt b b' s s') (g : M → N) :
    IsLengthwisePieceAt (g ∘ b) (g ∘ b') s s' := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, h.mono fun s₁ h1 t ht => congrArg g (h1 t ht)⟩

variable {n m n' m' n'' m'' : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M} {c'' : Fin n'' → ℝ × ℝ → M}
  {a'' : Fin m'' → ℝ × ℝ → M}

/-- A system of bands runs along itself at the interior parameters of its cores. -/
theorem RunsAlongAt.refl (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) {k : Fin n ⊕ Fin m}
    {s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k)) : RunsAlongAt c a c a k s :=
  ⟨k, s, hs, IsLengthwisePieceAt.refl _ s⟩

/-- The images under a map of bands which run along other bands run along the images. -/
theorem RunsAlongAt.comp_left {k : Fin n ⊕ Fin m} {s : ℝ} (h : RunsAlongAt c a c' a' k s)
    (g : M → N) :
    RunsAlongAt (fun i => g ∘ c i) (fun j => g ∘ a j) (fun i => g ∘ c' i) (fun j => g ∘ a' j)
      k s := by
  obtain ⟨k', s', hs', h⟩ := h
  refine ⟨k', s', hs', ?_⟩
  have h1 := h.comp_left g
  rcases k with i | j <;> rcases k' with i' | j' <;> exact h1

end Skein.KRel
