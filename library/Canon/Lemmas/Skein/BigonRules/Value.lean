/-
The value of a bracket on the stated tangle of a parametrisation, in the box.
-/
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# The value of a bracket on the tangle of a parametrisation

A bracket of the stated tangles of the strip (`Skein.Bigon.IsBracket`) is given on the thin
bands of a germ by the value of the germ.  The stated tangle of a parametrisation is isotopic to
the thin bands of its clamped germ, so the bracket of the stated tangle of a parametrisation is
read off from any image in the box of any collar of the clamped germ.

* `Skein.Bigon.IsBracket.isGermValue_ofParam`: the bracket of the stated tangle of a
  parametrisation is a value of its clamped germ.
* `Skein.Bigon.IsBracket.eq_boxValue_of`: it is the value of every box model of the collar of
  the clamped germ, at every collar width, if the germ has only one value.
* `Skein.Bigon.IsBracket.eq_boxValue`: the same, the value of a germ being unique.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The bracket of the stated tangle of a parametrisation is a value of the clamped germ of the
parametrisation, for the words of the states on the two edges. -/
theorem IsBracket.isGermValue_ofParam {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (hkb : IsBracket w b kb) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ) :
    IsGermValue w b c (clampArc a) (leftWord a σ) (rightWord a σ)
      (kb (StatedTangle.ofParam hc σ)) := by
  obtain ⟨h', hiso⟩ := hc.exists_isotopicB_thinBand_clampArc σ
    (T := StatedTangle.ofParam hc σ) rfl (w := 1 / 2) (by norm_num) le_rfl
  have hv := hkb.2 n m c (clampArc a) σ (1 / 2) h' hc.isTangleGerm_clampArc (by norm_num)
  rw [(leftWord_clampArc a σ).1, (leftWord_clampArc a σ).2] at hv
  rw [hkb.1 _ _ hiso]
  exact hv

/-- **The value of a bracket in the box.**  If the clamped germ of a parametrisation has only one
value, the value of a bracket on the stated tangle of the parametrisation is the value of every
box model of the collar of the clamped germ, at every collar width. -/
theorem IsBracket.eq_boxValue_of {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (hkb : IsBracket w b kb) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ)
    (huniq : ∃! v : R, IsGermValue w b c (clampArc a) (leftWord a σ) (rightWord a σ) v)
    {δ : ℝ} (hδ : IsCollarWidth c (clampArc a) δ) {B : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i))
      (fun j => collarArc δ 1 (clampArc a j)) B) :
    kb (StatedTangle.ofParam hc σ) = boxValue w b B (leftWord a σ) (rightWord a σ) :=
  huniq.unique (hkb.isGermValue_ofParam hc σ) ⟨δ, B, hδ, hB, rfl⟩

/-- **The value of a bracket in the box.**  The value of a bracket on the stated tangle of a
parametrisation is the value of every box model of the collar of its clamped germ, at every
collar width. -/
theorem IsBracket.eq_boxValue {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (hkb : IsBracket w b kb) {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (σ : Fin m → Bool → ℤˣ)
    {δ : ℝ} (hδ : IsCollarWidth c (clampArc a) δ) {B : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i))
      (fun j => collarArc δ 1 (clampArc a j)) B) :
    kb (StatedTangle.ofParam hc σ) = boxValue w b B (leftWord a σ) (rightWord a σ) :=
  hkb.eq_boxValue_of hc σ (existsUnique_isGermValue w b hc.isTangleGerm_clampArc _ _) hδ hB

end Bigon

end Skein
