/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonWallArc.Snoc
import Canon.Lemmas.Skein.BigonCollarBasic

/-!
# The straight line from a strict finger to the finger of a box

A strict finger in a box at a wall of the thickened strip, which no core of a germ of a tangle
meets, is moved beside the germ to the explicit finger `Skein.Bigon.wallFinger` of the box: the
straight line between the two, in the coordinates of the strip, is a family of germs.  The box
is convex, so that the cores of the fingers of the family stay in it; along the way the second
coordinate of the strip stays strictly monotone along the core, and at the end the finger is
embedded by its first coordinate and its turn.

## Main statements

* `Skein.Bigon.isTangleGerm_stripPt`: a band of the strip with vertical transversals, given by
  its coordinates, is a germ alone.
* `Skein.Bigon.exists_isTangleGermFamily_wallFinger`: the family of germs.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-! ### A band with vertical transversals, in coordinates -/

/-- **A band with vertical transversals is a germ alone.**  Let `X`, `Y`, `Z` be the three
coordinates of a band of the thickened strip, smooth on the strip over `[0, 1]`, such that `X`
and `Y` do not depend on the variable across the band and `Z` increases with it.  If the core
lies on the walls exactly at its two ends, its projection to the strip is immersed, the core is
embedded and its two ends have different heights, then the band is a germ of a tangle with one
arc. -/
theorem isTangleGerm_stripPt {X Y Z : ℝ × ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ X (Icc (0 : ℝ) 1 ×ˢ univ))
    (hY : ContDiffOn ℝ ∞ Y (Icc (0 : ℝ) 1 ×ˢ univ))
    (hZ : ContDiffOn ℝ ∞ Z (Icc (0 : ℝ) 1 ×ˢ univ))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, X (t, 0) ∈ Icc (0 : ℝ) 1)
    (hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, X (t, s) = X (t, 0) ∧ Y (t, s) = Y (t, 0))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => Z (t, s)) 0)
    (hwall : ∀ t ∈ Icc (0 : ℝ) 1, (X (t, 0) = 0 ∨ X (t, 0) = 1 ↔ t = 0 ∨ t = 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t => X (t, 0)) (Icc 0 1) t ≠ 0 ∨
      derivWithin (fun t => Y (t, 0)) (Icc 0 1) t ≠ 0)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, X (t, 0) = X (t', 0) →
      Y (t, 0) = Y (t', 0) → Z (t, 0) = Z (t', 0) → t = t')
    (hne : Z (0, 0) ≠ Z (1, 0)) :
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ))
      fun _ : Fin 1 => fun p => stripPt (X p) (Y p) (Z p) := by
  have hXm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), X p ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨t, s⟩ hp
    rw [(hvert t hp.1 s).1]
    exact hmem t hp.1
  have hco : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      coords (stripPt (X p) (Y p) (Z p)) = (X p, Y p, Z p) :=
    fun p hp => coords_stripPt (hXm p hp) _ _
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => stripPt (X p) (Y p) (Z p)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    contMDiffOn_stripPt hX hY hZ hXm
  have hline : ∀ s₀ : ℝ, ContDiffOn ℝ ∞ (fun t : ℝ => ((t, s₀) : ℝ × ℝ)) (Icc (0 : ℝ) 1) :=
    fun s₀ => (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmaps : ∀ s₀ : ℝ, MapsTo (fun t : ℝ => ((t, s₀) : ℝ × ℝ)) (Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun s₀ t ht => ⟨ht, mem_univ _⟩
  have hcross : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℝ fun s => Z (t, s) := by
    intro t ht
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => Z (t, s)) univ :=
      hZ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s _ => ⟨ht, mem_univ _⟩
    exact (contDiffOn_univ.1 h1).differentiable (by simp)
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun _ => hsm, fun _ t ht => ?_, fun j j' t ht t' ht' hEq => ?_,
    fun i => i.elim0, fun _ t ht s => ?_, fun _ t ht s => ?_, fun _ t ht => ?_,
    fun j j' t ht t' ht' _ hEq => ?_⟩
  · -- the differential along the core
    have hp : ((t, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hdX : HasDerivWithinAt (fun t => X (t, 0)) (derivWithin (fun t => X (t, 0)) (Icc 0 1) t)
        (Icc 0 1) t :=
      (((hX.comp (hline 0) (hmaps 0)).differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hdY : HasDerivWithinAt (fun t => Y (t, 0)) (derivWithin (fun t => Y (t, 0)) (Icc 0 1) t)
        (Icc 0 1) t :=
      (((hY.comp (hline 0) (hmaps 0)).differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hdZ : HasDerivWithinAt (fun t => Z (t, 0)) (derivWithin (fun t => Z (t, 0)) (Icc 0 1) t)
        (Icc 0 1) t :=
      (((hZ.comp (hline 0) (hmaps 0)).differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hv : HasDerivWithinAt (fun t => coords (stripPt (X (t, 0)) (Y (t, 0)) (Z (t, 0))))
        (derivWithin (fun t => X (t, 0)) (Icc 0 1) t, derivWithin (fun t => Y (t, 0)) (Icc 0 1) t,
          derivWithin (fun t => Z (t, 0)) (Icc 0 1) t) (Icc 0 1) t :=
      (hdX.prodMk (hdY.prodMk hdZ)).congr (fun τ hτ => hco (τ, 0) ⟨hτ, mem_univ _⟩) (hco _ hp)
    have hw : HasDerivAt (fun s => coords (stripPt (X (t, s)) (Y (t, s)) (Z (t, s))))
        ((0 : ℝ), (0 : ℝ), deriv (fun s => Z (t, s)) 0) 0 := by
      have e : (fun s => coords (stripPt (X (t, s)) (Y (t, s)) (Z (t, s)))) =
          fun s => (X (t, 0), Y (t, 0), Z (t, s)) := by
        funext s
        rw [hco (t, s) ⟨ht, mem_univ _⟩, (hvert t ht s).1, (hvert t ht s).2]
      rw [e]
      exact (hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk (hcross t ht 0).hasDerivAt)
    rw [injective_mfderivWithin_iff_of_hasDerivWithinAt ht
      ((hsm _ hp).mdifferentiableWithinAt (by simp)) hv hw]
    intro a b hab
    have h1 : a * derivWithin (fun t => X (t, 0)) (Icc 0 1) t = 0 := by
      simpa using congrArg Prod.fst hab
    have h2 : a * derivWithin (fun t => Y (t, 0)) (Icc 0 1) t = 0 := by
      simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hab
    have h3 : a * derivWithin (fun t => Z (t, 0)) (Icc 0 1) t +
        b * deriv (fun s => Z (t, s)) 0 = 0 := by
      simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hab
    have ha : a = 0 := by
      rcases himm t ht with h | h
      · exact (mul_eq_zero.1 h1).resolve_right h
      · exact (mul_eq_zero.1 h2).resolve_right h
    rw [ha, zero_mul, zero_add] at h3
    exact ⟨ha, (mul_eq_zero.1 h3).resolve_right (hup t ht).ne'⟩
  · -- the core is embedded
    have h1 := congrArg coords hEq
    rw [hco (t, 0) ⟨ht, mem_univ _⟩, hco (t', 0) ⟨ht', mem_univ _⟩] at h1
    exact ⟨Subsingleton.elim _ _, hinj t ht t' ht' (congrArg Prod.fst h1)
      (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h1) (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h1)⟩
  · -- the transversals on the boundary
    rw [mem_boundary_iff_coords_fst, hco (t, s) ⟨ht, mem_univ _⟩]
    change X (t, s) = 0 ∨ X (t, s) = 1 ↔ _
    rw [(hvert t ht s).1]
    exact hwall t ht
  · -- the ends are vertical over the walls
    have ht1 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    refine ⟨?_, ?_⟩
    · change ((projIcc (0 : ℝ) 1 zero_le_one (X (t, s)), Y (t, s)) : Icc (0 : ℝ) 1 × ℝ) =
        (projIcc (0 : ℝ) 1 zero_le_one (X (t, 0)), Y (t, 0))
      rw [(hvert t ht1 s).1, (hvert t ht1 s).2]
    · rw [mem_boundary_strip_iff]
      change ((projIcc (0 : ℝ) 1 zero_le_one (X (t, 0)) : Icc (0 : ℝ) 1) : ℝ) = 0 ∨
        ((projIcc (0 : ℝ) 1 zero_le_one (X (t, 0)) : Icc (0 : ℝ) 1) : ℝ) = 1
      rw [projIcc_of_mem zero_le_one (hmem t ht1)]
      exact (hwall t ht1).2 ht
  · -- the ends are run through upwards
    have ht1 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    exact hup t ht1
  · -- the two ends have different heights
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have hEq' : Z (t, 0) = Z (t', 0) := hEq
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · rfl
    · exact absurd hEq' hne
    · exact absurd hEq'.symm hne
    · rfl

/-! ### The smooth step along the finger -/

/-- The step `t ↦ smoothTransition ((3 - 4 t) / 2)` of the finger does not increase. -/
theorem antitone_fingerStep : Antitone fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2) :=
  fun t t' h => Real.smoothTransition.monotone (by linarith)

/-- The step of the finger is smooth. -/
theorem contDiff_fingerStep :
    ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step of the finger has a negative derivative at the turn. -/
theorem exists_neg_hasDerivAt_fingerStep :
    ∃ k : ℝ, k < 0 ∧
      HasDerivAt (fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2)) k (1 / 2) := by
  obtain ⟨k, hk, hd⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
    (x := 1 / 2) (by norm_num) (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => (3 - 4 * t) / 2) (-2) (1 / 2) := by
    have h := (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 4).const_sub 3).div_const 2
    have e : (-(4 * 1) / 2 : ℝ) = -2 := by norm_num
    rw [e] at h
    exact h
  have e2 : (3 - 4 * (1 / 2 : ℝ)) / 2 = 1 / 2 := by norm_num
  have h2 : HasDerivAt Real.smoothTransition k ((3 - 4 * (1 / 2 : ℝ)) / 2) := by
    rw [e2]
    exact hd
  have h3 : HasDerivAt (Real.smoothTransition ∘ fun t : ℝ => (3 - 4 * t) / 2) (k * -2) (1 / 2) :=
    h2.comp (1 / 2 : ℝ) h1
  exact ⟨k * -2, by linarith, h3⟩

/-- The step of the finger has the same value at `t` and at `1 - t` only at the turn. -/
theorem eq_half_of_fingerStep_eq {t : ℝ}
    (h : Real.smoothTransition ((3 - 4 * t) / 2) =
      Real.smoothTransition ((3 - 4 * (1 - t)) / 2)) : t = 1 / 2 := by
  have e : (3 - 4 * (1 - t)) / 2 = 1 - (3 - 4 * t) / 2 := by ring
  rw [e, Real.smoothTransition_one_sub] at h
  have h1 : (3 - 4 * t) / 2 = 1 / 2 :=
    GaussLinking.eq_one_half_of_smoothTransition_eq (by linarith)
  linarith

/-! ### The straight line from a band to the finger of a box -/

/-- The band of the parameter `v` of the straight line, in the coordinates of the strip, from
the band `φ` (`v = 0`) to the finger `Skein.Bigon.wallFinger e₀ e₁ xt d` (`v = 1`). -/
def lineFinger (φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e₀ e₁ : ℝ × ℝ) (xt d v : ℝ)
    (p : ℝ × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  stripPt ((1 - v) * ((φ p).1.1 : ℝ) + v * (xt + d * (2 - 4 * p.1) ^ 2))
    ((1 - v) * (φ p).1.2 +
      v * (e₀.1 + Real.smoothTransition ((3 - 4 * p.1) / 2) * (e₁.1 - e₀.1)))
    ((1 - v) * (φ p).2 +
      v * (e₀.2 + Real.smoothTransition ((3 - 4 * p.1) / 2) * (e₁.2 - e₀.2) + p.2))

/-- The line starts at the band. -/
theorem lineFinger_zero (φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e₀ e₁ : ℝ × ℝ) (xt d : ℝ) :
    lineFinger φ e₀ e₁ xt d 0 = φ := by
  funext p
  simp only [lineFinger, sub_zero, one_mul, zero_mul, add_zero]
  exact stripPt_coords (φ p)

/-- The line ends at the finger. -/
theorem lineFinger_one (φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e₀ e₁ : ℝ × ℝ) (xt d : ℝ) :
    lineFinger φ e₀ e₁ xt d 1 = wallFinger e₀ e₁ xt d := by
  funext p
  simp only [lineFinger, sub_self, zero_mul, zero_add, one_mul, wallFinger, stripPt,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]

/-- The first coordinate of the finger of a box at a wall is the convex combination
`(1 - 4 t (1 - t)) e + 4 t (1 - t) xt` of the wall and of the depth of the turn. -/
theorem wallFinger_fst_eq {e xt d : ℝ} (hd : xt + d * 4 = e) (t : ℝ) :
    xt + d * (2 - 4 * t) ^ 2 = e + (xt - e) * (4 * t * (1 - t)) := by
  rw [← hd]
  ring

section Coordinates

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P} {V : P → ℝ}
  {π : P → ℝ × ℝ} {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The three coordinates of the line depend smoothly on the parameter of the line and the
variables of the band. -/
theorem contDiffOn_lineFinger_coords
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
      (Icc (0 : ℝ) 1 ×ˢ univ)) (e₀ e₁ : ℝ × ℝ) (xt d : ℝ) (hV : ContDiffOn ℝ ∞ V s)
    (hπ : ContDiffOn ℝ ∞ π s) (hmaps : MapsTo π s (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q => (1 - V q) * ((φ (π q)).1.1 : ℝ) +
      V q * (xt + d * (2 - 4 * (π q).1) ^ 2)) s ∧
    ContDiffOn ℝ ∞ (fun q => (1 - V q) * (φ (π q)).1.2 +
      V q * (e₀.1 + Real.smoothTransition ((3 - 4 * (π q).1) / 2) * (e₁.1 - e₀.1))) s ∧
    ContDiffOn ℝ ∞ (fun q => (1 - V q) * (φ (π q)).2 +
      V q * (e₀.2 + Real.smoothTransition ((3 - 4 * (π q).1) / 2) * (e₁.2 - e₀.2) +
        (π q).2)) s := by
  have hc : ContDiffOn ℝ ∞ (fun q => coords (φ (π q))) s :=
    (contDiffOn_coords_comp hφ).comp hπ hmaps
  have h1 : ContDiffOn ℝ ∞ (fun q => ((φ (π q)).1.1 : ℝ)) s := contDiff_fst.comp_contDiffOn hc
  have h2 : ContDiffOn ℝ ∞ (fun q => (φ (π q)).1.2) s :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hc
  have h3 : ContDiffOn ℝ ∞ (fun q => (φ (π q)).2) s :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hc
  have hπ1 : ContDiffOn ℝ ∞ (fun q => (π q).1) s := contDiff_fst.comp_contDiffOn hπ
  have hπ2 : ContDiffOn ℝ ∞ (fun q => (π q).2) s := contDiff_snd.comp_contDiffOn hπ
  have hstep : ContDiffOn ℝ ∞ (fun q => Real.smoothTransition ((3 - 4 * (π q).1) / 2)) s :=
    contDiff_fingerStep.comp_contDiffOn hπ1
  have hV' : ContDiffOn ℝ ∞ (fun q => 1 - V q) s := contDiffOn_const.sub hV
  refine ⟨(hV'.mul h1).add (hV.mul (contDiffOn_const.add (contDiffOn_const.mul
    ((contDiffOn_const.sub (contDiffOn_const.mul hπ1)).pow 2)))),
    (hV'.mul h2).add (hV.mul (contDiffOn_const.add (hstep.mul contDiffOn_const))),
    (hV'.mul h3).add (hV.mul ((contDiffOn_const.add (hstep.mul contDiffOn_const)).add hπ2))⟩

/-- The line depends smoothly on its parameter and the variables of the band, as long as its
first coordinate stays in `[0, 1]`. -/
theorem contMDiffOn_lineFinger
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ
      (Icc (0 : ℝ) 1 ×ˢ univ)) (e₀ e₁ : ℝ × ℝ) (xt d : ℝ) (hV : ContDiffOn ℝ ∞ V s)
    (hπ : ContDiffOn ℝ ∞ π s) (hmaps : MapsTo π s (Icc (0 : ℝ) 1 ×ˢ univ))
    (hmem : ∀ q ∈ s, (1 - V q) * ((φ (π q)).1.1 : ℝ) +
      V q * (xt + d * (2 - 4 * (π q).1) ^ 2) ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, P) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q => lineFinger φ e₀ e₁ xt d (V q) (π q)) s := by
  obtain ⟨h1, h2, h3⟩ := contDiffOn_lineFinger_coords hφ e₀ e₁ xt d hV hπ hmaps
  exact contMDiffOn_stripPt h1 h2 h3 hmem

end Coordinates

/-! ### The bands of the line are germs -/

/-- A convex combination of two positive numbers is positive. -/
theorem line_pos {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < (1 - v) * a + v * b := by
  rcases hv.1.eq_or_lt with h | h
  · rw [← h]
    simpa using ha
  · have h1 := mul_pos h hb
    have h2 := mul_nonneg (sub_nonneg.2 hv.2) ha.le
    linarith

/-- A convex combination of two numbers of `[0, 1]`, each of which is the wall `e` exactly when
`T` holds and is never the other wall, is `0` or `1` exactly when `T` holds. -/
theorem line_mem_walls_iff {e a b v : ℝ} {T : Prop} (he : e = 0 ∨ e = 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (haT : a = e ↔ T)
    (hbT : b = e ↔ T) (ha1 : a ≠ 1 - e) (hb1 : b ≠ 1 - e) :
    (1 - v) * a + v * b = 0 ∨ (1 - v) * a + v * b = 1 ↔ T := by
  constructor
  · intro h
    by_contra hT
    have hae : a ≠ e := fun h => hT (haT.1 h)
    have hbe : b ≠ e := fun h => hT (hbT.1 h)
    have ha0 : 0 < a ∧ a < 1 := by
      rcases he with rfl | rfl
      · exact ⟨lt_of_le_of_ne ha.1 (Ne.symm hae), lt_of_le_of_ne ha.2 (by simpa using ha1)⟩
      · exact ⟨lt_of_le_of_ne ha.1 (Ne.symm (by simpa using ha1)), lt_of_le_of_ne ha.2 hae⟩
    have hb0 : 0 < b ∧ b < 1 := by
      rcases he with rfl | rfl
      · exact ⟨lt_of_le_of_ne hb.1 (Ne.symm hbe), lt_of_le_of_ne hb.2 (by simpa using hb1)⟩
      · exact ⟨lt_of_le_of_ne hb.1 (Ne.symm (by simpa using hb1)), lt_of_le_of_ne hb.2 hbe⟩
    have h1 := line_pos ha0.1 hb0.1 hv
    have h2 := line_pos (sub_pos.2 ha0.2) (sub_pos.2 hb0.2) hv
    rcases h with h | h <;> linarith
  · intro hT
    rw [haT.2 hT, hbT.2 hT]
    rcases he with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)

section Line

variable {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {e r : ℝ} {K : Set (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ}
  {xt d v : ℝ}

/-- The first coordinate of the finger of a box at a wall lies in `[0, 1]`. -/
theorem wallFinger_fst_mem (he : e = 0 ∨ e = 1) (hxt : xt ∈ Icc (0 : ℝ) 1)
    (hd : xt + d * 4 = e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    xt + d * (2 - 4 * t) ^ 2 ∈ Icc (0 : ℝ) 1 := by
  rw [wallFinger_fst_eq hd]
  have h4 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
  have h4' : 0 ≤ 1 - 4 * t * (1 - t) := by nlinarith [sq_nonneg (2 * t - 1)]
  have p1 := mul_nonneg hxt.1 h4
  have p2 := mul_nonneg hxt.1 h4'
  have p3 := mul_nonneg (sub_nonneg.2 hxt.2) h4
  have p4 := mul_nonneg (sub_nonneg.2 hxt.2) h4'
  rcases he with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- The finger of a box at a wall stays as near to the wall as its turn. -/
theorem abs_wallFinger_fst_sub_le (hd : xt + d * 4 = e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |xt + d * (2 - 4 * t) ^ 2 - e| ≤ |xt - e| := by
  have h4 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
  have h4' : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  rw [wallFinger_fst_eq hd, add_sub_cancel_left, abs_mul, abs_of_nonneg h4]
  exact mul_le_of_le_one_right (abs_nonneg _) h4'

/-- The finger of a box at a wall is on the wall exactly at its two ends. -/
theorem wallFinger_fst_eq_iff (hxe : xt ≠ e) (hd : xt + d * 4 = e) (t : ℝ) :
    xt + d * (2 - 4 * t) ^ 2 = e ↔ t = 0 ∨ t = 1 := by
  rw [wallFinger_fst_eq hd]
  constructor
  · intro h
    have h1 : (xt - e) * (4 * t * (1 - t)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) hxe
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- **The bands of the line are germs.**  Every band of the straight line from a strict finger
at a wall to the finger `wallFinger e₀ e₁ xt d` at the same wall, whose two points of the wall
are in the order of the ends of the strict finger, is a germ of a tangle with one arc. -/
theorem isTangleGerm_lineFinger (he : e = 0 ∨ e = 1) (hr1 : r < 1)
    (hφ : IsStrictFinger e r K φ) (hy : 0 < (2 * e - 1) * (e₁.1 - e₀.1)) (hh : e₀.2 < e₁.2)
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hx : |xt - e| ≤ r) (hxe : xt ≠ e) (hd : xt + d * 4 = e)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ))
      fun _ : Fin 1 => lineFinger φ e₀ e₁ xt d v := by
  obtain ⟨hX, hY, hZ⟩ := contDiffOn_lineFinger_coords hφ.contMDiffOn e₀ e₁ xt d
    (V := fun _ => v) (π := fun p => p) contDiffOn_const contDiffOn_id (mapsTo_id _)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hxe (by linarith)
  have hne1 : ∀ x : ℝ, |x - e| ≤ r → x ≠ 1 - e := by
    rintro x hxr rfl
    rcases he with rfl | rfl
    · rw [sub_zero, sub_zero, abs_one] at hxr
      linarith
    · rw [sub_self, zero_sub, abs_neg, abs_one] at hxr
      linarith
  -- the coordinates of the strict finger along its core
  have hc : ContDiffOn ℝ ∞ (fun p => coords (φ p)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    contDiffOn_coords_comp hφ.contMDiffOn
  have hcore : ContDiffOn ℝ ∞ (fun t : ℝ => coords (φ (t, 0))) (Icc (0 : ℝ) 1) :=
    hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht => ⟨ht, mem_univ _⟩
  have hdx : DifferentiableOn ℝ (fun t : ℝ => ((φ (t, 0)).1.1 : ℝ)) (Icc (0 : ℝ) 1) :=
    (contDiff_fst.comp_contDiffOn hcore).differentiableOn (by simp)
  have hdy : DifferentiableOn ℝ (fun t : ℝ => (φ (t, 0)).1.2) (Icc (0 : ℝ) 1) :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hcore).differentiableOn (by simp)
  have hstep : Differentiable ℝ fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2) :=
    contDiff_fingerStep.differentiable (by simp)
  -- the derivatives of the first two coordinates of the line along the core
  have hXd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t : ℝ => (1 - v) * ((φ (t, 0)).1.1 : ℝ) +
      v * (xt + d * (2 - 4 * t) ^ 2)) (Icc 0 1) t =
      (1 - v) * derivWithin (fun t : ℝ => ((φ (t, 0)).1.1 : ℝ)) (Icc 0 1) t +
        v * (-8 * d * (2 - 4 * t)) := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => xt + d * (2 - 4 * t) ^ 2) (-8 * d * (2 - 4 * t)) t := by
      have h := (((((hasDerivAt_id' t).const_mul 4).const_sub 2).pow 2).const_mul d).const_add xt
      refine h.congr_deriv ?_
      norm_num
      ring
    exact (((hdx t ht).hasDerivWithinAt.const_mul (1 - v)).add
      (h1.hasDerivWithinAt.const_mul v)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hYd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun t : ℝ => (1 - v) * (φ (t, 0)).1.2 +
      v * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1))) (Icc 0 1) t =
      (1 - v) * derivWithin (fun t : ℝ => (φ (t, 0)).1.2) (Icc 0 1) t +
        v * (deriv (fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2)) t *
          (e₁.1 - e₀.1)) := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) *
        (e₁.1 - e₀.1)) (deriv (fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2)) t *
          (e₁.1 - e₀.1)) t :=
      (((hstep t).hasDerivAt).mul_const _).const_add _
    exact (((hdy t ht).hasDerivWithinAt.const_mul (1 - v)).add
      (h1.hasDerivWithinAt.const_mul v)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hstep' : ∀ t : ℝ, deriv (fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2)) t ≤ 0 := by
    intro t
    rw [← derivWithin_univ]
    exact (antitone_fingerStep.antitoneOn univ).derivWithin_nonpos
  -- the second coordinate, with the sign of the wall, decreases along the cores
  have hA : StrictAntiOn (fun t : ℝ => (2 * e - 1) * (φ (t, 0)).1.2) (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_const.mul hdy.continuousOn)
      fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hda : DifferentiableAt ℝ (fun t : ℝ => (φ (t, 0)).1.2) x :=
      (hdy x hx').differentiableAt (Icc_mem_nhds hx.1 hx.2)
    rw [deriv_const_mul _ hda, ← hda.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx')]
    exact hφ.deriv_neg x hx'
  have hB : Antitone fun t : ℝ => (2 * e - 1) *
      (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1)) := by
    intro t t' h
    have h1 := mul_le_mul_of_nonneg_right (antitone_fingerStep h) hy.le
    change (2 * e - 1) * (e₀.1 + Real.smoothTransition ((3 - 4 * t') / 2) * (e₁.1 - e₀.1)) ≤
      (2 * e - 1) * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1))
    simp only at h1
    linarith
  have hYlt : v < 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' →
      (1 - v) * (φ (t, 0)).1.2 +
        v * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1)) ≠
      (1 - v) * (φ (t', 0)).1.2 +
        v * (e₀.1 + Real.smoothTransition ((3 - 4 * t') / 2) * (e₁.1 - e₀.1)) := by
    intro hv1 t ht t' ht' hlt hEq
    have h1 := mul_lt_mul_of_pos_left (hA ht ht' hlt) (sub_pos.2 hv1)
    have h2 := mul_le_mul_of_nonneg_left (hB hlt.le) hv.1
    have h3 := congrArg (fun z : ℝ => (2 * e - 1) * z) hEq
    simp only at h1 h2 h3
    linarith
  refine isTangleGerm_stripPt hX hY hZ (fun t ht => ?_) (fun t ht s => ?_) (fun t ht => ?_)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht t' ht' hEX hEY hEZ => ?_) ?_
  · -- the first coordinate stays in `[0, 1]`
    have h := convex_Icc (0 : ℝ) 1 (φ (t, 0)).1.1.2 (wallFinger_fst_mem he hxt hd ht)
      (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
    simpa only [smul_eq_mul] using h
  · -- the transversals are vertical
    have h := hφ.vertical t ht s
    constructor
    · change (1 - v) * ((φ (t, s)).1.1 : ℝ) + v * (xt + d * (2 - 4 * t) ^ 2) =
        (1 - v) * ((φ (t, 0)).1.1 : ℝ) + v * (xt + d * (2 - 4 * t) ^ 2)
      rw [h]
    · change (1 - v) * (φ (t, s)).1.2 +
          v * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1)) =
        (1 - v) * (φ (t, 0)).1.2 +
          v * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1))
      rw [h]
  · -- the transversals are run through upwards
    have h1 : DifferentiableAt ℝ (fun s : ℝ => (φ (t, s)).2) 0 := by
      have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => coords (φ (t, s))) univ :=
        hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s _ => ⟨ht, mem_univ _⟩
      exact (((contDiff_snd.comp contDiff_snd).comp_contDiffOn h2).differentiableOn (by simp)
        0 (mem_univ _)).differentiableAt Filter.univ_mem
    have h3 : HasDerivAt (fun s : ℝ => (1 - v) * (φ (t, s)).2 +
        v * (e₀.2 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.2 - e₀.2) + s))
        ((1 - v) * deriv (fun s : ℝ => (φ (t, s)).2) 0 + v * 1) 0 :=
      (h1.hasDerivAt.const_mul (1 - v)).add (((hasDerivAt_id' (0 : ℝ)).const_add _).const_mul v)
    change 0 < deriv (fun s : ℝ => (1 - v) * (φ (t, s)).2 +
      v * (e₀.2 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.2 - e₀.2) + s)) 0
    rw [h3.deriv]
    exact line_pos (hφ.upward t ht) one_pos hv
  · -- the core is on the walls exactly at its ends
    exact line_mem_walls_iff he (φ (t, 0)).1.1.2 (wallFinger_fst_mem he hxt hd ht) hv
      (hφ.fst_eq_iff t ht) (wallFinger_fst_eq_iff hxe hd t) (hne1 _ (hφ.mem_wallBox t ht).1)
      (hne1 _ ((abs_wallFinger_fst_sub_le hd ht).trans hx))
  · -- the projection of the core to the strip is immersed
    change derivWithin (fun t : ℝ => (1 - v) * ((φ (t, 0)).1.1 : ℝ) +
        v * (xt + d * (2 - 4 * t) ^ 2)) (Icc 0 1) t ≠ 0 ∨
      derivWithin (fun t : ℝ => (1 - v) * (φ (t, 0)).1.2 +
        v * (e₀.1 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.1 - e₀.1))) (Icc 0 1) t ≠ 0
    rw [hXd t ht, hYd t ht]
    rcases hv.2.lt_or_eq with hv1 | rfl
    · right
      intro h0
      have h1 := mul_neg_of_pos_of_neg (sub_pos.2 hv1) (hφ.deriv_neg t ht)
      have h2 : 0 ≤ v * (-deriv (fun t : ℝ => Real.smoothTransition ((3 - 4 * t) / 2)) t *
          ((2 * e - 1) * (e₁.1 - e₀.1))) :=
        mul_nonneg hv.1 (mul_nonneg (neg_nonneg.2 (hstep' t)) hy.le)
      have h3 := congrArg (fun z : ℝ => (2 * e - 1) * z) h0
      linarith
    · by_cases ht2 : t = 1 / 2
      · right
        obtain ⟨k, hk, hkd⟩ := exists_neg_hasDerivAt_fingerStep
        rw [ht2, hkd.deriv, sub_self, zero_mul, zero_add, one_mul]
        have hne : e₁.1 - e₀.1 ≠ 0 := by
          rintro h
          rw [h, mul_zero] at hy
          exact lt_irrefl _ hy
        exact mul_ne_zero hk.ne hne
      · left
        rw [sub_self, zero_mul, zero_add, one_mul]
        refine mul_ne_zero (mul_ne_zero (by norm_num) hd0) ?_
        intro h
        exact ht2 (by linarith)
  · -- the core is embedded
    rcases hv.2.lt_or_eq with hv1 | rfl
    · rcases lt_trichotomy t t' with h | h | h
      · exact absurd hEY (hYlt hv1 t ht t' ht' h)
      · exact h
      · exact absurd hEY.symm (hYlt hv1 t' ht' t ht h)
    · have hEX' : xt + d * (2 - 4 * t) ^ 2 = xt + d * (2 - 4 * t') ^ 2 := by
        have := hEX
        simp only [sub_self, zero_mul, zero_add, one_mul] at this
        exact this
      have hEZ' : e₀.2 + Real.smoothTransition ((3 - 4 * t) / 2) * (e₁.2 - e₀.2) =
          e₀.2 + Real.smoothTransition ((3 - 4 * t') / 2) * (e₁.2 - e₀.2) := by
        have := hEZ
        simp only [sub_self, zero_mul, zero_add, one_mul, add_zero] at this
        exact this
      have h1 : (t - t') * (t + t' - 1) = 0 := by
        have h2 : d * ((2 - 4 * t) ^ 2 - (2 - 4 * t') ^ 2) = 0 := by linarith
        have h3 := (mul_eq_zero.1 h2).resolve_left hd0
        linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact sub_eq_zero.1 h2
      · have ht' : t' = 1 - t := by linarith
        rw [ht'] at hEZ'
        have h3 : Real.smoothTransition ((3 - 4 * t) / 2) =
            Real.smoothTransition ((3 - 4 * (1 - t)) / 2) :=
          mul_right_cancel₀ (sub_pos.2 hh).ne' (add_left_cancel hEZ')
        have h4 := eq_half_of_fingerStep_eq h3
        linarith
  · -- the two ends have different heights
    change (1 - v) * (φ (0, 0)).2 +
        v * (e₀.2 + Real.smoothTransition ((3 - 4 * (0 : ℝ)) / 2) * (e₁.2 - e₀.2) + 0) ≠
      (1 - v) * (φ (1, 0)).2 +
        v * (e₀.2 + Real.smoothTransition ((3 - 4 * (1 : ℝ)) / 2) * (e₁.2 - e₀.2) + 0)
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    have h := line_pos (sub_pos.2 hφ.height_lt) (sub_pos.2 hh) hv
    intro hEq
    linarith

/-- The cores of the bands of the line from a strict finger in a box over a convex set to a
finger between two points of this set stay in the box. -/
theorem lineFinger_mem_wallBox (he : e = 0 ∨ e = 1) (hK : Convex ℝ K)
    (hφ : IsStrictFinger e r K φ) (he₀ : e₀ ∈ K) (he₁ : e₁ ∈ K) (hxt : xt ∈ Icc (0 : ℝ) 1)
    (hx : |xt - e| ≤ r) (hd : xt + d * 4 = e) (hv : v ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : lineFinger φ e₀ e₁ xt d v (t, 0) ∈ wallBox e r K := by
  have hb := wallFinger_fst_mem he hxt hd ht
  have hXm : (1 - v) * ((φ (t, 0)).1.1 : ℝ) + v * (xt + d * (2 - 4 * t) ^ 2) ∈
      Icc (0 : ℝ) 1 := by
    have h := convex_Icc (0 : ℝ) 1 (φ (t, 0)).1.1.2 hb (sub_nonneg.2 hv.2) hv.1
      (sub_add_cancel 1 v)
    simpa only [smul_eq_mul] using h
  have hφt := hφ.mem_wallBox t ht
  refine ⟨?_, ?_⟩
  · change |((projIcc (0 : ℝ) 1 zero_le_one
      ((1 - v) * ((φ (t, 0)).1.1 : ℝ) + v * (xt + d * (2 - 4 * t) ^ 2)) : Icc (0 : ℝ) 1) : ℝ) -
        e| ≤ r
    rw [projIcc_of_mem zero_le_one hXm]
    have h1 := abs_le.1 hφt.1
    have h2 := abs_le.1 ((abs_wallFinger_fst_sub_le hd ht).trans hx)
    have h := convex_Icc (e - r) (e + r)
      (⟨by linarith [h1.1], by linarith [h1.2]⟩ : ((φ (t, 0)).1.1 : ℝ) ∈ Icc (e - r) (e + r))
      (⟨by linarith [h2.1], by linarith [h2.2]⟩ :
        xt + d * (2 - 4 * t) ^ 2 ∈ Icc (e - r) (e + r))
      (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
    simp only [smul_eq_mul] at h
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hw : e₀ + Real.smoothTransition ((3 - 4 * t) / 2) • (e₁ - e₀) ∈ K :=
      hK.add_smul_sub_mem he₀ he₁
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have h := hK hφt.2 hw (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
    have e' : (((lineFinger φ e₀ e₁ xt d v (t, 0)).1.2,
        (lineFinger φ e₀ e₁ xt d v (t, 0)).2) : ℝ × ℝ) =
        (1 - v) • ((φ (t, 0)).1.2, (φ (t, 0)).2) +
          v • (e₀ + Real.smoothTransition ((3 - 4 * t) / 2) • (e₁ - e₀)) := by
      refine Prod.ext ?_ ?_
      · simp only [lineFinger, stripPt, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      · simp only [lineFinger, stripPt, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
          add_zero]
    rw [e']
    exact h

end Line

/-! ### The family of germs -/

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The straight line to the finger of a box.**  A strict finger in a box at a wall which no
core of a germ of a tangle meets, over a rectangle in a gap of the ends of the germ on this
wall, is moved by a family of germs beside the germ to the finger `wallFinger e₀ e₁ xt d` of
the box, for two points `e₀`, `e₁` of the rectangle in the order of the ends of the strict
finger and a turn at a depth `xt` in the box. -/
theorem exists_isTangleGermFamily_wallFinger {a₀ : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a₀) {e r y₀ y₁ h₀ h₁ : ℝ}
    (he : e = 0 ∨ e = 1) (hr1 : r < 1)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a₀ k s ∉ wallBox e r (Icc y₀ y₁ ×ˢ Icc h₀ h₁))
    (hgap : IsGapRect a₀ e y₀ y₁ h₀ h₁)
    (hφ : IsStrictFinger e r (Icc y₀ y₁ ×ˢ Icc h₀ h₁) φ) {e₀ e₁ : ℝ × ℝ}
    (he₀ : e₀ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁) (he₁ : e₁ ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁)
    (hy : 0 < (2 * e - 1) * (e₁.1 - e₀.1)) (hh : e₀.2 < e₁.2) {xt d : ℝ}
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hx : |xt - e| ≤ r) (hxe : xt ≠ e) (hd : xt + d * 4 = e) :
    ∃ Φ : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun _ => c)
        (fun u => Fin.snoc a₀ (Φ u)) ∧ Φ 0 = φ ∧ Φ 1 = wallFinger e₀ e₁ xt d := by
  have hK : Convex ℝ (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := (convex_Icc y₀ y₁).prod (convex_Icc h₀ h₁)
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have he01 : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  refine ⟨fun u => lineFinger φ e₀ e₁ xt d (Real.smoothTransition u),
    ⟨fun i => ?_, fun j => ?_, fun u _ => ?_⟩, ?_, ?_⟩
  · exact (hg.closed.1 i).comp contDiff_snd.contMDiff
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      refine contMDiffOn_lineFinger hφ.contMDiffOn e₀ e₁ xt d
        (V := fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1) (π := fun q : ℝ × ℝ × ℝ => q.2)
        (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn contDiff_snd.contDiffOn
        (fun q hq => hq.2) fun q hq => ?_
      have h := convex_Icc (0 : ℝ) 1 (φ q.2).1.1.2 (wallFinger_fst_mem he hxt hd hq.2.1)
        (sub_nonneg.2 (hσ q.1).2) (hσ q.1).1 (sub_add_cancel 1 _)
      simpa only [smul_eq_mul] using h
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2
  · refine Skein.Bigon.IsTangleGerm.snoc hg
      (isTangleGerm_lineFinger he hr1 hφ hy hh hxt hx hxe hd (hσ u))
      (fun k s hs t ht hEq => ?_) (fun j t ht t' ht' hw hEq => ?_)
    · exact hfree k s hs (hEq ▸ lineFinger_mem_wallBox he hK hφ he₀ he₁ hxt hx hd (hσ u) ht)
    · -- an end of the germ on the wall of the finger is off the rectangle of the box
      have ht'1 : t' ∈ Icc (0 : ℝ) 1 := by
        rcases ht' with rfl | rfl
        · exact left_mem_Icc.2 zero_le_one
        · exact right_mem_Icc.2 zero_le_one
      have hbox := lineFinger_mem_wallBox he hK hφ he₀ he₁ hxt hx hd (hσ u) ht'1
      have hXe : (1 - Real.smoothTransition u) * ((φ (t', 0)).1.1 : ℝ) +
          Real.smoothTransition u * (xt + d * (2 - 4 * t') ^ 2) = e := by
        rw [(hφ.fst_eq_iff t' ht'1).2 ht', (wallFinger_fst_eq_iff hxe hd t').2 ht']
        ring
      have hwall : ((lineFinger φ e₀ e₁ xt d (Real.smoothTransition u) (t', 0)).1.1 : ℝ) =
          e := by
        change ((projIcc (0 : ℝ) 1 zero_le_one ((1 - Real.smoothTransition u) *
          ((φ (t', 0)).1.1 : ℝ) + Real.smoothTransition u * (xt + d * (2 - 4 * t') ^ 2)) :
            Icc (0 : ℝ) 1) : ℝ) = e
        rw [hXe, projIcc_of_mem zero_le_one he01]
      obtain ⟨b, rfl⟩ : ∃ b : Bool, t = endParam b := by
        rcases ht with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      rcases hgap j b (hw.trans hwall) with h | h
      · exact (lt_of_lt_of_le h.2 hbox.2.2.1).ne hEq
      · exact (lt_of_le_of_lt hbox.2.2.2 h.2).ne' hEq
  · change lineFinger φ e₀ e₁ xt d (Real.smoothTransition 0) = φ
    rw [Real.smoothTransition.zero, lineFinger_zero]
  · change lineFinger φ e₀ e₁ xt d (Real.smoothTransition 1) = wallFinger e₀ e₁ xt d
    rw [Real.smoothTransition.one, lineFinger_one]

end Skein.Bigon
