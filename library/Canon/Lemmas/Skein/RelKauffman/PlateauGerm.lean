/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Frame
import Canon.Lemmas.Analysis.PlanePartials

/-!
# Changing a germ of band along the branches of a crossing

A germ of band is a smooth map `F` of the strip, seen near its core.  This file changes such a
germ along two pieces of its core, in two stages, without moving the vertical projection of the
core: in the first stage the field of the germ goes straight to the vertical field of a sign
`κ`, and the part of the germ beyond its first order is removed; in the second stage the height
of the core goes straight to a constant `ζ` and the field goes straight from the vertical field
to a horizontal field `N`.  The change is cut off along the band by two cut-offs `a` and `b`,
the second stage acting only where the first is complete.

The main result is that the changed germ is immersed at the core, at every stage, along a
piece of the core which runs horizontally along one coordinate axis, as soon as the field of
the germ is not parallel to the core on the wrong side: the certificate is linear algebra in
the coordinates.

## Main definitions

* `Skein.RelKauffmanCylinder.BranchData`, `Skein.RelKauffmanCylinder.branchTerm`,
  `Skein.RelKauffmanCylinder.plateauGerm`: the change of a germ along two branches.
* `Skein.RelKauffmanCylinder.stageA`, `Skein.RelKauffmanCylinder.stageB`: the two stages as
  functions of the time.

## Main results

* `Skein.RelKauffmanCylinder.plateauGerm_core`, `Skein.RelKauffmanCylinder.plateauGerm_one_one`:
  the core of the changed germ, and the plateau germ at the end.
* `Skein.RelKauffmanCylinder.injective_fderiv_plateauGerm_of_branch`,
  `Skein.RelKauffmanCylinder.injective_fderiv_plateauGerm_of_eq_zero`: the changed germ is
  immersed at the core.
* `Skein.RelKauffmanCylinder.exists_sign_eventually`: the sign of the vertical field for which
  the first stage keeps the germ immersed.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

/-! ### Linear algebra of the transversality -/

/-- The vertical unit vector of `ℝ³`. -/
def upVec : E3 := !₂[0, 0, 1]

/-- The coordinates of the vertical unit vector other than the height vanish. -/
theorem upVec_apply_of_ne {i : Fin 3} (hi : i ≠ 2) : upVec i = 0 := by
  fin_cases i
  · simp [upVec]
  · simp [upVec]
  · exact absurd rfl hi

/-- The height of the vertical unit vector. -/
theorem upVec_apply_two : upVec 2 = 1 := by simp [upVec]

/-- **Transversality along the first segment.**  Let the vector `X` have vanishing coordinate
`ip` and nonvanishing coordinate `iq`, two horizontal coordinates.  If the vector `f` has a
nonvanishing coordinate `ip`, or lies on the side of `κ` times the vertical vector of the line of
`X` in the vertical plane, then every vector of the segment from `f` to `κ` times the vertical
vector is linearly independent of `X`. -/
theorem eq_zero_of_smul_add_smul_segment_up {ip iq : Fin 3} (hip : ip ≠ 2) (hiq : iq ≠ 2)
    {X f : E3} {κ μ x y : ℝ} (hXp : X ip = 0) (hXq : X iq ≠ 0) (hκ : κ * κ = 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hc : f ip ≠ 0 ∨ 0 < κ * X iq * (X iq * f 2 - X 2 * f iq))
    (h : x • X + y • ((1 - μ) • f + (μ * κ) • upVec) = 0) : x = 0 ∧ y = 0 := by
  have hp := congrArg (fun v : E3 => v ip) h
  have hq := congrArg (fun v : E3 => v iq) h
  have hz := congrArg (fun v : E3 => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    upVec_apply_of_ne hip, upVec_apply_of_ne hiq, upVec_apply_two, hXp] at hp hq hz
  -- the determinant in the vertical plane of `X`
  have hdet : y * ((1 - μ) * (X iq * f 2 - X 2 * f iq) + μ * κ * X iq) = 0 := by
    linear_combination X iq * hz - X 2 * hq
  have hy : y = 0 := by
    rcases hc with hc | hc
    · rcases hμ1.eq_or_lt with h1 | h1
      · rw [h1] at hdet
        have h2 : y * (κ * X iq) = 0 := by linear_combination hdet
        have hκ0 : κ ≠ 0 := by
          rintro rfl
          simp at hκ
        exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hκ0 hXq)
      · have h2 : y * ((1 - μ) * f ip) = 0 := by linear_combination hp
        exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero (by linarith) hc)
    · have hpos : 0 < κ * X iq * ((1 - μ) * (X iq * f 2 - X 2 * f iq) + μ * κ * X iq) := by
        have e : κ * X iq * ((1 - μ) * (X iq * f 2 - X 2 * f iq) + μ * κ * X iq) =
            (1 - μ) * (κ * X iq * (X iq * f 2 - X 2 * f iq)) + μ * (κ * κ) * (X iq * X iq) := by
          ring
        rw [e, hκ]
        have hsq : 0 < X iq * X iq := mul_self_pos.2 hXq
        rcases hμ1.eq_or_lt with h1 | h1
        · rw [h1]; simpa using hsq
        · have := mul_pos (sub_pos.2 h1) hc
          have := mul_nonneg hμ0 hsq.le
          nlinarith
      have hne : (1 - μ) * (X iq * f 2 - X 2 * f iq) + μ * κ * X iq ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpos
        exact lt_irrefl _ hpos
      exact (mul_eq_zero.1 hdet).resolve_right hne
  rw [hy] at hq
  have hx : x * X iq = 0 := by linear_combination hq
  exact ⟨(mul_eq_zero.1 hx).resolve_right hXq, hy⟩

/-- **Transversality along the second segment.**  Let the vector `X` have vanishing coordinate
`ip` and nonvanishing coordinate `iq`, two horizontal coordinates, and let `N` be a horizontal
vector with vanishing coordinate `iq` and nonvanishing coordinate `ip`.  Then every vector of the
line through `κ` times the vertical vector and `N` is linearly independent of `X`. -/
theorem eq_zero_of_smul_add_smul_segment_normal {ip iq : Fin 3} (hip : ip ≠ 2) (hiq : iq ≠ 2)
    {X N : E3} {κ μ x y : ℝ} (hXp : X ip = 0) (hXq : X iq ≠ 0) (hκ : κ ≠ 0)
    (hNp : N ip ≠ 0) (hNq : N iq = 0) (hN2 : N 2 = 0)
    (h : x • X + y • ((1 - μ) • (κ • upVec) + μ • N) = 0) : x = 0 ∧ y = 0 := by
  have hp := congrArg (fun v : E3 => v ip) h
  have hq := congrArg (fun v : E3 => v iq) h
  have hz := congrArg (fun v : E3 => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    upVec_apply_of_ne hip, upVec_apply_of_ne hiq, upVec_apply_two, hXp, hNq, hN2] at hp hq hz
  have hx : x = 0 := by
    have hx' : x * X iq = 0 := by linear_combination hq
    exact (mul_eq_zero.1 hx').resolve_right hXq
  rw [hx] at hz
  have hy : y = 0 := by
    by_cases hμ : μ = 0
    · rw [hμ] at hz
      have h2 : y * κ = 0 := by linear_combination hz
      exact (mul_eq_zero.1 h2).resolve_right hκ
    · have h2 : y * (μ * N ip) = 0 := by linear_combination hp
      exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hμ hNp)
  exact ⟨hx, hy⟩

/-! ### The derivative of a map of the strip through its partial derivatives -/

/-- The field of a map of the strip along its core: the derivative across the strip. -/
def coreField (F : ℝ × ℝ → E3) (s : ℝ) : E3 := fderiv ℝ F (s, 0) (0, 1)

/-- The velocity of the core of a map of the strip. -/
def coreVel (F : ℝ × ℝ → E3) (s : ℝ) : E3 := fderiv ℝ F (s, 0) (1, 0)

/-- The derivative of a differentiable map of the strip across the strip, at the core. -/
theorem hasDerivAt_coreField {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) (s : ℝ) :
    HasDerivAt (fun τ => F (s, τ)) (coreField F s) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
  exact (hF (s, 0)).hasFDerivAt.comp_hasDerivAt 0 hγ

/-- The derivative of a differentiable map of the strip along its core. -/
theorem hasDerivAt_coreVel {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) (s : ℝ) :
    HasDerivAt (fun σ => F (σ, 0)) (coreVel F s) s := by
  have hγ : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  exact (hF (s, 0)).hasFDerivAt.comp_hasDerivAt s hγ

/-- A differentiable map of the strip whose two partial derivatives at a point are linearly
independent has injective derivative there. -/
theorem injective_fderiv_of_partials_indep {P : ℝ × ℝ → E3} {s τ : ℝ} {X V : E3}
    (hP : DifferentiableAt ℝ P (s, τ)) (hX : HasDerivAt (fun σ => P (σ, τ)) X s)
    (hV : HasDerivAt (fun t => P (s, t)) V τ)
    (h : ∀ x y : ℝ, x • X + y • V = 0 → x = 0 ∧ y = 0) :
    Function.Injective (fderiv ℝ P (s, τ)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hv
  have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, fderiv_apply_one_zero hP hX,
    fderiv_apply_zero_one hP hV] at hv
  obtain ⟨hx, hy⟩ := h x y hv
  rw [hx, hy]; rfl

/-! ### The change of a germ of band along the branches of a crossing -/

/-- The data of the change of a germ of band along one branch of a crossing: two cut-offs along
the band, the sign of the vertical field of the first stage, and the height and the field of the
plateau of the second stage. -/
structure BranchData where
  /-- The cut-off of the first stage, along the band. -/
  a : ℝ → ℝ
  /-- The cut-off of the second stage, along the band. -/
  b : ℝ → ℝ
  /-- The sign of the vertical field. -/
  κ : ℝ
  /-- The height of the plateau. -/
  ζ : ℝ
  /-- The field of the plateau. -/
  N : E3

/-- The change of the germ `F` of a band along one branch: the fraction `lA * a` of the way from
`F` to the germ with the same core and the vertical field `κ`, plus the fraction `lB * b` of the
way from that germ to the germ with the core at the height `ζ` over the core of `F` and the
field `N`. -/
def branchTerm (F : ℝ × ℝ → E3) (d : BranchData) (lA lB : ℝ) (p : ℝ × ℝ) : E3 :=
  (lA * d.a p.1) • (F (p.1, 0) + (p.2 * d.κ) • upVec - F p) +
    (lB * d.b p.1) • ((d.ζ - F (p.1, 0) 2) • upVec + p.2 • (d.N - d.κ • upVec))

/-- The germ `F` changed along two branches. -/
def plateauGerm (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) (lA lB : ℝ) (p : ℝ × ℝ) : E3 :=
  F p + branchTerm F d₁ lA lB p + branchTerm F d₂ lA lB p

/-- The change along a branch at a point of the core. -/
theorem branchTerm_core (F : ℝ × ℝ → E3) (d : BranchData) (lA lB s : ℝ) :
    branchTerm F d lA lB (s, 0) = (lB * d.b s * (d.ζ - F (s, 0) 2)) • upVec := by
  simp only [branchTerm, zero_mul, zero_smul, add_zero, sub_self, smul_zero, zero_add, smul_smul]

/-- Where both cut-offs of a branch vanish the germ is not changed. -/
theorem branchTerm_of_eq_zero (F : ℝ × ℝ → E3) (d : BranchData) (lA lB : ℝ) {s : ℝ}
    (ha : d.a s = 0) (hb : d.b s = 0) (τ : ℝ) : branchTerm F d lA lB (s, τ) = 0 := by
  simp only [branchTerm, ha, hb, mul_zero, zero_smul, add_zero]

/-- Where both cut-offs of a branch are `1`, at the end of both stages the germ is the plateau
germ. -/
theorem add_branchTerm_of_eq_one (F : ℝ × ℝ → E3) (d : BranchData) {s : ℝ}
    (ha : d.a s = 1) (hb : d.b s = 1) (τ : ℝ) :
    F (s, τ) + branchTerm F d 1 1 (s, τ) =
      F (s, 0) + (d.ζ - F (s, 0) 2) • upVec + τ • d.N := by
  simp only [branchTerm, ha, hb, mul_one, one_smul, mul_smul, smul_sub]
  abel

/-- The change along a branch is smooth in the two stages and the point. -/
theorem contDiff_branchTerm {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {d : BranchData}
    (ha : ContDiff ℝ ∞ d.a) (hb : ContDiff ℝ ∞ d.b) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => branchTerm F d q.1 q.2.1 q.2.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hlA : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have hlB : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hF0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => F (q.2.2.1, 0) :=
    hF.comp (hs.prodMk contDiff_const)
  have hFp : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => F q.2.2 :=
    hF.comp (contDiff_snd.comp contDiff_snd)
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => F (q.2.2.1, 0) 2 :=
    (contDiff_euclidean.1 hF0) 2
  unfold branchTerm
  exact ((hlA.mul (ha.comp hs)).smul ((hF0.add ((hτ.mul contDiff_const).smul
    contDiff_const)).sub hFp)).add ((hlB.mul (hb.comp hs)).smul
    (((contDiff_const.sub hh).smul contDiff_const).add (hτ.smul contDiff_const)))

/-- The changed germ is smooth in the two stages and the point. -/
theorem contDiff_plateauGerm {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {d₁ d₂ : BranchData}
    (ha₁ : ContDiff ℝ ∞ d₁.a) (hb₁ : ContDiff ℝ ∞ d₁.b) (ha₂ : ContDiff ℝ ∞ d₂.a)
    (hb₂ : ContDiff ℝ ∞ d₂.b) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => plateauGerm F d₁ d₂ q.1 q.2.1 q.2.2 := by
  unfold plateauGerm
  exact ((hF.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_branchTerm hF ha₁ hb₁)).add
    (contDiff_branchTerm hF ha₂ hb₂)

/-- The derivative of the change along a branch across the strip, at the core. -/
theorem hasDerivAt_branchTerm_snd {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) (d : BranchData)
    (lA lB s : ℝ) :
    HasDerivAt (fun τ => branchTerm F d lA lB (s, τ))
      ((lA * d.a s) • (d.κ • upVec - coreField F s) +
        (lB * d.b s) • (d.N - d.κ • upVec)) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => (τ * d.κ) • upVec) (d.κ • upVec) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.κ).smul_const upVec
  have h2 : HasDerivAt (fun τ : ℝ => F (s, 0) + (τ * d.κ) • upVec - F (s, τ))
      (d.κ • upVec - coreField F s) 0 := (h1.const_add _).sub (hasDerivAt_coreField hF s)
  have h3 : HasDerivAt (fun τ : ℝ => (d.ζ - F (s, 0) 2) • upVec + τ • (d.N - d.κ • upVec))
      (d.N - d.κ • upVec) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (d.N - d.κ • upVec)).const_add
      ((d.ζ - F (s, 0) 2) • upVec)
  exact (h2.const_smul (lA * d.a s)).add (h3.const_smul (lB * d.b s))

/-- The derivative of the change along a branch along the core. -/
theorem hasDerivAt_branchTerm_fst {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) {d : BranchData}
    (hb : Differentiable ℝ d.b) (lA lB s : ℝ) :
    HasDerivAt (fun σ => branchTerm F d lA lB (σ, 0))
      ((lB * (deriv d.b s * (d.ζ - F (s, 0) 2) - d.b s * coreVel F s 2)) • upVec) s := by
  have h0 : (fun σ => branchTerm F d lA lB (σ, 0)) =
      fun σ => (lB * (d.b σ * (d.ζ - F (σ, 0) 2))) • upVec :=
    funext fun σ => by rw [branchTerm_core, mul_assoc]
  rw [h0]
  have h1 : HasDerivAt (fun σ : ℝ => F (σ, 0) 2) (coreVel F s 2) s := by
    have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_coreVel hF s)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun σ : ℝ => d.b σ * (d.ζ - F (σ, 0) 2))
      (deriv d.b s * (d.ζ - F (s, 0) 2) + d.b s * (-coreVel F s 2)) s :=
    (hb s).hasDerivAt.fun_mul (h1.const_sub d.ζ)
  have h3 := (h2.const_mul lB).smul_const upVec
  have e : lB * (deriv d.b s * (d.ζ - F (s, 0) 2) + d.b s * (-coreVel F s 2)) =
      lB * (deriv d.b s * (d.ζ - F (s, 0) 2) - d.b s * coreVel F s 2) := by ring
  rw [e] at h3
  exact h3

/-- The changed germ does not depend on the order of the two branches. -/
theorem plateauGerm_comm (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) (lA lB : ℝ) :
    plateauGerm F d₁ d₂ lA lB = plateauGerm F d₂ d₁ lA lB := by
  funext p
  simp only [plateauGerm]
  abel

/-- The core of the changed germ: the core of the germ with changed heights. -/
theorem plateauGerm_core (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) (lA lB s : ℝ) :
    plateauGerm F d₁ d₂ lA lB (s, 0) = F (s, 0) +
      (lB * d₁.b s * (d₁.ζ - F (s, 0) 2) + lB * d₂.b s * (d₂.ζ - F (s, 0) 2)) • upVec := by
  simp only [plateauGerm, branchTerm_core, add_smul, add_assoc]

/-- Where all cut-offs vanish the germ is not changed. -/
theorem plateauGerm_of_eq_zero (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) (lA lB : ℝ) {s : ℝ}
    (ha₁ : d₁.a s = 0) (hb₁ : d₁.b s = 0) (ha₂ : d₂.a s = 0) (hb₂ : d₂.b s = 0) (τ : ℝ) :
    plateauGerm F d₁ d₂ lA lB (s, τ) = F (s, τ) := by
  simp only [plateauGerm, branchTerm_of_eq_zero F d₁ lA lB ha₁ hb₁,
    branchTerm_of_eq_zero F d₂ lA lB ha₂ hb₂, add_zero]

/-- At the beginning the germ is not changed. -/
theorem plateauGerm_zero_zero (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) (p : ℝ × ℝ) :
    plateauGerm F d₁ d₂ 0 0 p = F p := by
  simp only [plateauGerm, branchTerm, zero_mul, zero_smul, add_zero]

/-- Where the cut-offs of the first branch are `1` and those of the second vanish, the changed
germ is at the end the plateau germ of the first branch. -/
theorem plateauGerm_one_one (F : ℝ × ℝ → E3) (d₁ d₂ : BranchData) {s : ℝ}
    (ha₁ : d₁.a s = 1) (hb₁ : d₁.b s = 1) (ha₂ : d₂.a s = 0) (hb₂ : d₂.b s = 0) (τ : ℝ) :
    plateauGerm F d₁ d₂ 1 1 (s, τ) =
      F (s, 0) + (d₁.ζ - F (s, 0) 2) • upVec + τ • d₁.N := by
  simp only [plateauGerm, branchTerm_of_eq_zero F d₂ 1 1 ha₂ hb₂, add_zero,
    add_branchTerm_of_eq_one F d₁ ha₁ hb₁]

/-- The changed germ is periodic along the strip when the germ and the cut-offs are. -/
theorem plateauGerm_add_one {F : ℝ × ℝ → E3} (hF : ∀ s τ, F (s + 1, τ) = F (s, τ))
    {d₁ d₂ : BranchData} (ha₁ : ∀ s, d₁.a (s + 1) = d₁.a s) (hb₁ : ∀ s, d₁.b (s + 1) = d₁.b s)
    (ha₂ : ∀ s, d₂.a (s + 1) = d₂.a s) (hb₂ : ∀ s, d₂.b (s + 1) = d₂.b s) (lA lB s τ : ℝ) :
    plateauGerm F d₁ d₂ lA lB (s + 1, τ) = plateauGerm F d₁ d₂ lA lB (s, τ) := by
  simp only [plateauGerm, branchTerm, hF, ha₁, hb₁, ha₂, hb₂]

/-- The derivative of the changed germ across the strip, at the core: the changed field. -/
theorem hasDerivAt_plateauGerm_snd {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    (d₁ d₂ : BranchData) (lA lB s : ℝ) :
    HasDerivAt (fun τ => plateauGerm F d₁ d₂ lA lB (s, τ))
      (coreField F s + ((lA * d₁.a s) • (d₁.κ • upVec - coreField F s) +
          (lB * d₁.b s) • (d₁.N - d₁.κ • upVec)) +
        ((lA * d₂.a s) • (d₂.κ • upVec - coreField F s) +
          (lB * d₂.b s) • (d₂.N - d₂.κ • upVec))) 0 :=
  ((hasDerivAt_coreField hF s).add (hasDerivAt_branchTerm_snd hF d₁ lA lB s)).add
    (hasDerivAt_branchTerm_snd hF d₂ lA lB s)

/-- The derivative of the changed germ along the core: the velocity of the changed core. -/
theorem hasDerivAt_plateauGerm_fst {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F)
    {d₁ d₂ : BranchData} (hb₁ : Differentiable ℝ d₁.b) (hb₂ : Differentiable ℝ d₂.b)
    (lA lB s : ℝ) :
    HasDerivAt (fun σ => plateauGerm F d₁ d₂ lA lB (σ, 0))
      (coreVel F s +
        (lB * (deriv d₁.b s * (d₁.ζ - F (s, 0) 2) - d₁.b s * coreVel F s 2)) • upVec +
        (lB * (deriv d₂.b s * (d₂.ζ - F (s, 0) 2) - d₂.b s * coreVel F s 2)) • upVec) s :=
  ((hasDerivAt_coreVel hF s).add (hasDerivAt_branchTerm_fst hF hb₁ lA lB s)).add
    (hasDerivAt_branchTerm_fst hF hb₂ lA lB s)

/-- The changed germ is differentiable. -/
theorem differentiable_plateauGerm {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {d₁ d₂ : BranchData}
    (ha₁ : ContDiff ℝ ∞ d₁.a) (hb₁ : ContDiff ℝ ∞ d₁.b) (ha₂ : ContDiff ℝ ∞ d₂.a)
    (hb₂ : ContDiff ℝ ∞ d₂.b) (lA lB : ℝ) : Differentiable ℝ (plateauGerm F d₁ d₂ lA lB) := by
  have h := contDiff_plateauGerm hF ha₁ hb₁ ha₂ hb₂
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => plateauGerm F d₁ d₂ lA lB p :=
    h.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact h2.differentiable (by simp)

/-- **The changed germ is immersed at the core where no branch is active**: where all cut-offs
vanish, together with the derivatives of the cut-offs of the second stage. -/
theorem injective_fderiv_plateauGerm_of_eq_zero {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F)
    {d₁ d₂ : BranchData} (ha₁ : ContDiff ℝ ∞ d₁.a) (hb₁ : ContDiff ℝ ∞ d₁.b)
    (ha₂ : ContDiff ℝ ∞ d₂.a) (hb₂ : ContDiff ℝ ∞ d₂.b) (lA lB : ℝ) {s : ℝ}
    (h₁ : d₁.a s = 0 ∧ d₁.b s = 0 ∧ deriv d₁.b s = 0)
    (h₂ : d₂.a s = 0 ∧ d₂.b s = 0 ∧ deriv d₂.b s = 0)
    (himm : Function.Injective (fderiv ℝ F (s, 0))) :
    Function.Injective (fderiv ℝ (plateauGerm F d₁ d₂ lA lB) (s, 0)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hX := hasDerivAt_plateauGerm_fst hFd (hb₁.differentiable (by simp))
    (hb₂.differentiable (by simp)) lA lB s
  have hV := hasDerivAt_plateauGerm_snd hFd d₁ d₂ lA lB s
  simp only [h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2, mul_zero, zero_mul, sub_self,
    zero_smul, add_zero] at hX hV
  refine injective_fderiv_of_partials_indep
    (differentiable_plateauGerm hF ha₁ hb₁ ha₂ hb₂ lA lB (s, 0)) hX hV ?_
  intro x y hxy
  have e : fderiv ℝ F (s, 0) (x, y) = 0 := by
    have e1 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e1, map_add, map_smul, map_smul]
    exact hxy
  have e2 := himm (e.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩

/-- **The changed germ is immersed at the core along an active branch.**  At a parameter where
the second branch is not active and the core of the germ runs horizontally along the coordinate
`iq`, at constant coordinate `ip`: if the field of the germ satisfies the condition of the first
segment, the field `N` is horizontal along the coordinate `ip`, the second stage acts only
where the first cut-off is `1`, and the stages run one after the other, then the changed germ is
immersed at the core. -/
theorem injective_fderiv_plateauGerm_of_branch {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F)
    {d₁ d₂ : BranchData} (ha₁ : ContDiff ℝ ∞ d₁.a) (hb₁ : ContDiff ℝ ∞ d₁.b)
    (ha₂ : ContDiff ℝ ∞ d₂.a) (hb₂ : ContDiff ℝ ∞ d₂.b) {lA lB : ℝ}
    (hl : (0 ≤ lA ∧ lA ≤ 1 ∧ lB = 0) ∨ (lA = 1 ∧ 0 ≤ lB ∧ lB ≤ 1)) {s : ℝ}
    (h₂ : d₂.a s = 0 ∧ d₂.b s = 0 ∧ deriv d₂.b s = 0)
    {ip iq : Fin 3} (hip : ip ≠ 2) (hiq : iq ≠ 2)
    (hXp : coreVel F s ip = 0) (hXq : coreVel F s iq ≠ 0) (hκ : d₁.κ * d₁.κ = 1)
    (hNp : d₁.N ip ≠ 0) (hNq : d₁.N iq = 0) (hN2 : d₁.N 2 = 0)
    (hc : coreField F s ip ≠ 0 ∨ 0 < d₁.κ * coreVel F s iq *
      (coreVel F s iq * coreField F s 2 - coreVel F s 2 * coreField F s iq))
    (ha01 : 0 ≤ d₁.a s ∧ d₁.a s ≤ 1) (hb0 : d₁.b s = 0 → deriv d₁.b s = 0)
    (hba : d₁.b s ≠ 0 → d₁.a s = 1) :
    Function.Injective (fderiv ℝ (plateauGerm F d₁ d₂ lA lB) (s, 0)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hX := hasDerivAt_plateauGerm_fst hFd (hb₁.differentiable (by simp))
    (hb₂.differentiable (by simp)) lA lB s
  have hV := hasDerivAt_plateauGerm_snd hFd d₁ d₂ lA lB s
  simp only [h₂.1, h₂.2.1, h₂.2.2, mul_zero, zero_mul, sub_self, zero_smul, add_zero]
    at hX hV
  have hκ0 : d₁.κ ≠ 0 := by
    intro h0
    rw [h0] at hκ
    simp at hκ
  refine injective_fderiv_of_partials_indep
    (differentiable_plateauGerm hF ha₁ hb₁ ha₂ hb₂ lA lB (s, 0)) hX hV ?_
  intro x y hxy
  -- the first segment, with the fraction `μ`
  have key : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      x • coreVel F s + y • ((1 - μ) • coreField F s + (μ * d₁.κ) • upVec) = 0 →
      x = 0 ∧ y = 0 := fun μ h0 h1 h =>
    eq_zero_of_smul_add_smul_segment_up hip hiq hXp hXq hκ h0 h1 hc h
  rcases hl with ⟨hA0, hA1, hB⟩ | ⟨hA, hB0, hB1⟩
  · subst hB
    simp only [zero_mul, zero_smul, add_zero] at hxy
    refine key (lA * d₁.a s) (mul_nonneg hA0 ha01.1) (mul_le_one₀ hA1 ha01.1 ha01.2) ?_
    rw [← hxy]
    module
  · subst hA
    by_cases hb : d₁.b s = 0
    · simp only [hb, hb0 hb, mul_zero, zero_mul, sub_self, zero_smul, add_zero, one_mul]
        at hxy
      refine key (d₁.a s) ha01.1 ha01.2 ?_
      rw [← hxy]
      module
    · have ha : d₁.a s = 1 := hba hb
      simp only [ha, mul_one, one_smul] at hxy
      refine eq_zero_of_smul_add_smul_segment_normal (X := coreVel F s +
        (lB * (deriv d₁.b s * (d₁.ζ - F (s, 0) 2) - d₁.b s * coreVel F s 2)) • upVec)
        (μ := lB * d₁.b s) hip hiq ?_ ?_ hκ0 hNp hNq hN2 ?_
      · simp [hXp, upVec_apply_of_ne hip]
      · simpa [upVec_apply_of_ne hiq] using hXq
      · rw [← hxy]
        module

/-! ### The two stages -/

/-- The first stage of the change of the germs, as a function of the time: it runs during the
first half of the time. -/
def stageA (u : ℝ) : ℝ := Real.smoothTransition (2 * u)

/-- The second stage of the change of the germs, as a function of the time: it runs during the
second half of the time. -/
def stageB (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1)

/-- The first stage is smooth in the time. -/
theorem contDiff_stageA : ContDiff ℝ ∞ stageA :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The second stage is smooth in the time. -/
theorem contDiff_stageB : ContDiff ℝ ∞ stageB :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The first stage has not begun at the time `0`. -/
theorem stageA_zero : stageA 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The second stage has not begun at the time `0`. -/
theorem stageB_zero : stageB 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The first stage is complete at the time `1`. -/
theorem stageA_one : stageA 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

/-- The second stage is complete at the time `1`. -/
theorem stageB_one : stageB 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

/-- The second stage takes its values in `[0, 1]`. -/
theorem stageB_mem (u : ℝ) : 0 ≤ stageB u ∧ stageB u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The stages run one after the other: at every time the second stage has not begun or the
first is complete. -/
theorem stage_cases (u : ℝ) :
    (0 ≤ stageA u ∧ stageA u ≤ 1 ∧ stageB u = 0) ∨
      (stageA u = 1 ∧ 0 ≤ stageB u ∧ stageB u ≤ 1) := by
  rcases le_total u (1 / 2) with h | h
  · exact Or.inl ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _,
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  · exact Or.inr ⟨Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ### Maps of the strip seen through a diffeomorphism of space -/

/-- Composition with a differentiable map of space that has a differentiable left inverse
keeps the derivative of a map of the strip injective. -/
theorem injective_fderiv_comp_of_leftInverse {A B : E3 → E3} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (hAB : ∀ p, A (B p) = p) {P : ℝ × ℝ → E3} {q : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P q) (h : Function.Injective (fderiv ℝ P q)) :
    Function.Injective (fderiv ℝ (fun p => B (P p)) q) := by
  refine injective_fderiv_of_comp (P := A) (hA _) ((hB _).comp q hP) ?_
  have e : (A ∘ fun p => B (P p)) = P := funext fun p => hAB (P p)
  rw [e]
  exact h

/-- The vertical projection forgets a vertical translation. -/
theorem vertProj_add_smul_upVec (p : E3) (c : ℝ) : vertProj (p + c • upVec) = vertProj p := by
  ext i
  fin_cases i <;> simp [vertProj, upVec]

/-- The height after a vertical translation. -/
theorem add_smul_upVec_apply_two (p : E3) (c : ℝ) : (p + c • upVec) 2 = p 2 + c := by
  simp [upVec]

/-- The lift of the inverse of a diffeomorphism of the plane carries a vertical translate of a
lifted point to the vertical translate of the point. -/
theorem liftPlane_symm_liftPlane_add
    (g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (q : E3) (c : ℝ) :
    liftPlane g.symm (liftPlane g q + c • upVec) = q + c • upVec := by
  refine eq_of_vertProj_eq_of_height_eq ?_ ?_
  · rw [vertProj_liftPlane, vertProj_add_smul_upVec, vertProj_add_smul_upVec,
      vertProj_liftPlane]
    exact g.symm_apply_apply _
  · rw [liftPlane_apply_two, add_smul_upVec_apply_two, add_smul_upVec_apply_two,
      liftPlane_apply_two]

/-- The first coordinate of the lift of a map of the plane. -/
theorem liftPlane_apply_zero (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : E3) : liftPlane f p 0 = f (vertProj p) 0 := by
  simp [liftPlane]

/-- The second coordinate of the lift of a map of the plane. -/
theorem liftPlane_apply_one (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : E3) : liftPlane f p 1 = f (vertProj p) 1 := by
  simp [liftPlane]

/-- A vertical translation does not change the horizontal coordinates. -/
theorem add_smul_upVec_apply_of_ne (p : E3) (c : ℝ) {j : Fin 3} (hj : j ≠ 2) :
    (p + c • upVec) j = p j := by
  simp [upVec_apply_of_ne hj]

/-! ### The cores of periodic germs -/

/-- A coordinate of the velocity of the core of a map of the strip, when this coordinate of the
core is an affine function of the parameter near the point. -/
theorem coreVel_apply_of_eventually {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) {s c₀ c₁ : ℝ}
    (j : Fin 3) (h : ∀ᶠ σ in 𝓝 s, F (σ, 0) j = c₀ + c₁ * σ) : coreVel F s j = c₁ := by
  have h1 : HasDerivAt (fun σ : ℝ => F (σ, 0) j) (coreVel F s j) s := by
    have := (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coreVel hF s)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun σ : ℝ => c₀ + c₁ * σ) c₁ s := by
    simpa using ((hasDerivAt_id s).const_mul c₁).const_add c₀
  exact h1.unique (h2.congr_of_eventuallyEq h)

/-- A coordinate of the velocity of the core of a map of the strip along a window on which this
coordinate of the core is an affine function of the parameter of the window. -/
theorem coreVel_apply_of_window {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) {θ₀ ρ a b : ℝ}
    {m : ℤ} (j : Fin 3)
    (h : ∀ σ ϑ : ℝ, |ϑ| ≤ ρ → 2 * Real.pi * σ = θ₀ + ϑ + m * (2 * Real.pi) →
      F (σ, 0) j = a + b * ϑ)
    {s ϑ₀ : ℝ} (hϑ₀ : |ϑ₀| < ρ) (hs : 2 * Real.pi * s = θ₀ + ϑ₀ + m * (2 * Real.pi)) :
    coreVel F s j = 2 * Real.pi * b := by
  refine coreVel_apply_of_eventually hF (c₀ := a - b * (θ₀ + m * (2 * Real.pi))) j ?_
  have hcont : ContinuousAt (fun σ : ℝ => |2 * Real.pi * σ - θ₀ - m * (2 * Real.pi)|) s := by
    fun_prop
  have hlt : |2 * Real.pi * s - θ₀ - m * (2 * Real.pi)| < ρ := by
    rw [hs]
    have : θ₀ + ϑ₀ + m * (2 * Real.pi) - θ₀ - m * (2 * Real.pi) = ϑ₀ := by ring
    rwa [this]
  filter_upwards [hcont.eventually_lt continuousAt_const hlt] with σ hσ
  rw [h σ (2 * Real.pi * σ - θ₀ - m * (2 * Real.pi)) hσ.le (by ring)]
  ring

/-- The derivative of a map of the strip of period `1` is invariant under the integer
translations along the strip. -/
theorem fderiv_add_intCast_of_periodic {F : ℝ × ℝ → E3}
    (hper : ∀ s τ, F (s + 1, τ) = F (s, τ)) (s : ℝ) (m : ℤ) (τ : ℝ) :
    fderiv ℝ F (s + m, τ) = fderiv ℝ F (s, τ) := by
  have e : (fun p : ℝ × ℝ => F (p + ((m : ℝ), (0 : ℝ)))) = F := by
    funext p
    obtain ⟨p1, p2⟩ := p
    show F (p1 + m, p2 + 0) = F (p1, p2)
    rw [add_zero]
    exact apply_add_int_of_periodic hper m p1 p2
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (s, τ)) ((m : ℝ), (0 : ℝ))
  rw [e] at h
  rw [h]
  simp

/-- The field along the core of a periodic map of the strip is periodic. -/
theorem coreField_add_intCast {F : ℝ × ℝ → E3} (hper : ∀ s τ, F (s + 1, τ) = F (s, τ))
    (s : ℝ) (m : ℤ) : coreField F (s + m) = coreField F s := by
  simp only [coreField, fderiv_add_intCast_of_periodic hper]

/-- The velocity of the core of a periodic map of the strip is periodic. -/
theorem coreVel_add_intCast {F : ℝ × ℝ → E3} (hper : ∀ s τ, F (s + 1, τ) = F (s, τ))
    (s : ℝ) (m : ℤ) : coreVel F s = coreVel F (s + m) := by
  simp only [coreVel, fderiv_add_intCast_of_periodic hper]

/-- The field and the velocity of the core of a smooth map of the strip are continuous. -/
theorem continuous_coreField_coreVel {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) :
    Continuous (coreField F) ∧ Continuous (coreVel F) := by
  have h1 : Continuous fun s : ℝ => fderiv ℝ F (s, 0) :=
    (hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  exact ⟨h1.clm_apply continuous_const, h1.clm_apply continuous_const⟩

/-- **The sign of the vertical field.**  At a parameter where a germ of band is immersed and its
core runs horizontally along the coordinate `iq`, at constant coordinate `ip`, there is a sign
`κ` for which the condition of the first segment holds near the parameter. -/
theorem exists_sign_eventually {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {s₀ : ℝ}
    (himm : Function.Injective (fderiv ℝ F (s₀, 0))) {ip iq : Fin 3}
    (hall : ∀ i : Fin 3, i = ip ∨ i = iq ∨ i = 2) (hXp : coreVel F s₀ ip = 0)
    (hXq : coreVel F s₀ iq ≠ 0) :
    ∃ κ : ℝ, κ * κ = 1 ∧ ∀ᶠ s in 𝓝 s₀, coreField F s ip ≠ 0 ∨
      0 < κ * coreVel F s iq *
        (coreVel F s iq * coreField F s 2 - coreVel F s 2 * coreField F s iq) := by
  obtain ⟨hcf, hcv⟩ := continuous_coreField_coreVel hF
  have hcoord : ∀ (j : Fin 3) {G : ℝ → E3}, Continuous G → Continuous fun s => G s j :=
    fun j G hG => (EuclideanSpace.proj j).continuous.comp hG
  by_cases hp : coreField F s₀ ip = 0
  · -- the field lies in the vertical plane of the core, off the line of the core
    have hℓ : coreVel F s₀ iq * coreField F s₀ 2 - coreVel F s₀ 2 * coreField F s₀ iq ≠ 0 := by
      intro h0
      have hv : coreVel F s₀ iq • coreField F s₀ - coreField F s₀ iq • coreVel F s₀ = 0 := by
        ext i
        rcases hall i with rfl | rfl | rfl
        · simp [hp, hXp]
        · simp; ring
        · simp; linarith
      have e : fderiv ℝ F (s₀, 0) (-coreField F s₀ iq, coreVel F s₀ iq) = 0 := by
        have e1 : ((-coreField F s₀ iq, coreVel F s₀ iq) : ℝ × ℝ) =
            (-coreField F s₀ iq) • ((1 : ℝ), (0 : ℝ)) + coreVel F s₀ iq • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [e1, map_add, map_smul, map_smul, ← hv]
        simp only [coreField, coreVel]
        module
      have e2 := himm (e.trans (map_zero _).symm)
      exact hXq (congrArg Prod.snd e2)
    have hcontℓ : Continuous fun s => coreVel F s iq *
        (coreVel F s iq * coreField F s 2 - coreVel F s 2 * coreField F s iq) :=
      (hcoord iq hcv).mul (((hcoord iq hcv).mul (hcoord 2 hcf)).sub
        ((hcoord 2 hcv).mul (hcoord iq hcf)))
    rcases lt_or_gt_of_ne (mul_ne_zero hXq hℓ) with hneg | hpos
    · refine ⟨-1, by norm_num, ?_⟩
      have hev := hcontℓ.continuousAt.eventually_lt (continuousAt_const (y := (0 : ℝ))) hneg
      filter_upwards [hev] with s hs
      right
      nlinarith
    · refine ⟨1, by norm_num, ?_⟩
      have hev := (continuousAt_const (y := (0 : ℝ))).eventually_lt hcontℓ.continuousAt hpos
      filter_upwards [hev] with s hs
      right
      nlinarith
  · refine ⟨1, by norm_num, ?_⟩
    have hev := (hcoord ip hcf).continuousAt.eventually_ne hp
    filter_upwards [hev] with s hs
    exact Or.inl hs

end RelKauffmanCylinder

end Skein
