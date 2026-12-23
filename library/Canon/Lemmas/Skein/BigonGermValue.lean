/-
The value of a germ of a tangle of the bigon.
-/
import Canon.Lemmas.Skein.BigonBoxFamily
import Canon.Lemmas.Skein.BigonBoxReverse
import Canon.Lemmas.Skein.BigonBoxValue
import Canon.Lemmas.Skein.BigonCollarFamily
import Canon.Lemmas.Skein.BigonCollarReverse
import Canon.Lemmas.Skein.Wall.GermReparam

/-!
# The value of a germ of a tangle of the bigon

A germ of a tangle of the thickened strip has a collar at the time `1`, which is a germ straight
near the walls for all small widths; the image of this collar in the box is a framed tangle, and
the biangle invariant of its class does not depend on the width nor on the image chosen.  This
is the *value* of the germ, for given words of states on the two edges.  The value is constant
along families of germs, and it does not depend on the parameters of the germ: a germ which is
another one with other parameters, to first order along the cores, is joined to it by a family
of germs up to the renumbering and the reversal of components
(`Skein.KRel.IsTangleGerm.exists_isTangleGermFamily_of_isReparam`), and reversing components of
a framed tangle in the box does not change its value (`Skein.Bigon.boxValue_reverse`).

## Main definitions

* `Skein.Bigon.IsCollarWidth c a δ`: the collars of all widths `≤ δ` at the time `1` are germs.
* `Skein.Bigon.IsGermValue w b c a s t v`: `v` is the value of the germ `(c, a)`.

## Main results

* `Skein.Bigon.existsUnique_isGermValue`: every germ has exactly one value.
* `Skein.Bigon.IsGermValue.of_isTangleGermFamily`: the value is constant along a family of
  germs.
* `Skein.Bigon.IsGermValue.of_isReparam`: the value does not depend on the parameters.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The width `δ` is a collar width of the germ `(c, a)`: the collars of all widths `≤ δ` at
the time `1` are germs. -/
def IsCollarWidth (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ δ' ∈ Ioc 0 δ,
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => collarClosed 1 (c i)) (fun j => collarArc δ' 1 (a j))

/-- `v` is the value of the germ `(c, a)` for the states `s` on the left edge and `t` on the
right edge, read upwards: the value of the image in the box of a collar of the germ. -/
def IsGermValue (w : Rˣ) (b : Bool) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (s t : List ℤˣ) (v : R) : Prop :=
  ∃ (δ : ℝ) (B : FramedTangleB m n), IsCollarWidth c a δ ∧
    IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B ∧
    v = boxValue w b B s t

variable {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### Collar widths -/

/-- A smaller positive width than a collar width is a collar width. -/
theorem IsCollarWidth.mono {δ δ' : ℝ} (h : IsCollarWidth c a δ) (hpos : 0 < δ')
    (hle : δ' ≤ δ) : IsCollarWidth c a δ' :=
  ⟨hpos, hle.trans h.2.1, fun δ'' hδ'' => h.2.2 δ'' ⟨hδ''.1, hδ''.2.trans hle⟩⟩

/-- The collar at the time `1` of a germ, of a width which is a collar width, is a germ. -/
theorem IsCollarWidth.isTangleGerm {δ : ℝ} (h : IsCollarWidth c a δ) :
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) :=
  h.2.2 δ ⟨h.1, le_rfl⟩

/-- Every germ has a collar width. -/
theorem exists_isCollarWidth
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) :
    ∃ δ : ℝ, IsCollarWidth c a δ := by
  obtain ⟨δ₀, hpos, hle, hfam⟩ := exists_collarWidth h.isTangleGermFamily_const
  refine ⟨δ₀, hpos, hle, fun δ' hδ' => ?_⟩
  exact (hfam (fun _ => δ') (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
    contDiff_const (fun _ => hδ') (fun _ => ⟨zero_le_one, le_rfl⟩)
      fun _ => ⟨le_rfl, zero_le_one⟩).isTangleGerm (u := 0) ⟨le_rfl, zero_le_one⟩

/-- The collar of a germ of a collar width has an image in the box. -/
theorem IsCollarWidth.exists_isBoxModel
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {δ : ℝ}
    (hδ : IsCollarWidth c a δ) :
    ∃ B : FramedTangleB m n,
      IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B :=
  Bigon.exists_isBoxModel hδ.isTangleGerm (isStraightEnded_collar h ⟨hδ.1, hδ.2.1⟩)

/-! ### The value of a germ -/

/-- Two images in the box of collars of one germ, of two collar widths, have the same value:
the widths are joined by a path of collar widths, along which the collars form a family of germs
straight near the walls. -/
theorem boxValue_eq_of_isCollarWidth (w : Rˣ) (b : Bool)
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {δ δ' : ℝ}
    (hδ : IsCollarWidth c a δ) (hδ' : IsCollarWidth c a δ') {B B' : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B)
    (hB' : IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ' 1 (a j)) B')
    (s t : List ℤˣ) : boxValue (R := R) w b B s t = boxValue w b B' s t := by
  -- the path of widths
  set ζ : ℝ → ℝ := fun v => δ + (δ' - δ) * Real.smoothTransition v with hζ
  have hζc : ContDiff ℝ ∞ ζ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hζ0 : ζ 0 = δ := by simp [hζ]
  have hζ1 : ζ 1 = δ' := by simp [hζ]
  have hmem : ∀ v, ζ v ∈ Ioc 0 (max δ δ') := fun v => by
    have h0 := Real.smoothTransition.nonneg v
    have h1 := Real.smoothTransition.le_one v
    have e : ζ v = (1 - Real.smoothTransition v) * δ + Real.smoothTransition v * δ' := by
      simp only [hζ]
      ring
    constructor
    · rw [e]
      rcases h0.eq_or_lt with h00 | h00
      · rw [← h00]
        simpa using hδ.1
      · have := mul_pos h00 hδ'.1
        have := mul_nonneg (sub_nonneg.2 h1) hδ.1.le
        linarith
    · rw [e]
      have := mul_le_mul_of_nonneg_left (le_max_left δ δ') (sub_nonneg.2 h1)
      have := mul_le_mul_of_nonneg_left (le_max_right δ δ') h0
      nlinarith
  have hmax : IsCollarWidth c a (max δ δ') := by
    rcases max_cases δ δ' with hm | hm
    · rw [hm.1]
      exact hδ
    · rw [hm.1]
      exact hδ'
  have hfam := isTangleGermFamily_collar_width h hζc
    (fun v => ⟨(hmem v).1, (hmem v).2.trans hmax.2.1⟩) fun v => hmax.2.2 (ζ v) (hmem v)
  obtain ⟨F, hF, hF0, hF1⟩ := exists_isSmoothFamily_isBoxModel hfam fun u _ =>
    isStraightEnded_collar h ⟨(hmem u).1, (hmem u).2.trans hmax.2.1⟩
  rw [hζ0] at hF0
  rw [hζ1] at hF1
  rw [boxValue_eq_of_isReparam w b (hB.isReparam hF0) s t,
    boxValue_eq_of_isSmoothFamily w b hF s t,
    boxValue_eq_of_isReparam w b (hF1.isReparam hB') s t]

/-- **The value of a germ.**  Every germ has a value, and only one. -/
theorem existsUnique_isGermValue (w : Rˣ) (b : Bool)
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (s t : List ℤˣ) :
    ∃! v : R, IsGermValue w b c a s t v := by
  obtain ⟨δ, hδ⟩ := exists_isCollarWidth h
  obtain ⟨B, hB⟩ := hδ.exists_isBoxModel h
  refine ⟨boxValue w b B s t, ⟨δ, B, hδ, hB, rfl⟩, ?_⟩
  rintro v ⟨δ', B', hδ', hB', rfl⟩
  exact boxValue_eq_of_isCollarWidth w b h hδ' hδ hB' hB s t

/-- The value of a germ is the value of every image in the box of every collar of a collar
width. -/
theorem IsGermValue.eq_boxValue {w : Rˣ} {b : Bool}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {s t : List ℤˣ} {v : R}
    (hv : IsGermValue w b c a s t v) {δ : ℝ} (hδ : IsCollarWidth c a δ) {B : FramedTangleB m n}
    (hB : IsBoxModel (fun i => collarClosed 1 (c i)) (fun j => collarArc δ 1 (a j)) B) :
    v = boxValue w b B s t :=
  (existsUnique_isGermValue w b h s t).unique hv ⟨δ, B, hδ, hB, rfl⟩

/-- **The value along a family of germs.**  The value is constant along a family of germs. -/
theorem IsGermValue.of_isTangleGermFamily {w : Rˣ} {b : Bool}
    {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) {s t : List ℤˣ} {v : R}
    (hv : IsGermValue w b (C 0) (A 0) s t v) : IsGermValue w b (C 1) (A 1) s t v := by
  have h01 : ∀ v : ℝ, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  obtain ⟨δ₀, hpos, hle, hfam⟩ := exists_collarWidth h
  have hG := hfam (fun _ => δ₀) (fun _ => 1) Real.smoothTransition contDiff_const contDiff_const
    Real.smoothTransition.contDiff (fun _ => ⟨hpos, le_rfl⟩) (fun _ => ⟨zero_le_one, le_rfl⟩) h01
  obtain ⟨F, hF, hF0, hF1⟩ := exists_isSmoothFamily_isBoxModel hG fun u _ =>
    isStraightEnded_collar (h.isTangleGerm (h01 u)) ⟨hpos, hle⟩
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at hF0 hF1
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, IsCollarWidth (C u) (A u) δ₀ := fun u hu =>
    ⟨hpos, hle, fun δ' hδ' => (hfam (fun _ => δ') (fun _ => 1) (fun _ => u) contDiff_const
      contDiff_const contDiff_const (fun _ => hδ') (fun _ => ⟨zero_le_one, le_rfl⟩)
        fun _ => hu).isTangleGerm (u := 0) ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨δ₀, F 1, hw 1 ⟨zero_le_one, le_rfl⟩, hF1, ?_⟩
  rw [hv.eq_boxValue (h.isTangleGerm ⟨le_rfl, zero_le_one⟩) (hw 0 ⟨le_rfl, zero_le_one⟩) hF0]
  exact boxValue_eq_of_isSmoothFamily w b hF s t

/-! ### The value does not depend on the parameters -/

/-- **The value of a germ with components renumbered and reversed.**  The germ `(c, a)` with
its components renumbered and some of them run backwards has the values of `(c, a)`: the image
in the box of its collar is, up to the parameters, the image of the collar of `(c, a)` with
components reversed. -/
theorem IsGermValue.of_reverse {w : Rˣ} {b : Bool}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (ε : Fin n → Bool) (η : Fin m → Bool)
    (h₀ : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i p => c (σ i) (if ε i then -p.1 else p.1, p.2))
      (fun j p => a (τ j) (if η j then 1 - p.1 else p.1, p.2)))
    {s t : List ℤˣ} {v : R}
    (hv : IsGermValue w b (fun i p => c (σ i) (if ε i then -p.1 else p.1, p.2))
      (fun j p => a (τ j) (if η j then 1 - p.1 else p.1, p.2)) s t v) :
    IsGermValue w b c a s t v := by
  obtain ⟨δ₀, -, hδ₀, -, -⟩ := id hv
  obtain ⟨δ', hδ'⟩ := exists_isCollarWidth h
  have hpos : 0 < min δ₀ δ' := lt_min hδ₀.1 hδ'.1
  have hw₀ := hδ₀.mono hpos (min_le_left _ _)
  have hw := hδ'.mono hpos (min_le_right _ _)
  obtain ⟨B₁, hB₁⟩ := hw₀.exists_isBoxModel h₀
  obtain ⟨B, hB⟩ := hw.exists_isBoxModel h
  refine ⟨min δ₀ δ', B, hw, hB, ?_⟩
  rw [hv.eq_boxValue h₀ hw₀ hB₁,
    ← boxValue_reverse w b B (fun j => η (τ.symm j)) (fun i => ε (σ.symm i)) s t]
  refine boxValue_eq_of_isReparam w b ?_ s t
  rw [FramedTangleB.isReparam_iff_isReparamOf]
  refine ⟨τ, σ, fun _ => id, fun _ => id, hB₁.1.trans hB.1.symm, hB₁.2.1.trans hB.2.1.symm,
    fun j => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t ht => ?_⟩,
    fun i => ⟨TangleB.isIncrDiffeo_id, fun t => rfl, fun t => ?_⟩⟩
  · have hmem : (if η j then 1 - t else t) ∈ Icc (0 : ℝ) 1 := TangleB.revParam_mem_Icc (η j) ht
    have h1 := hB.2.2.1 (τ j) _ hmem
    have h2 := hB₁.2.2.1 j t ht
    beta_reduce at h1 h2
    rw [collarArc_comp_revParam (min δ₀ δ') 1 (a (τ j)) (η j)] at h2
    constructor
    · change B.arc (τ j) (TangleB.revParam (η (τ.symm (τ j))) t) = B₁.arc j t
      rw [Equiv.symm_apply_apply, h2.1]
      exact h1.1
    · change B.arcFrame (τ j) (TangleB.revParam (η (τ.symm (τ j))) t) = B₁.arcFrame j t
      rw [Equiv.symm_apply_apply, h2.2]
      exact h1.2
  · have h1 := hB.2.2.2 (σ i) (if ε i then -t else t)
    have h2 := hB₁.2.2.2 i t
    beta_reduce at h1 h2
    constructor
    · change B.circle (σ i) (TangleB.negParam (ε (σ.symm (σ i))) t) = B₁.circle i t
      rw [Equiv.symm_apply_apply, h2.1]
      exact h1.1
    · change B.circleFrame (σ i) (TangleB.negParam (ε (σ.symm (σ i))) t) = B₁.circleFrame i t
      rw [Equiv.symm_apply_apply, h2.2]
      exact h1.2

/-- **The value does not depend on the parameters of the germ.**  Germs with the same cores and
the same tangent planes along them, up to changes of the parameters in either direction and a
renumbering, have the same values. -/
theorem IsGermValue.of_isReparam {w : Rˣ} {b : Bool} {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (hre : IsReparam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) c a c' a') {s t : List ℤˣ} {v : R}
    (hv : IsGermValue w b c a s t v) : IsGermValue w b c' a' s t v := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  obtain ⟨σ, τ, ε, η, C, A, hfam, hC0, hA0, hC1, hA1⟩ :=
    h.exists_isTangleGermFamily_of_isReparam hE orientation h' hre
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl : m = m' := Fin.equiv_iff_eq.1 ⟨τ⟩
  have h1 : IsGermValue w b (C 1) (A 1) s t v :=
    IsGermValue.of_isTangleGermFamily hfam (by rw [hC0, hA0]; exact hv)
  have h₀ := hfam.isTangleGerm (u := 1) ⟨zero_le_one, le_rfl⟩
  rw [hC1, hA1] at h1 h₀
  exact IsGermValue.of_reverse h' σ τ ε η h₀ h1

end Skein.Bigon
