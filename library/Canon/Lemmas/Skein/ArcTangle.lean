/-
Stated tangles with a single arc: in the thickened half-plane and in the thickened strip.
-/
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBand
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Stated tangles with a single arc

The stated boundary tangle made of one rectangle, with a label at each of its two ends, and
explicit such tangles, used as examples and counterexamples of vertical arcs and of gluings.

In the thickened half-plane `EuclideanHalfSpace 2 × ℝ` the arcs have both ends over the boundary
line: they are vertical bands over curves `t ↦ (t (1 - t), g t)`, which leave the boundary line
at `t = 0`, run through the open half-plane and come back to the boundary line at `t = 1`.  In
the thickened strip `([0, 1] × ℝ) × ℝ` the arc runs across the strip, from one boundary line to
the other.

## Main definitions

* `Skein.arcTangle h ε₁ ε₂`: the stated tangle with the single rectangle `a`, where `h` says that
  `a` alone parametrises a boundary tangle; the end `t = 0` has the label `ε₁` and the end
  `t = 1` the label `ε₂`.
* `Skein.arch g`: the curve `t ↦ (t (1 - t), g t)` of the half-plane.
* `Skein.uTurnTangle h₀ h₁ hh ε₀ ε₁`: the vertical arc over the embedded arc `t ↦ (t (1 - t), t)`,
  from height `h₀` with label `ε₀` to height `h₁` with label `ε₁`.
* `Skein.teardropTangle ε₀ ε₁`: the vertically framed arc over the closed curve
  `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which leaves and reaches the boundary at one point;
  its projection is not an embedded arc.
* `Skein.stripPath`: the straight path `t ↦ (t, 0)` across the strip `[0, 1] × ℝ`.
* `Skein.stripTangle h₀ h₁ r hr ε₀ ε₁`: the vertical arc over the straight path across the
  strip, from height `h₀` with label `ε₀` to height `h₁` with label `ε₁`, of half-width `r`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The tangle of one rectangle -/

section ArcTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The stated boundary tangle with a single component, the rectangle `a '' ([0, 1] × [-1, 1])`,
whose end `t = 0` has the label `ε₁` and whose end `t = 1` has the label `ε₂`. -/
def arcTangle {a : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε₁ ε₂ : L) :
    StatedTangle I X L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a),
    bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁)),
    ⟨0, 1, fun i => i.elim0, fun _ => a, fun _ b => bif b then ε₂ else ε₁, h, rfl, rfl⟩⟩

section

variable {a : ℝ × ℝ → S × ℝ}
  (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) (ε₁ ε₂ : L)

/-- The set of points of the tangle with a single rectangle is the image of the rectangle. -/
theorem arcTangle_bands : (arcTangle h ε₁ ε₂).1.1 = a '' bandRect :=
  bandSystemSet_fin_zero_one _ a

/-- The ends with label `l` of the tangle with a single rectangle. -/
theorem mem_arcTangle_ends (l : L) (p : S × ℝ) :
    p ∈ (arcTangle h ε₁ ε₂).1.2 l ↔
      ∃ s ∈ Icc (-1 : ℝ) 1, (ε₁ = l ∧ a (0, s) = p) ∨ (ε₂ = l ∧ a (1, s) = p) :=
  mem_bandEnds_fin_one a (fun _ b => bif b then ε₂ else ε₁) l p

end

/-- The vertical band over a curve `γ` with height function `η` and half-width `r > 0`, taken over
the rectangle `[0, 1] × [-1, 1]`, consists of the points over some `γ t`, `t ∈ [0, 1]`, whose
height differs from `η t` by at most `r`. -/
theorem image_verticalBand_bandRect {F : Type*} (γ : ℝ → F) (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    verticalBand γ η r '' bandRect =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - η t| ≤ r} := by
  ext p
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨t, ht, rfl, ?_⟩
    simp only [verticalBand_apply, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hs)
  · rintro ⟨t, ht, e, hp⟩
    rw [abs_le] at hp
    refine ⟨(t, (p.2 - η t) / r), ⟨ht, ?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hr]
      linarith [hp.1]
    · rw [div_le_iff₀ hr]
      linarith [hp.2]
    · refine Prod.ext e.symm ?_
      simp only [verticalBand_apply]
      field_simp
      ring

end ArcTangle

/-! ### Arcs in the thickened half-plane -/

/-- The curve `t ↦ (t (1 - t), g t)` of the half-plane, which for `t ∈ [0, 1]` runs from the
boundary point `(0, g 0)` to the boundary point `(0, g 1)` through the open half-plane.  Outside
`[0, 1]` the first coordinate is replaced by `0`, so that the curve stays in the half-plane. -/
def arch (g : ℝ → ℝ) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (t * (1 - t)) 0, g t], by simp⟩

section Arch

variable {g : ℝ → ℝ}

/-- The first coordinate of `Skein.arch g t`. -/
theorem arch_val_zero (g : ℝ → ℝ) (t : ℝ) : (arch g t).val 0 = max (t * (1 - t)) 0 := rfl

/-- The second coordinate of `Skein.arch g t`. -/
theorem arch_val_one (g : ℝ → ℝ) (t : ℝ) : (arch g t).val 1 = g t := rfl

/-- Two points of the curve `Skein.arch g` with parameters in `[0, 1]` are equal exactly when
their two coordinates are. -/
theorem arch_eq_iff {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    arch g t = arch g t' ↔ t * (1 - t) = t' * (1 - t') ∧ g t = g t' := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h0' : 0 ≤ t' * (1 - t') := mul_nonneg ht'.1 (by linarith [ht'.2])
  constructor
  · intro h
    have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) h
    have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) h
    simp only [arch_val_zero, arch_val_one, max_eq_left h0, max_eq_left h0'] at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨e0, e1⟩
    simp only [arch, e0, e1]

/-- The curve `Skein.arch g` is smooth on `[0, 1]` when `g` is smooth. -/
theorem contMDiffOn_arch (hg : ContDiff ℝ ∞ g) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arch g) (Icc 0 1) := by
  apply Manifold.contMDiffOn_of_model_comp
  rw [contMDiffOn_iff_contDiffOn]
  have h : ContDiff ℝ ∞ (fun t : ℝ => (!₂[t * (1 - t), g t] : EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simp; fun_prop
    · simpa using hg
  refine h.contDiffOn.congr fun t ht => ?_
  have : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  simp [arch, max_eq_left this]

/-- The curve `Skein.arch g` has nonzero velocity at a point `t ∈ [0, 1]` where `t ≠ 1 / 2` or
the derivative of `g` does not vanish. -/
theorem mfderivWithin_arch_ne_zero (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ≠ 1 / 2 ∨ deriv g t ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arch g) (Icc 0 1) t ≠ 0 := by
  have hd := (contMDiffOn_arch hg).mdifferentiableOn (by simp) t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  rcases h with h | h
  · refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1 - 2 * t)
      (π := fun y : EuclideanHalfSpace 2 => y.val 0)
      (Manifold.mdifferentiableAt_halfSpace_coord 0 _) hd hu ?_ ?_
    · have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
      have a2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
        a1.mul (a1.const_sub 1)
      have e : (1 : ℝ) * (1 - t) + t * -1 = 1 - 2 * t := by ring
      rw [e] at a2
      have h1 : HasDerivWithinAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) (Icc 0 1) t :=
        a2.hasDerivWithinAt
      refine h1.congr (fun s hs => ?_) ?_
      · have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
        simp [arch_val_zero, max_eq_left this]
      · have : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
        simp [arch_val_zero, max_eq_left this]
    · intro e
      apply h
      linarith
  · refine Manifold.mfderivWithin_ne_zero_of_comp (c := deriv g t)
      (π := fun y : EuclideanHalfSpace 2 => y.val 1)
      (Manifold.mdifferentiableAt_halfSpace_coord 1 _) hd hu ?_ h
    exact ((hg.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt

/-- The curve `Skein.arch g` meets the boundary of the half-plane exactly at `t = 0` and
`t = 1`. -/
theorem arch_mem_boundary_iff (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch g t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, arch_val_zero]
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  rw [max_eq_left h0, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

/-- **An arch is a boundary tangle.**  Let `g` be smooth, with nonvanishing derivative at
`1 / 2`, so that the curve `Skein.arch g` has nonzero velocity.  Give it the height function
`t ↦ h₀ + (h₁ - h₀) t` and a half-width `r > 0` with `2 r < |h₀ - h₁|`.  If the curve does not
cross itself, except that its two end points may coincide, then the vertical band over it is a
boundary tangle of the thickened half-plane, with ends over the boundary. -/
theorem isTangleParam_arch (hg : ContDiff ℝ ∞ g) (hg' : deriv g (1 / 2) ≠ 0) {h₀ h₁ r : ℝ}
    (hr : 0 < r) (hh : 2 * r < |h₀ - h₁|)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, arch g t = arch g t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0))
    (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) c
      (fun _ : Fin 1 => verticalBand (arch g) (fun t => h₀ + (h₁ - h₀) * t) r) := by
  have e01 : |h₀ + (h₁ - h₀) * 0 - (h₀ + (h₁ - h₀) * 1)| = |h₀ - h₁| := by
    congr 1
    ring
  have e10 : |h₀ + (h₁ - h₀) * 1 - (h₀ + (h₁ - h₀) * 0)| = |h₀ - h₁| := by
    rw [abs_sub_comm, e01]
  refine isTangleParam_verticalArcs (γ := fun _ : Fin 1 => arch g)
    (η := fun _ t => h₀ + (h₁ - h₀) * t) (r := fun _ => r)
    (isBandFamily_fin_zero _ c) ?_ (fun _ => contMDiffOn_arch hg) ?_ (fun _ => by fun_prop)
    (fun _ => hr) ?_ (fun _ t ht => arch_mem_boundary_iff g ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro _ t ht
    refine mfderivWithin_arch_ne_zero hg ht ?_
    by_cases e : t = 1 / 2
    · right
      rw [e]
      exact hg'
    · exact Or.inl e
  · intro j j' t ht t' ht' e
    rcases hinj t ht t' ht' e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      rw [e01]
      linarith
    · right
      rw [e10]
      linarith
  · intro _
    exact ⟨(arch_mem_boundary_iff g (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
      (arch_mem_boundary_iff g (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · rintro j j' t (rfl | rfl) t' (rfl | rfl) -
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩
    · right
      rw [e01]
      linarith
    · right
      rw [e10]
      linarith
    · exact Or.inl ⟨Subsingleton.elim _ _, rfl⟩

end Arch

/-! ### The U-turn -/

/-- The U-turn `t ↦ (t (1 - t), t)` is injective. -/
theorem injective_arch_id : Function.Injective (arch id) := by
  intro t t' h
  have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) h
  simpa [arch_val_one] using this

/-- The vertical band over the U-turn `t ↦ (t (1 - t), t)`, with heights going linearly from `h₀`
to `h₁` and half-width `1 / 2`, is a boundary tangle when `1 < |h₀ - h₁|`. -/
theorem isTangleParam_uTurn {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) :=
  isTangleParam_arch contDiff_id (by simp) (by norm_num) (by linarith)
    (fun _ _ _ _ e => Or.inl (injective_arch_id e)) _

/-- The U-turn tangle of the thickened half-plane: the vertical arc over the embedded arc
`t ↦ (t (1 - t), t)`, which goes from the boundary point `(0, 0)` at height `h₀`, with label
`ε₀`, to the boundary point `(0, 1)` at height `h₁`, with label `ε₁`. -/
def uTurnTangle {L : Type*} (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle (isTangleParam_uTurn hh) ε₀ ε₁

/-! ### The teardrop -/

/-- The second coordinate of the teardrop curve. -/
def teardropCoord (t : ℝ) : ℝ :=
  t * (1 - t) * (1 - 2 * t)

/-- The second coordinate of the teardrop curve is smooth. -/
theorem contDiff_teardropCoord : ContDiff ℝ ∞ teardropCoord := by
  unfold teardropCoord
  fun_prop

/-- The derivative of the second coordinate of the teardrop curve at `1 / 2` is `-1 / 2`. -/
theorem deriv_teardropCoord_half : deriv teardropCoord (1 / 2) = -1 / 2 := by
  have a1 : HasDerivAt (fun s : ℝ => s) 1 (1 / 2 : ℝ) := hasDerivAt_id' _
  have h : HasDerivAt (fun s : ℝ => s * (1 - s) * (1 - 2 * s))
      ((1 * (1 - 1 / 2) + 1 / 2 * -1) * (1 - 2 * (1 / 2)) + 1 / 2 * (1 - 1 / 2) * -(2 * 1))
      (1 / 2 : ℝ) :=
    (a1.mul (a1.const_sub 1)).mul ((a1.const_mul 2).const_sub 1)
  have e : teardropCoord = fun s : ℝ => s * (1 - s) * (1 - 2 * s) := rfl
  rw [e, h.deriv]
  norm_num

/-- The teardrop curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` does not cross itself on `[0, 1]`,
except that it ends where it starts. -/
theorem arch_teardropCoord_eq {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : arch teardropCoord t = arch teardropCoord t') :
    t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  obtain ⟨e0, e1⟩ := (arch_eq_iff ht ht').1 e
  simp only [teardropCoord] at e1
  by_cases hz : t * (1 - t) = 0
  · have hz' : t' * (1 - t') = 0 := by rw [← e0, hz]
    rcases mul_eq_zero.1 hz with h | h <;> rcases mul_eq_zero.1 hz' with h' | h'
    · left; linarith
    · right; left; exact ⟨h, by linarith⟩
    · right; right; exact ⟨by linarith, h'⟩
    · left; linarith
  · left
    rw [← e0] at e1
    have := mul_left_cancel₀ hz e1
    linarith

/-- The start and the end of the teardrop curve are the same point. -/
theorem arch_teardropCoord_zero_eq_one : arch teardropCoord 0 = arch teardropCoord 1 := by
  simp [arch, teardropCoord]

/-- The vertical band over the teardrop curve, with heights going linearly from `0` to `1` and
half-width `1 / 4`, is a boundary tangle. -/
theorem isTangleParam_teardrop :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch teardropCoord) (fun t => 0 + (1 - 0) * t) (1 / 4)) :=
  isTangleParam_arch contDiff_teardropCoord (by rw [deriv_teardropCoord_half]; norm_num)
    (by norm_num) (by norm_num) (fun _ ht _ ht' e => arch_teardropCoord_eq ht ht' e) _

/-- The teardrop tangle of the thickened half-plane: the vertically framed arc over the closed
curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which leaves the boundary point `(0, 0)` at height
`0`, with label `ε₀`, and comes back to the same boundary point at height `1`, with label
`ε₁`. -/
def teardropTangle {L : Type*} (ε₀ ε₁ : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_teardrop ε₀ ε₁

/-! ### An arc across the thickened strip -/

/-- The straight path across the strip `[0, 1] × ℝ`: the curve `t ↦ (t, 0)`, which for
`t ∈ [0, 1]` runs from the boundary line `{0} × ℝ` to the boundary line `{1} × ℝ`.  Outside
`[0, 1]` the parameter is first projected to `[0, 1]`. -/
def stripPath (t : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one t, 0)

/-- The first coordinate of the straight path across the strip at time `t ∈ [0, 1]` is `t`. -/
theorem stripPath_fst_coe {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((stripPath t).1 : ℝ) = t := by
  simp [stripPath, projIcc_of_mem zero_le_one ht]

/-- The straight path across the strip is smooth on `[0, 1]`. -/
theorem contMDiffOn_stripPath :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ stripPath (Icc 0 1) :=
  contMDiffOn_projIcc.prodMk contMDiffOn_const

/-- The straight path across the strip has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_stripPath_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) stripPath (Icc 0 1) t ≠ 0 := by
  have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1) ((hπ.mdifferentiable (by simp)) _)
    ((contMDiffOn_stripPath.mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  exact (hasDerivWithinAt_id t _).congr (fun s hs => stripPath_fst_coe hs) (stripPath_fst_coe ht)

/-- The straight path across the strip is injective on `[0, 1]`. -/
theorem injOn_stripPath : InjOn stripPath (Icc 0 1) := by
  intro t ht t' ht' h
  rw [← stripPath_fst_coe ht, ← stripPath_fst_coe ht', h]

/-- The straight path across the strip meets the boundary exactly at its two end points. -/
theorem stripPath_mem_boundary_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripPath t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  have h1 : stripPath t ∈ Set.prod ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) univ ↔
      (stripPath t).1 = ⊥ ∨ (stripPath t).1 = ⊤ := by
    simp [Set.prod]
  rw [h1]
  have e := stripPath_fst_coe ht
  constructor
  · rintro (h | h)
    · left; rw [← e, h]; rfl
    · right; rw [← e, h]; rfl
  · rintro (h | h)
    · left; exact Subtype.ext (e.trans h)
    · right; exact Subtype.ext (e.trans h)

/-- A point of the strip `[0, 1] × ℝ` is a boundary point exactly when its first coordinate is
`0` or `1`. -/
theorem mem_boundary_strip_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ (z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  have h1 : z ∈ Set.prod ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) univ ↔ z.1 = ⊥ ∨ z.1 = ⊤ := by
    simp [Set.prod]
  rw [h1]
  constructor
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

/-- The two end points of the straight path across the strip lie on different connected components
of the boundary of the strip, its two boundary lines. -/
theorem connectedComponentIn_boundary_strip_ne :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (stripPath 0) ≠
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (stripPath 1) := by
  intro h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := (stripPath_mem_boundary_iff z0).2 (Or.inl rfl)
  have h1 := (stripPath_mem_boundary_iff z1).2 (Or.inr rfl)
  have hmem : stripPath 1 ∈ connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (stripPath 0) := by
    rw [h]
    exact mem_connectedComponentIn h1
  have hf : Continuous (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have himg := (isPreconnected_connectedComponentIn (F := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary
    (Icc (0 : ℝ) 1 × ℝ)) (x := stripPath 0)).image _ hf.continuousOn
  have hsub := himg.Icc_subset ⟨stripPath 0, mem_connectedComponentIn h0, stripPath_fst_coe z0⟩
    ⟨stripPath 1, hmem, stripPath_fst_coe z1⟩
  obtain ⟨z, hz, e⟩ := hsub (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hb := (mem_boundary_strip_iff z).1 (connectedComponentIn_subset _ _ hz)
  simp only at e
  rw [e] at hb
  norm_num at hb

/-- **An arc across the strip.**  The vertical band over the straight path across the strip
`[0, 1] × ℝ`, with heights going linearly from `h₀` to `h₁` and half-width `r > 0`, is a boundary
tangle with ends anywhere on the boundary.  Its two ends lie over different boundary lines, so
any two heights are allowed, equal ones included. -/
theorem isTangleParam_stripPath {h₀ h₁ r : ℝ} (hr : 0 < r)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c
      (fun _ : Fin 1 => verticalBand stripPath (fun t => h₀ + (h₁ - h₀) * t) r) := by
  refine isTangleParam_verticalArc c contMDiffOn_stripPath
    (fun t ht => mfderivWithin_stripPath_ne_zero ht) (by fun_prop) hr injOn_stripPath
    (fun t ht => stripPath_mem_boundary_iff ht) ?_ ?_ ?_
  · exact (stripPath_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  · exact (stripPath_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  · intro h
    exact absurd h connectedComponentIn_boundary_strip_ne

/-- The strip tangle: the vertical arc over the straight path `t ↦ (t, 0)` across the strip
`[0, 1] × ℝ`, of half-width `r`, which goes from the boundary point `(0, 0)` at height `h₀`, with
label `ε₀`, to the boundary point `(1, 0)` at height `h₁`, with label `ε₁`. -/
def stripTangle {L : Type*} (h₀ h₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ : L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  arcTangle (isTangleParam_stripPath (h₀ := h₀) (h₁ := h₁) hr _) ε₀ ε₁

section StripTangle

variable {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ : L)

/-- The points of the strip tangle: those over a point `(x, 0)` of the strip whose height differs
from `h₀ + (h₁ - h₀) x` by at most `r`. -/
theorem mem_stripTangle_bands (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 ↔
      q.1.2 = 0 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r := by
  rw [stripTangle, arcTangle_bands, image_verticalBand_bandRect _ _ hr]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    rw [e]
    exact ⟨rfl, by rw [stripPath_fst_coe ht]; exact hq⟩
  · rintro ⟨e, hq⟩
    refine ⟨(q.1.1 : ℝ), q.1.1.2, Prod.ext ?_ e, hq⟩
    simp [stripPath]

/-- The ends with label `l` of the strip tangle: the vertical segment of half-length `r` around
height `h₀` over the point `(0, 0)` if `ε₀ = l`, and the one around height `h₁` over the point
`(1, 0)` if `ε₁ = l`. -/
theorem mem_stripTangle_ends (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 l ↔
      q.1.2 = 0 ∧ ((ε₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - h₀| ≤ r) ∨
        (ε₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - h₁| ≤ r)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (x h : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
      (∃ s ∈ Icc (-1 : ℝ) 1, ((stripPath x, h + r * s) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) = q) ↔
        q.1.2 = 0 ∧ (q.1.1 : ℝ) = x ∧ |q.2 - h| ≤ r := by
    intro x h hx
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, stripPath_fst_coe hx, ?_⟩
      simp only [add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.2 hs)
    · rintro ⟨e, ex, hq⟩
      rw [abs_le] at hq
      refine ⟨(q.2 - h) / r, ⟨?_, ?_⟩, Prod.ext (Prod.ext (Subtype.ext ?_) e.symm) ?_⟩
      · rw [le_div_iff₀ hr]
        linarith [hq.1]
      · rw [div_le_iff₀ hr]
        linarith [hq.2]
      · rw [stripPath_fst_coe hx, ex]
      · simp only
        field_simp
        ring
  rw [stripTangle, mem_arcTangle_ends]
  simp only [verticalBand_apply, mul_zero, add_zero, mul_one, add_sub_cancel]
  constructor
  · rintro ⟨s, hs, ⟨hl, e⟩ | ⟨hl, e⟩⟩
    · obtain ⟨a, b, c⟩ := (key 0 h₀ h0).1 ⟨s, hs, e⟩
      exact ⟨a, Or.inl ⟨hl, b, c⟩⟩
    · obtain ⟨a, b, c⟩ := (key 1 h₁ h1).1 ⟨s, hs, e⟩
      exact ⟨a, Or.inr ⟨hl, b, c⟩⟩
  · rintro ⟨a, ⟨hl, b, c⟩ | ⟨hl, b, c⟩⟩
    · obtain ⟨s, hs, e⟩ := (key 0 h₀ h0).2 ⟨a, b, c⟩
      exact ⟨s, hs, Or.inl ⟨hl, e⟩⟩
    · obtain ⟨s, hs, e⟩ := (key 1 h₁ h1).2 ⟨a, b, c⟩
      exact ⟨s, hs, Or.inr ⟨hl, e⟩⟩

end StripTangle

/-! ### Cutting the arc across the strip in two -/

/-- The map of the strip `[0, 1] × ℝ` onto its left half `[0, 1 / 2] × ℝ`: `(x, y) ↦ (x / 2, y)`. -/
def stripLeft (z : Icc (0 : ℝ) 1 × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨(z.1 : ℝ) / 2, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)

/-- The map of the strip `[0, 1] × ℝ` onto its right half `[1 / 2, 1] × ℝ`:
`(x, y) ↦ ((x + 1) / 2, y)`. -/
def stripRight (z : Icc (0 : ℝ) 1 × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨((z.1 : ℝ) + 1) / 2, by constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)

/-- The two halves of the strip meet along the middle line: a point of the left half is a point
of the right half exactly when it is the image of `(1, y)` by the first map and of `(0, y)` by
the second. -/
theorem stripLeft_eq_stripRight_iff (z w : Icc (0 : ℝ) 1 × ℝ) :
    stripLeft z = stripRight w ↔ (z.1 : ℝ) = 1 ∧ (w.1 : ℝ) = 0 ∧ z.2 = w.2 := by
  constructor
  · intro h
    have e1 : ((stripLeft z).1 : ℝ) = (stripRight w).1 := by rw [h]
    have e2 : (stripLeft z).2 = (stripRight w).2 := by rw [h]
    simp only [stripLeft, stripRight] at e1 e2
    exact ⟨by linarith [z.1.2.2, w.1.2.1], by linarith [z.1.2.2, w.1.2.1], e2⟩
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (Subtype.ext ?_) h3
    simp only [stripLeft, stripRight]
    rw [h1, h2]
    norm_num

/-- A point of the strip goes to the boundary under the map onto the left half exactly when it
lies on the boundary line `x = 0`. -/
theorem stripLeft_mem_boundary_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    stripLeft z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ (z.1 : ℝ) = 0 := by
  rw [mem_boundary_strip_iff]
  simp only [stripLeft]
  constructor
  · rintro (h | h)
    · linarith
    · linarith [z.1.2.2]
  · intro h
    left
    linarith

/-- A point of the strip goes to the boundary under the map onto the right half exactly when it
lies on the boundary line `x = 1`. -/
theorem stripRight_mem_boundary_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    stripRight z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ (z.1 : ℝ) = 1 := by
  rw [mem_boundary_strip_iff]
  simp only [stripRight]
  constructor
  · rintro (h | h)
    · linarith [z.1.2.1]
    · linarith
  · intro h
    right
    linarith

section StripHalves

variable {L : Type*} {h₀ h₁ r : ℝ} (hr : 0 < r)

/-- The part of the strip tangle over the left half of the strip is, read in the coordinates of
the left half, the strip tangle from height `h₀` to the middle height `(h₀ + h₁) / 2`. -/
theorem stripTangle_bands_left (ε₀ ε₁ δ₀ δ₁ : L) :
    (stripTangle h₀ ((h₀ + h₁) / 2) r hr δ₀ δ₁).1.1 =
      Prod.map stripLeft id ⁻¹' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 := by
  ext q
  rw [mem_preimage, mem_stripTangle_bands, mem_stripTangle_bands]
  have e : h₀ + ((h₀ + h₁) / 2 - h₀) * (q.1.1 : ℝ) = h₀ + (h₁ - h₀) * ((q.1.1 : ℝ) / 2) := by ring
  simp only [Prod.map_fst, Prod.map_snd, id, stripLeft, e]

/-- The part of the strip tangle over the right half of the strip is, read in the coordinates of
the right half, the strip tangle from the middle height `(h₀ + h₁) / 2` to height `h₁`. -/
theorem stripTangle_bands_right (ε₀ ε₁ δ₀ δ₁ : L) :
    (stripTangle ((h₀ + h₁) / 2) h₁ r hr δ₀ δ₁).1.1 =
      Prod.map stripRight id ⁻¹' (stripTangle h₀ h₁ r hr ε₀ ε₁).1.1 := by
  ext q
  rw [mem_preimage, mem_stripTangle_bands, mem_stripTangle_bands]
  have e : (h₀ + h₁) / 2 + (h₁ - (h₀ + h₁) / 2) * (q.1.1 : ℝ) =
      h₀ + (h₁ - h₀) * (((q.1.1 : ℝ) + 1) / 2) := by ring
  simp only [Prod.map_fst, Prod.map_snd, id, stripRight, e]

/-- Over the boundary line `x = 0`, a point lies on an end of the left piece with label `l`
exactly when its image lies on an end of the whole strip tangle with label `l`, provided the two
tangles have the same label at `x = 0`. -/
theorem stripTangle_ends_left (ε₀ ε₁ δ₁ l : L) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (hp : (p.1.1 : ℝ) = 0) :
    p ∈ (stripTangle h₀ ((h₀ + h₁) / 2) r hr ε₀ δ₁).1.2 l ↔
      (stripLeft p.1, p.2) ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 l := by
  rw [mem_stripTangle_ends, mem_stripTangle_ends]
  simp only [stripLeft, hp]
  norm_num

/-- Over the boundary line `x = 1`, a point lies on an end of the right piece with label `l`
exactly when its image lies on an end of the whole strip tangle with label `l`, provided the two
tangles have the same label at `x = 1`. -/
theorem stripTangle_ends_right (ε₀ ε₁ δ₀ l : L) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (hp : (p.1.1 : ℝ) = 1) :
    p ∈ (stripTangle ((h₀ + h₁) / 2) h₁ r hr δ₀ ε₁).1.2 l ↔
      (stripRight p.1, p.2) ∈ (stripTangle h₀ h₁ r hr ε₀ ε₁).1.2 l := by
  rw [mem_stripTangle_ends, mem_stripTangle_ends]
  simp only [stripRight, hp]
  norm_num

/-- Along the middle line, where the end `x = 1` of the left piece meets the end `x = 0` of the
right piece, a point lies on an end of the left piece with label `l` exactly when the matching
point lies on an end of the right piece with label `l`, provided the two pieces have the same
label there. -/
theorem stripTangle_ends_middle (δ₀ μ δ₁ l : L) (p₁ p₂ : (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (h : stripLeft p₁.1 = stripRight p₂.1) (hq : p₁.2 = p₂.2) :
    p₁ ∈ (stripTangle h₀ ((h₀ + h₁) / 2) r hr δ₀ μ).1.2 l ↔
      p₂ ∈ (stripTangle ((h₀ + h₁) / 2) h₁ r hr μ δ₁).1.2 l := by
  obtain ⟨e1, e2, e3⟩ := (stripLeft_eq_stripRight_iff _ _).1 h
  rw [mem_stripTangle_ends, mem_stripTangle_ends]
  simp only [e1, e2, e3, hq]
  norm_num

end StripHalves

end Skein
