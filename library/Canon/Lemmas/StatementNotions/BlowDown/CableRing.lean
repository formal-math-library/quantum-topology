/-
A cable turned about a vertical axis with one closed curve round it.
-/
import Canon.Lemmas.Tangle.Ribbon.SpunCable

/-!
# A turned cable with a ring round it

A cable of strands is turned rigidly about a vertical axis and framed horizontally by the phase of
the turn; a closed curve with a framing runs in a thin shell round the cylinder of the cable.
Smooth paths of such data are isotopies with free ends.

## Main definitions

* `StatementNotions.BlowDown.IsCableRing` and `IsCableRing.tangle`: the data and the
  framed tangle.

## Main results

* `StatementNotions.BlowDown.IsCableRing.freeEndIsotopic`
* `StatementNotions.BlowDown.isCableRing_cylindrical`
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

open TangleB (IsGraphBraid IsGraphFraming)
open TangleB.Curve (graphRays graphFrames spunPath)

/-- The point with the cylindrical coordinates `(R, θ, z)` about the axis over `(x₀, 0)`. -/
def cylPoint (x₀ R θ z : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + R * cos θ, R * sin θ, z)

/-- The vector with the radial, angular and vertical components `a`, `A` and `b` at the angle
`θ`. -/
def cylVec (θ a A b : ℝ) : ℝ × ℝ × ℝ :=
  (a * cos θ - A * sin θ, a * sin θ + A * cos θ, b)

/-- Vectors at one angle are proportional when their components are. -/
theorem cylVec_eq_smul_iff {θ a A b c a' A' b' : ℝ} :
    cylVec θ a A b = c • cylVec θ a' A' b' ↔ a = c * a' ∧ A = c * A' ∧ b = c * b' := by
  simp only [cylVec, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, h3⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  · linear_combination cos θ * h1 + sin θ * h2 + (c * a' - a) * sin_sq_add_cos_sq θ
  · linear_combination -sin θ * h1 + cos θ * h2 + (c * A' - A) * sin_sq_add_cos_sq θ
  · subst h1 h2 h3
    exact ⟨by ring, by ring, rfl⟩

/-- The square of the distance of a point from the vertical axis over `(x₀, 0)`. -/
def axisDistSq (x₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - x₀) ^ 2 + p.2.1 ^ 2

/-- The distance from the axis is the radial coordinate. -/
theorem axisDistSq_cylPoint (x₀ R θ z : ℝ) : axisDistSq x₀ (cylPoint x₀ R θ z) = R ^ 2 := by
  simp only [axisDistSq, cylPoint]
  linear_combination R ^ 2 * sin_sq_add_cos_sq θ

/-- The velocity of a curve given in cylindrical coordinates. -/
theorem hasDerivAt_cylPoint {x₀ : ℝ} {R Θ Z : ℝ → ℝ} {R' Θ' Z' s : ℝ} (hR : HasDerivAt R R' s)
    (hΘ : HasDerivAt Θ Θ' s) (hZ : HasDerivAt Z Z' s) :
    HasDerivAt (fun s => cylPoint x₀ (R s) (Θ s) (Z s)) (cylVec (Θ s) R' (R s * Θ') Z') s := by
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ hZ)
  · exact ((hR.mul hΘ.cos).const_add x₀).congr_deriv (by ring)
  · exact (hR.mul hΘ.sin).congr_deriv (by ring)

/-- The cable has room for a ring at distances between `r - 2 ρ` and `r + 2 ρ` from the axis
over `(x₀, 0)`, inside the unit half-depth of the box and right of its left side. -/
structure IsRingRoom (cable : List (ℝ × Bool)) (x₀ r ρ H : ℝ) : Prop where
  sorted : cable.Pairwise fun q q' => q.1 < q'.1
  cable_mem : ∀ q ∈ cable, |q.1 - x₀| < r - 2 * ρ
  pos : 0 < ρ ∧ 2 * ρ < r
  lt_one : r + 2 * ρ < 1
  lt_centre : r + 2 * ρ < x₀
  height_pos : 0 < H

/-- A cable turned by the phase `ψ` and a framed closed curve `γ` in the shell round it. -/
structure IsCableRing (cable : List (ℝ × Bool)) (x₀ r ρ H : ℝ) (ψ : ℝ → ℝ)
    (γ F : ℝ → ℝ × ℝ × ℝ) : Prop extends IsRingRoom cable x₀ r ρ H where
  phase_contDiff : ContDiff ℝ ∞ ψ
  phase_bot : ψ 0 = 0
  phase_top : ψ H = 0
  circle_contDiff : ContDiff ℝ ∞ γ
  circle_periodic : Function.Periodic γ 1
  circle_deriv_ne_zero : ∀ s, deriv γ s ≠ 0
  circle_injective : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, γ s = γ s' → s = s'
  circle_mem : ∀ s, (r - 2 * ρ) ^ 2 < axisDistSq x₀ (γ s) ∧
    axisDistSq x₀ (γ s) < (r + 2 * ρ) ^ 2 ∧ 0 < (γ s).2.2 ∧ (γ s).2.2 < H
  frame_contDiff : ContDiff ℝ ∞ F
  frame_periodic : Function.Periodic F 1
  frame_not_tangent : ∀ s, ∀ c : ℝ, F s ≠ c • deriv γ s

namespace IsCableRing

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ} {ψ : ℝ → ℝ} {γ F : ℝ → ℝ × ℝ × ℝ}

/-- The strands of the cable stand inside the shell. -/
theorem abs_sub_lt (h : IsCableRing cable x₀ r ρ H ψ γ F) (i : Fin cable.length) :
    |(cable.get i).1 - x₀| < r - 2 * ρ :=
  h.cable_mem _ (List.get_mem cable i)

/-- The strands of the turned cable are a braid of graphs. -/
theorem isGraphBraid (h : IsCableRing cable x₀ r ρ H ψ γ F) :
    IsGraphBraid (x₀ + r + 2 * ρ) H fun i => spunPath x₀ (cable.get i).1 ψ := by
  have h1 := h.lt_one
  have h2 := h.lt_centre
  have h3 := h.pos
  refine ⟨by linarith, h.height_pos, fun i => ?_, fun i z _ => ?_, fun i => ?_, fun i => ?_,
    fun i j z _ e => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp h.phase_contDiff))).prodMk
      (contDiff_const.mul (contDiff_sin.comp h.phase_contDiff))
  · have hx := abs_lt.1 (h.abs_sub_lt i)
    have hc := abs_le.1 (abs_cos_le_one (ψ z))
    have hs := abs_le.1 (abs_sin_le_one (ψ z))
    simp only [spunPath]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · simp [spunPath, h.phase_bot]
  · simp [spunPath, h.phase_top]
  · simp only [spunPath, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hij : (cable.get i).1 = (cable.get j).1 := by
      linear_combination cos (ψ z) * e1 + sin (ψ z) * e2 -
        ((cable.get i).1 - (cable.get j).1) * sin_sq_add_cos_sq (ψ z)
    by_contra hne
    have hg := List.pairwise_iff_get.1 h.sorted
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hg i j hlt).ne hij
    · exact (hg j i hlt).ne' hij

/-- The phase of the turn frames every strand. -/
theorem isGraphFraming (h : IsCableRing cable x₀ r ρ H ψ γ F) :
    IsGraphFraming H fun _ : Fin cable.length => ψ :=
  ⟨fun _ => h.phase_contDiff, fun _ => by simp [h.phase_bot], fun _ => by simp [h.phase_bot],
    fun _ => by simp [h.phase_top], fun _ => by simp [h.phase_top]⟩

/-- The turned cable, without the ring. -/
def braid (h : IsCableRing cable x₀ r ρ H ψ γ F) : FramedTangleB cable.length 0 :=
  FramedTangleB.graphBraid h.isGraphBraid h.isGraphFraming fun i => (cable.get i).2

/-- The ring does not meet the cable. -/
theorem notMem_carrier (h : IsCableRing cable x₀ r ρ H ψ γ F) (s : ℝ) :
    γ s ∉ h.braid.carrier := fun hs => by
  obtain ⟨i, z, -, e⟩ := (h.isGraphBraid.mem_carrier_tangle fun i => (cable.get i).2).1 hs
  have hx := abs_lt.1 (h.abs_sub_lt i)
  have hd : axisDistSq x₀ (γ s) = ((cable.get i).1 - x₀) ^ 2 := by
    rw [e]
    simp only [axisDistSq, spunPath]
    linear_combination ((cable.get i).1 - x₀) ^ 2 * sin_sq_add_cos_sq (ψ z)
  have h3 := h.pos
  nlinarith [(h.circle_mem s).1, sq_nonneg ((cable.get i).1 - x₀)]

/-- The framed tangle of the turned cable and the ring. -/
def tangle (h : IsCableRing cable x₀ r ρ H ψ γ F) : FramedTangleB cable.length 1 where
  width := x₀ + r + 2 * ρ
  height := H
  width_pos := h.braid.width_pos
  height_pos := h.braid.height_pos
  arc := h.braid.arc
  circle := fun _ => γ
  arc_contDiff := h.braid.arc_contDiff
  circle_contDiff := fun _ => h.circle_contDiff
  circle_periodic := fun _ => h.circle_periodic
  arc_deriv_ne_zero := h.braid.arc_deriv_ne_zero
  circle_deriv_ne_zero := fun _ => h.circle_deriv_ne_zero
  arc_injective := h.braid.arc_injective
  circle_injective := fun j j' t ht t' ht' e =>
    ⟨Subsingleton.elim j j', h.circle_injective t ht t' ht' e⟩
  arc_ne_circle := fun i _ t ht t' e =>
    h.notMem_carrier t' (Or.inl (mem_iUnion.2 ⟨i, t, ht, e⟩))
  arc_mem_openBox := h.braid.arc_mem_openBox
  circle_mem_openBox := fun _ s => by
    obtain ⟨-, h2, hz⟩ := h.circle_mem s
    have h1 := h.lt_one
    have h4 := h.lt_centre
    have h3 := h.pos
    simp only [axisDistSq] at h2
    have hx := abs_lt_of_sq_lt_sq (a := (γ s).1 - x₀)
      (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h2) (by linarith)
    have hy := abs_lt_of_sq_lt_sq (a := (γ s).2.1)
      (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) h2) (by linarith)
    rw [abs_lt] at hx hy
    exact ⟨by linarith, by linarith, by linarith, by linarith, hz.1, hz.2⟩
  arc_zero_mem := h.braid.arc_zero_mem
  arc_one_mem := h.braid.arc_one_mem
  arcFrame := h.braid.arcFrame
  circleFrame := fun _ => F
  arcFrame_not_tangent := h.braid.arcFrame_not_tangent
  arcFrame_zero := h.braid.arcFrame_zero
  arcFrame_one := h.braid.arcFrame_one
  arcFrame_contDiff := h.braid.arcFrame_contDiff
  circleFrame_not_tangent := fun _ => h.frame_not_tangent
  circleFrame_periodic := fun _ => h.frame_periodic
  circleFrame_contDiff := fun _ => h.frame_contDiff

/-- The points and velocities of the tangle are those of the cable and of the ring. -/
theorem mem_jets_tangle (h : IsCableRing cable x₀ r ρ H ψ γ F)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ h.tangle.toTangleB.jets ↔ j ∈ h.braid.toTangleB.jets ∨ ∃ s, j = (γ s, deriv γ s) := by
  constructor
  · rintro (hj | ⟨-, s, rfl⟩)
    · exact Or.inl (Or.inl hj)
    · exact Or.inr ⟨s, rfl⟩
  · rintro ((hj | ⟨k, -⟩) | ⟨s, rfl⟩)
    · exact Or.inl hj
    · exact k.elim0
    · exact Or.inr ⟨0, s, rfl⟩

/-- The oriented curves of the tangle. -/
theorem orientedCarrier_tangle (h : IsCableRing cable x₀ r ρ H ψ γ F) :
    h.tangle.toTangleB.orientedCarrier =
      (⋃ q ∈ cable, graphRays H (spunPath x₀ q.1 ψ) q.2) ∪
        {q | ∃ s k : ℝ, 0 < k ∧ q = (γ s, k • deriv γ s)} := by
  rw [TangleB.biUnion_mem_list_eq_iUnion_get,
    ← h.isGraphBraid.orientedCarrier_tangle fun i => (cable.get i).2]
  ext q
  constructor
  · rintro (hq | ⟨_, hq⟩)
    · exact Or.inl (Or.inl hq)
    · exact Or.inr hq
  · rintro ((hq | ⟨k, -⟩) | hq)
    · exact Or.inl hq
    · exact k.elim0
    · exact Or.inr ⟨0, hq⟩

/-- The framing of the tangle. -/
theorem framing_tangle (h : IsCableRing cable x₀ r ρ H ψ γ F) :
    h.tangle.framing = (⋃ q ∈ cable, graphFrames H (spunPath x₀ q.1 ψ) ψ) ∪
      {q | ∃ s, q = (γ s, F s)} := by
  rw [TangleB.biUnion_mem_list_eq_iUnion_get, ← FramedTangleB.framing_graphBraid h.isGraphBraid
    h.isGraphFraming fun i => (cable.get i).2]
  ext q
  constructor
  · rintro (hq | ⟨_, hq⟩)
    · exact Or.inl (Or.inl hq)
    · exact Or.inr hq
  · rintro ((hq | ⟨k, -⟩) | hq)
    · exact Or.inl hq
    · exact k.elim0
    · exact Or.inr ⟨0, hq⟩

/-- A smooth path of cables with rings is an isotopy with free ends. -/
theorem freeEndIsotopic {ψ : ℝ → ℝ → ℝ} {γ F : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hψ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ q.1 q.2) (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2)
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsCableRing cable x₀ r ρ H (ψ u) (γ u) (F u)) :
    (h 0 (left_mem_Icc.2 zero_le_one)).tangle.FreeEndIsotopic
      (h 1 (right_mem_Icc.2 zero_le_one)).tangle := by
  have hρ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => (smoothTransition p.1, p.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hτ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      H * (if (cable.get i).2 then 1 - p.2 else p.2) := fun i => by
    cases (cable.get i).2 <;> simp <;> fun_prop
  have hph : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ψ (smoothTransition p.1) (H * (if (cable.get i).2 then 1 - p.2 else p.2)) := fun i =>
    hψ.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk (hτ i))
  refine ⟨_, FramedTangleB.IsRescaling.refl _, fun u => (h _ (hρ u)).tangle,
    ⟨⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun _ => hγ.comp hst⟩, fun i => ?_,
      fun _ => hF.comp hst⟩, ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => (h _ (hρ p.1)).tangle.arc i p.2) = fun p : ℝ × ℝ =>
        ((spunPath x₀ (cable.get i).1 (ψ (smoothTransition p.1))
          (H * (if (cable.get i).2 then 1 - p.2 else p.2))).1,
        (spunPath x₀ (cable.get i).1 (ψ (smoothTransition p.1))
          (H * (if (cable.get i).2 then 1 - p.2 else p.2))).2,
        H * (if (cable.get i).2 then 1 - p.2 else p.2)) :=
      funext fun p => (h _ (hρ p.1)).isGraphBraid.arc_apply _ i p.2
    show ContDiff ℝ ∞ fun p : ℝ × ℝ => (h _ (hρ p.1)).tangle.arc i p.2
    rw [e]
    exact (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (hph i)))).prodMk
      ((contDiff_const.mul (contDiff_sin.comp (hph i))).prodMk (hτ i))
  · exact (contDiff_sin.comp (hph i)).prodMk
      ((contDiff_cos.comp (hph i)).neg.prodMk contDiff_const)
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun _ => ?_)
      (fun i t _ => ?_) (fun _ => ?_) <;>
      simp only [smoothTransition.zero, implies_true]
  · refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun _ => ?_)
      (fun i t _ => ?_) (fun _ => ?_) <;>
      simp only [smoothTransition.one, implies_true]

end IsCableRing

/-- A ring given in cylindrical coordinates, with its framing in the moving frame. -/
theorem isCableRing_cylindrical {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ}
    (hr : IsRingRoom cable x₀ r ρ H) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ψ 0 = 0)
    (h1 : ψ H = 0) {R Θ Z a A b : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (hΘ : ContDiff ℝ ∞ Θ)
    (hZ : ContDiff ℝ ∞ Z) (ha : ContDiff ℝ ∞ a) (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b)
    (n : ℤ) (hper : ∀ s, R (s + 1) = R s ∧ Θ (s + 1) = Θ s + n * (2 * π) ∧ Z (s + 1) = Z s ∧
      a (s + 1) = a s ∧ A (s + 1) = A s ∧ b (s + 1) = b s)
    (hmem : ∀ s, r - 2 * ρ < R s ∧ R s < r + 2 * ρ ∧ 0 < Z s ∧ Z s < H)
    (hinj : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, R s = R s' → Z s = Z s' →
      cos (Θ s) = cos (Θ s') → sin (Θ s) = sin (Θ s') → s = s')
    (hreg : ∀ s, deriv R s ≠ 0 ∨ deriv Θ s ≠ 0 ∨ deriv Z s ≠ 0)
    (hnt : ∀ s c, a s = c * deriv R s → A s = c * (R s * deriv Θ s) → b s = c * deriv Z s →
      False) :
    IsCableRing cable x₀ r ρ H ψ (fun s => cylPoint x₀ (R s) (Θ s) (Z s))
      fun s => cylVec (Θ s) (a s) (A s) (b s) := by
  have hρ := hr.pos
  have hd : ∀ s, deriv (fun s => cylPoint x₀ (R s) (Θ s) (Z s)) s =
      cylVec (Θ s) (deriv R s) (R s * deriv Θ s) (deriv Z s) := fun s =>
    (hasDerivAt_cylPoint ((hR.differentiable (by simp)) s).hasDerivAt
      ((hΘ.differentiable (by simp)) s).hasDerivAt
      ((hZ.differentiable (by simp)) s).hasDerivAt).deriv
  refine ⟨hr, hψ, h0, h1, ?_, fun s => ?_, fun s e => ?_, fun s hs s' hs' e => ?_, fun s => ?_,
    ?_, fun s => ?_, fun s c e => ?_⟩
  · exact (contDiff_const.add (hR.mul (contDiff_cos.comp hΘ))).prodMk
      ((hR.mul (contDiff_sin.comp hΘ)).prodMk hZ)
  · obtain ⟨e1, e2, e3, -⟩ := hper s
    simp only [cylPoint, e1, e2, e3, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · rw [hd] at e
    obtain ⟨e1, e2, e3⟩ := (cylVec_eq_smul_iff (c := 0) (a' := 0) (A' := 0) (b' := 0)).1
      (e.trans (zero_smul ℝ _).symm)
    have hR0 : R s ≠ 0 := by
      have := (hmem s).1
      linarith
    rcases hreg s with hh | hh | hh
    · exact hh (by simpa using e1)
    · exact hh (by simpa [hR0] using e2)
    · exact hh (by simpa using e3)
  · have eR : R s = R s' := by
      have e' := congrArg (axisDistSq x₀) e
      rw [axisDistSq_cylPoint, axisDistSq_cylPoint] at e'
      exact (pow_left_inj₀ (by linarith [(hmem s).1]) (by linarith [(hmem s').1]) two_ne_zero).1 e'
    have hR0 : R s' ≠ 0 := by
      have := (hmem s').1
      linarith
    simp only [cylPoint, Prod.mk.injEq, eR, add_right_inj, mul_right_inj' hR0] at e
    exact hinj s hs s' hs' eR e.2.2 e.1 e.2.1
  · obtain ⟨h2, h3, hz⟩ := hmem s
    rw [axisDistSq_cylPoint]
    exact ⟨pow_lt_pow_left₀ h2 (by linarith) two_ne_zero,
      pow_lt_pow_left₀ h3 (by linarith) two_ne_zero, hz⟩
  · exact ((ha.mul (contDiff_cos.comp hΘ)).sub (hA.mul (contDiff_sin.comp hΘ))).prodMk
      (((ha.mul (contDiff_sin.comp hΘ)).add (hA.mul (contDiff_cos.comp hΘ))).prodMk hb)
  · obtain ⟨-, e2, -, e4, e5, e6⟩ := hper s
    simp only [cylVec, e2, e4, e5, e6, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · rw [hd] at e
    obtain ⟨e1, e2, e3⟩ := cylVec_eq_smul_iff.1 e
    exact hnt s c e1 e2 e3

end StatementNotions.BlowDown

end
