/-
The stated tangle of an arc system depends, up to isotopy, only on the orders of the heights of
its ends on the edges.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcParam

/-!
# Arc systems with the same orders of end heights are isotopic

Let `lam` be a smooth ideal triangulation of a surface all of whose edges are boundary edges, and
let the curves `x j` of the faces `f j` be an arc system (`Skein.IsArcSystem`).  Admissible
heights `η` and a half-width `r` (`Skein.IsArcParam`) turn the arcs into a stated tangle
`Skein.arcSystemTangle`.  This file shows that its isotopy class depends on the heights only
through the order in which they put the ends on each edge.

The heights of two different ends on one edge differ by more than `2 r` when the heights are
admissible (`Skein.IsArcParam.two_mul_lt_abs_arcEndHeight_sub`); this is the converse of
`Skein.IsArcSystem.isArcParam`.  So on the straight path between two admissible systems which
order the ends on every edge in the same way, the heights stay separated by more than twice the
half-width of the path, every member of the path is admissible, and the path is an isotopy.

## Main statements

* `Skein.IsArcParam.arcHeightPath`: the straight path between two admissible systems with the
  same orders of the ends consists of admissible systems.
* `Skein.IsQuantumTrace.isotopicB_arcSystemTangle`: two such systems give isotopic stated
  tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The heights on the straight path from the heights `η` to the heights `η'`, at the time
`u`. -/
def arcHeightPath (η η' : Fin m → ℝ → ℝ) (u : ℝ) : Fin m → ℝ → ℝ :=
  fun j τ => (1 - u) * η j τ + u * η' j τ

/-- The heights of the ends on the straight path between two systems of heights. -/
theorem arcEndHeight_arcHeightPath (η η' : Fin m → ℝ → ℝ) (u : ℝ) (p : Fin m × Bool) :
    arcEndHeight (arcHeightPath η η' u) p =
      (1 - u) * arcEndHeight η p + u * arcEndHeight η' p :=
  rfl

/-- The straight path between two systems of heights starts at the first one. -/
@[simp]
theorem arcHeightPath_zero (η η' : Fin m → ℝ → ℝ) : arcHeightPath η η' 0 = η := by
  funext j τ
  simp [arcHeightPath]

/-- The straight path between two systems of heights ends at the second one. -/
@[simp]
theorem arcHeightPath_one (η η' : Fin m → ℝ → ℝ) : arcHeightPath η η' 1 = η' := by
  funext j τ
  simp [arcHeightPath]

/-- A convex combination of two numbers of the same sign, of absolute values larger than `2 ρ`
and `2 ρ'`, has an absolute value larger than twice the same convex combination of `ρ` and
`ρ'`. -/
theorem two_mul_lt_abs_combo {a b ρ ρ' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : 2 * ρ < |a|)
    (hb : 2 * ρ' < |b|) (hsign : a < 0 ↔ b < 0) :
    2 * ((1 - u) * ρ + u * ρ') < |(1 - u) * a + u * b| := by
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : 0 ≤ 1 - u := by linarith
  by_cases ha0 : a < 0
  · have hb0 := hsign.1 ha0
    rw [abs_of_neg ha0] at ha
    rw [abs_of_neg hb0] at hb
    have hneg : (1 - u) * a + u * b < 0 := by
      rcases hu0.eq_or_lt with rfl | hu0'
      · simpa using ha0
      · nlinarith [mul_nonneg h1u (neg_pos.2 ha0).le, mul_pos hu0' (neg_pos.2 hb0)]
    rw [abs_of_neg hneg]
    rcases hu0.eq_or_lt with rfl | hu0'
    · simpa using ha
    · nlinarith [mul_nonneg h1u (sub_nonneg.2 ha.le), mul_pos hu0' (sub_pos.2 hb)]
  · have hb0 : ¬b < 0 := fun hb0 => ha0 (hsign.2 hb0)
    rw [abs_of_nonneg (not_lt.1 ha0)] at ha
    rw [abs_of_nonneg (not_lt.1 hb0)] at hb
    have hpos : 0 ≤ (1 - u) * a + u * b :=
      add_nonneg (mul_nonneg h1u (not_lt.1 ha0)) (mul_nonneg hu0 (not_lt.1 hb0))
    rw [abs_of_nonneg hpos]
    rcases hu0.eq_or_lt with rfl | hu0'
    · simpa using ha
    · nlinarith [mul_nonneg h1u (sub_nonneg.2 ha.le), mul_pos hu0' (sub_pos.2 hb)]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The heights and the half-widths on the straight path between two admissible systems, which
order the ends on every edge in the same way, are admissible at every time of `[0, 1]`. -/
theorem IsArcParam.arcHeightPath (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam f x) {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r')
    (hord : ∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsArcParam lam f x (Skein.arcHeightPath η η' u) ((1 - u) * r + u * r') := by
  have hr : 0 < (1 - u) * r + u * r' := by
    obtain ⟨hu0, hu1⟩ := hu
    rcases hu0.eq_or_lt with rfl | hu0'
    · simpa using hη.2.1
    · have := mul_nonneg (sub_nonneg.2 hu1) hη.2.1.le
      have := mul_pos hu0' hη'.2.1
      linarith
  refine hx.isArcParam h hside (fun j => ?_) hr fun p q e hpq hp hq => ?_
  · exact (contDiff_const.mul (hη.1 j)).add (contDiff_const.mul (hη'.1 j))
  · have e1 : arcEndHeight (Skein.arcHeightPath η η' u) p -
        arcEndHeight (Skein.arcHeightPath η η' u) q =
        (1 - u) * (arcEndHeight η p - arcEndHeight η q) +
          u * (arcEndHeight η' p - arcEndHeight η' q) := by
      rw [arcEndHeight_arcHeightPath, arcEndHeight_arcHeightPath]
      ring
    rw [e1]
    refine two_mul_lt_abs_combo hu (hη.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq)
      (hη'.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq) ?_
    rw [sub_neg, sub_neg]
    exact hord p q e hp hq

namespace IsQuantumTrace

/-- **Arc systems with the same orders of end heights are isotopic.**  Two admissible systems
of heights and half-widths of one arc system which order the ends on every edge in the same way
give isotopic stated tangles: the straight path between them consists of admissible systems. -/
theorem isotopicB_arcSystemTangle (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam f x) {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r')
    (hord : ∀ (p q : Fin m × Bool) (e : E), EndOn lam f x p e → EndOn lam f x q e →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q))
    (σ : Fin m → Bool → ℤˣ) :
    (arcSystemTangle hη σ).IsotopicB (arcSystemTangle hη' σ) := by
  have h0 : arcBands lam f x (arcHeightPath η η' 0) ((1 - 0) * r + 0 * r') =
      arcBands lam f x η r := by
    simp
  have h1 : arcBands lam f x (arcHeightPath η η' 1) ((1 - 1) * r + 1 * r') =
      arcBands lam f x η' r' := by
    simp
  refine ⟨0, m, fun _ i => i.elim0,
    fun u => arcBands lam f x (arcHeightPath η η' u) ((1 - u) * r + u * r'), σ,
    ⟨fun i => i.elim0, fun j => ?_⟩,
    fun u hu => (hη.arcHeightPath h hside hx hη' hord hu).2.2, ?_, ?_⟩
  · have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => (arcBands lam f x η r j p).1)
        bandRect := contMDiff_fst.comp_contMDiffOn (hη.2.2.1.2.1 j)
    have hsnd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (1 - q.1) * η j q.2.1 + q.1 * η' j q.2.1 + ((1 - q.1) * r + q.1 * r') * q.2.2) := by
      have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) := contDiff_fst.comp contDiff_snd
      have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) := contDiff_snd.comp contDiff_snd
      exact (((contDiff_const.sub contDiff_fst).mul ((hη.1 j).comp c1)).add
        (contDiff_fst.mul ((hη'.1 j).comp c1))).add
        ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)).mul c2)
    exact (hfst.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2).prodMk
      hsnd.contMDiff.contMDiffOn
  · change (arcSystemTangle hη σ).1 = (bandSystemSet (fun i : Fin 0 => i.elim0)
      (arcBands lam f x (arcHeightPath η η' 0) ((1 - 0) * r + 0 * r')),
      bandEnds (arcBands lam f x (arcHeightPath η η' 0) ((1 - 0) * r + 0 * r')) σ)
    rw [h0]
    rfl
  · change (arcSystemTangle hη' σ).1 = (bandSystemSet (fun i : Fin 0 => i.elim0)
      (arcBands lam f x (arcHeightPath η η' 1) ((1 - 1) * r + 1 * r')),
      bandEnds (arcBands lam f x (arcHeightPath η η' 1) ((1 - 1) * r + 1 * r')) σ)
    rw [h1]
    rfl

end IsQuantumTrace

end Skein
