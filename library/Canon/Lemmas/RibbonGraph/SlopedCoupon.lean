/-
A coupon without ribbons that leans: the diagram over the square of one rectangle whose base
runs along the first coordinate and whose sides rise while they advance in the second
coordinate (Cooke, Excision of skein categories and factorisation homology, Definition 1.3).
-/
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# A leaning coupon

The rectangle `slopePlaque a b` has its bottom base along the first coordinate, and its sides
advance by `a / 4` in the second coordinate while they rise by `b / 4`. For `b > 0` it is the
coupon of a diagram over the square without ribbons, `RibbonGraphB.Diagram.sloped`: upright for
`a = 0`, leaning back with its front side turned up for `a > 0`, and leaning forward with its
front side turned down for `a < 0`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The rectangle with corner `(3 / 8, 1 / 2, 1 / 2)` whose bottom base has length `1 / 4` in
the first coordinate and whose sides advance by `a / 4` in the second coordinate and rise by
`b / 4`. -/
def slopePlaque (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 8 + 1 / 4 * q.1, 1 / 2 + a / 4 * q.2, 1 / 2 + b / 4 * q.2)

theorem contDiff_slopePlaque (a b : ℝ) : ContDiff ℝ ∞ (slopePlaque a b) := by
  unfold slopePlaque
  fun_prop

theorem hasFDerivAt_slopePlaque (a b : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (slopePlaque a b)
      (((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((a / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((b / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 3 / 8 + 1 / 4 * q.1)
      ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul (1 / 4 : ℝ)).const_add (3 / 8)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + a / 4 * q.2)
      ((a / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_mul (a / 4)).const_add (1 / 2)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + b / 4 * q.2)
      ((b / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_mul (b / 4)).const_add (1 / 2)
  exact h1.prodMk (h2.prodMk h3)

theorem fderiv_slopePlaque (a b : ℝ) (q u : ℝ × ℝ) :
    fderiv ℝ (slopePlaque a b) q u = (1 / 4 * u.1, a / 4 * u.2, b / 4 * u.2) := by
  rw [(hasFDerivAt_slopePlaque a b q).fderiv]
  simp

theorem fderiv_slopePlaque_injective (a : ℝ) {b : ℝ} (hb : b ≠ 0) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (slopePlaque a b) q) := by
  intro u u' huu
  rw [fderiv_slopePlaque, fderiv_slopePlaque] at huu
  simp only [Prod.mk.injEq] at huu
  exact Prod.ext (mul_left_cancel₀ (by norm_num) huu.1)
    (mul_left_cancel₀ (div_ne_zero hb (by norm_num)) huu.2.2)

theorem slopePlaque_injective (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (slopePlaque a b) := by
  intro q q' hq
  simp only [slopePlaque, Prod.mk.injEq, add_right_inj] at hq
  exact Prod.ext (mul_left_cancel₀ (by norm_num) hq.1)
    (mul_left_cancel₀ (div_ne_zero hb (by norm_num)) hq.2.2)

/-- A rectangle whose sides advance and rise by at most `1 / 4` lies in the open cube. -/
theorem slopePlaque_mem_openCube {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : slopePlaque a b q ∈ openCube := by
  obtain ⟨hq1, hq2⟩ := hq
  simp only [mem_Icc] at hq1 hq2
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · show 0 < 3 / 8 + 1 / 4 * q.1
    linarith [hq1.1]
  · show 3 / 8 + 1 / 4 * q.1 < 1
    linarith [hq1.2]
  · show 0 < 1 / 2 + a / 4 * q.2
    nlinarith [hq2.1, hq2.2]
  · show 1 / 2 + a / 4 * q.2 < 1
    nlinarith [hq2.1, hq2.2]
  · show 0 < 1 / 2 + b / 4 * q.2
    nlinarith [hq2.1, hq2.2]
  · show 1 / 2 + b / 4 * q.2 < 1
    nlinarith [hq2.1, hq2.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The diagram of one coupon without ribbons, coloured by an endomorphism `f` of the unit
object, between two boundaries without points: the coupon is the rectangle `slopePlaque a b`,
which rises from its bottom base to its top base since `b > 0`. -/
def sloped {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (a b : ℝ) (ha : |a| ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (f : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B where
  graph := couponGraph
  colouring := ⟨fun r => r.elim0, fun _ => f⟩
  strand := fun r => r.elim0
  framing := fun r => r.elim0
  plaque := fun _ => slopePlaque a b
  boundary_covered := by
    intro top x hx
    cases top <;> simp [hA, hB] at hx
  plaque_upward := by
    intro _ q _
    rw [fderiv_slopePlaque]
    simpa using hb
  strand_contDiff := fun r => r.elim0
  framing_contDiff := fun r => r.elim0
  plaque_contDiff := fun _ => contDiff_slopePlaque a b
  framing_independent := fun r => r.elim0
  plaque_immersion := fun _ q _ => fderiv_slopePlaque_injective a hb.ne' q
  annular_periodic := fun r => r.elim0
  strand_injective := fun r => r.elim0
  plaque_injective := fun c c' q q' _ _ e =>
    ⟨Subsingleton.elim (α := Fin 1) c c', slopePlaque_injective a hb.ne' e⟩
  strand_plaque := fun r => r.elim0
  legs_attached := fun _ _ =>
    ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
  strand_mem_openCube := fun r => r.elim0
  plaque_mem_openCube := fun _ _ hq =>
    slopePlaque_mem_openCube ha (abs_le.2 ⟨by linarith, hb'⟩) hq
  free_end := fun b => b.1.elim0

end Diagram

end RibbonGraphB

end
