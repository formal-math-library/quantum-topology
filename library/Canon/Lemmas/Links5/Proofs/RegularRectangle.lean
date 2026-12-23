/-
The two notions of a regular holomorphic rectangle agree.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.RegularReadings
import Canon.Lemmas.Links5.Proofs.RectangleModuli
import Canon.Lemmas.Links5.Proofs.RegularRectangle.ChartSolvability
import Canon.Lemmas.Links5.Proofs.RegularRectangle.MovedConvergence

/-!
# Regular rectangles

`Published5.IsRegularRectangle` asks that the linearised equation, in which the height varies too,
be onto between smooth fields that decay exponentially at the four vertices, in a frame along the
rectangle.  `FloerAnalysis.IsRegularRectangle`, for the exponent `p = 4`, asks that it be onto `L^p`
from the heights and the fields of class `W^{1,p}`, in a chart family along the rectangle, and that
its part in the fields be Fredholm, of the index of the class.  For the families over rectangles of
a multi-diagram that are nearly symmetric paths, in moved coordinates, near the vertices, the
second part always holds, and the two notions agree at every holomorphic rectangle of height at
least a fifth.

## Main result

* `Links5.isRegularRectangle_iff`: the two notions agree.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerTheory.RectangleSigns
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace Links5

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **The two notions of a regular rectangle agree** in a multi-diagram, for a family that near the
vertices is a nearly symmetric path in moved coordinates, at heights from a fifth on and for the
exponent `4`. -/
theorem isRegularRectangle_iff (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    {φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v} (hh : 1 / 5 ≤ h)
    (hu : (h, u) ∈ Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ) :
    Published5.IsRegularRectangle (fun h w => J (h, w)) φ h u ↔
      FloerAnalysis.IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) 4 J
        (h, u) := by
  have hpos : 0 < h := by linarith
  have hcoef := Δ.hasRectangleCoefficients hij hjl hlo P σ
  have hfred := Δ.hasRectangleFredholmIndex hij hjl hlo hio hP (p := 4) (by norm_num)
    (by norm_num) σ
  have hmod := hu
  rw [rectangleModuli_eq Δ hij hlo hio hJ.smooth hJ.nearlySymmetric] at hmod
  have hsm := isSmoothRectangle_of_mem hmod
  obtain ⟨c₁, c₂, c₃, c₄⟩ :=
    rectangle_moved_converges Δ hij hjl hlo hio hpos hP hJ hsm.2.1 hsm.2.2
  have hr := bandRadius_pos hpos
  -- the reading of a section in a chart family
  have key : ∀ {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V₀ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
      {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : Punctured.PuncturedSections D.d hC 4},
      IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V₀ W₀ ρ R →
      IsRectangleSection h Φ ρ (Punctured.rep ξ) u →
      ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
          (Punctured.PuncturedSections D.d hC 4)) = (fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))
            (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (h, w))) (0, ξ)).comp
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
                (Punctured.PuncturedSections D.d hC 4))) ∧
      (Published5.IsRegularRectangle (fun h w => J (h, w)) φ h u ↔ Function.Surjective
        (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ))) := by
    intro Φ Ψ V₀ W₀ ρ R hC ξ hc hξ
    obtain ⟨R', hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc univ (fun _ => J) isOpen_univ
      (hJ.isSmoothRectangleFamilies 0)
    have hU : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈
        (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h) :=
      ⟨mem_univ _, neg_lt_zero.2 hr, hr⟩
    have hd := (contDiffAt_rectangleEquation (hC := hC) (p := 4) (by norm_num) (by norm_num) hab
      (z := ((0, 0), ξ)) ⟨hU, exists_norm_rep_le hξ.1⟩).differentiableAt (by simp)
    have hfix := fderiv_rectangleEquation_section hd
    refine ⟨hfix, isRegularRectangle_iff_surjective (by norm_num) (by norm_num) hJ
      (fun k => (hP k).1) hc hU hab hsm.2.2 hξ (rep_mem_rectangleSections hc hsm.2.2.smooth c₁ c₂ c₃
        c₄ hξ) ?_ hu⟩
    rw [hfix]
    exact (hfred J hJ x y z v h hC u hh hsm Φ Ψ V₀ W₀ ρ R hc ξ hξ).1
  constructor
  · intro hreg
    obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, hc, ξ, hξ⟩ :=
      Δ.hasRectangleCharts hij hjl hlo hio hP (p := 4) (by norm_num) σ J hJ x y z v h hh u hsm
    obtain ⟨hfix, hk⟩ := key hc hξ
    obtain ⟨hF, hind⟩ := hfred J hJ x y z v h _ u hh hsm Φ Ψ V₀ W₀ ρ R hc ξ hξ
    have hξ' := isBandSection_zero.2 hξ
    refine ⟨x, y, z, v, h, 0, Φ, Ψ, V₀, W₀, ρ, R, isSpaced_pair hh, ξ, hsm, hc, (add_zero h).symm,
      hh, by rwa [abs_zero], hξ', hc.rectangleEquation_eq_zero ?_ hξ', hk.1 hreg, hfix ▸ hF,
      fun h₁ h₂ μ hμ => ?_⟩
    · rw [add_zero]
      exact hsm.2.2
    · rw [hfix]
      exact hind h₁ h₂ μ hμ
  · intro hreg
    have hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v ∅ :=
      isRectangleSpace_of_moved hcoef hJ (fun _ h => h.elim) fun _ _ _ _ _ _ _ _ _ h => h.elim
    obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse l o hlo) (D.transverse i o hio)
      (rectangleClassEquiv _ _ _ _ x y z v φ)
    obtain ⟨Φ, Ψ, ξ, hread, hsurj, -⟩ := exists_regularReading hS hμ hmod hreg hh rfl
    obtain ⟨x', y', z', v', V₀, W₀, ρ, R, hsm', hc, -, -, hξ, -⟩ := hread
    have hv := fun m => (apply_rectangleVertex hsm'.2.1 m).symm.trans
      (apply_rectangleVertex hsm.2.1 m)
    obtain rfl : x' = x := hv 0
    obtain rfl : y' = y := hv 1
    obtain rfl : z' = z := hv 2
    obtain rfl : v' = v := hv 3
    exact (key hc (isBandSection_zero.1 hξ)).2.2 fun w => (hsurj w).imp' _ fun _ hw => hw

end Links5

end
