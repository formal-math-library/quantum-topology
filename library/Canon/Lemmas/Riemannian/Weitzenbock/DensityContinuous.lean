/-
Continuity of the index density of Dirac frame data.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.CentreFamily

/-!
# The index density is continuous

The curvature of a frame, the curvature on spinors and the twisting curvature of Dirac frame data
are continuous on the domain, hence so is the index density.
-/

open Finset Set CliffordFour
open scoped Topology

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : DiracFrame ι E W} (hF : IsDiracFrame F)
include hF

/-- A derivative along the frame of a field of class one is continuous. -/
theorem IsDiracFrame.continuousOn_dv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : ContDiffOn ℝ 1 f F.domain) (a : ι) : ContinuousOn (F.dv a f) F.domain :=
  (hF.contDiffOn_dv (n := 1) (m := 0) le_rfl (by norm_num) a hf).continuousOn

/-- The curvature of the frame is continuous. -/
theorem IsDiracFrame.continuousOn_riemann (a b c d : ι) :
    ContinuousOn (F.riemann a b c d) F.domain := by
  have hd := fun p q r s => hF.continuousOn_dv (hF.contDiffOn_coeff q r s) p
  have hc := fun p q r => (hF.contDiffOn_coeff p q r).continuousOn
  refine ((hd a b c d).sub (hd b a c d)).add (continuousOn_finsetSum _ fun e _ => ?_)
  exact (((hc b c e).mul (hc a e d)).sub ((hc a c e).mul (hc b e d))).sub
    (((hc a b e).sub (hc b a e)).mul (hc e c d))

/-- The curvature on spinors is continuous. -/
theorem IsDiracFrame.continuousOn_spinCurvature (a b : ι) :
    ContinuousOn (F.spinCurvature a b) F.domain := by
  have hd := fun p q => hF.continuousOn_dv (hF.contDiffOn_conn q) p
  have hn := fun p => (hF.contDiffOn_conn p).continuousOn
  exact ((((hd a b).sub (hd b a)).add ((hn a).mul (hn b))).sub ((hn b).mul (hn a))).sub
    (continuousOn_finsetSum _ fun c _ => ((hF.contDiffOn_coeff a b c).continuousOn.sub
      (hF.contDiffOn_coeff b a c).continuousOn).smul (hn c))

/-- The twisting curvature is continuous. -/
theorem IsDiracFrame.continuousOn_twist (a b : ι) : ContinuousOn (F.twist a b) F.domain := by
  refine (hF.continuousOn_spinCurvature a b).sub (ContinuousOn.const_smul ?_ (1 / 4 : ℝ))
  exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ =>
    (hF.continuousOn_riemann a b c d).smul
      ((hF.contDiffOn_cliff c).continuousOn.mul (hF.contDiffOn_cliff d).continuousOn)

omit hF in
/-- **The index density is continuous.** -/
theorem IsDiracFrame.continuousOn_frameDensity {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : DiracFrame (Fin 4) E W}
    (hF : IsDiracFrame F) (ε : W →L[ℝ] W) (γ : Fin 4 → W →L[ℝ] W) :
    ContinuousOn (frameDensity ε γ F) F.domain := by
  have hw : ∀ {T : Type} [NormedRing T] {X : Fin 4 → Fin 4 → E → T},
      (∀ a b, ContinuousOn (X a b) F.domain) →
      ContinuousOn (fun y => wedge (fun a b => X a b y) fun a b => X a b y) F.domain :=
    fun {T} _ {X} h => by
      simp only [wedge]
      exact ((((((h 0 1).mul (h 2 3)).sub ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2))).add
        ((h 1 2).mul (h 0 3))).sub ((h 1 3).mul (h 0 2))).add ((h 2 3).mul (h 0 1))
  have hτ : Continuous (opSupertrace ε) := LinearMap.continuous_of_finiteDimensional _
  refine continuousOn_const.mul (ContinuousOn.add (continuousOn_const.mul
    (hτ.comp_continuousOn (continuousOn_const.mul (hw (X := fun a b => F.twist a b)
      fun a b => hF.continuousOn_twist a b)))) ((continuousOn_const.mul ?_).mul continuousOn_const))
  simp only [curvatureWedge]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    hw (X := fun a b y => F.riemann i j a b y) fun a b => hF.continuousOn_riemann i j a b

end Weitzenbock

end Riemannian
