/-
The marked diagram of the cores of a family of bands with kinks in the windows.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Existence
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.ReplaceArcRegular
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.KinkedCores
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.NoTriple
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.TaitCount

/-!
# The marked diagram of kinked cores

Let the family of bands `b` in an oriented three-manifold, an `I`-bundle with zero section over
a surface, realise the marked diagram `D`, let `win` be a system of windows of `b`, and let the
curves `c'` be the cores of `b` with a kink of sign `h w` in every window `w`
(`Skein.FramedKink.IsKinked`).  The shadows of the curves `c'` are regular
(`Skein.FramedKink.IsKinked.isRegularOver`): in a window the shadow is the plane kink, read in
the chart of the window, and away from the windows it is the shadow of the cores of `b`.  Hence
the curves `c'` have a marked shadow, whose Tait numbers are those of `D` plus the signs of the
kinks (`Skein.FramedKink.IsKinked.exists_isMarkedShadow`,
`Skein.FramedKink.exists_isMarkedShadow_kinked`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram Fibred

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M} {b : Fin n → ℝ × ℝ → M} {W : Type*}
  {win : W → Window n M F} {h : W → ℤ} {c' : Fin n → ℝ → M} {D : MarkedDiagram J F n}
  {w : W} {j : Fin n} {x t : ℝ}

omit [T2Space M] [T2Space F] in
/-- The velocity of the shadow of the curve, run through at the speed `2π`, at a parameter of a
window, read in the chart of the window: a positive multiple of the velocity of the plane
kink. -/
theorem IsKinked.deriv_base_proj (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w j (2 * Real.pi * x) t) :
    deriv (fun y => (win w).base (p (c' j (2 * Real.pi * y)))) x =
      (2 * Real.pi / (win w).scale) • deriv (kinkPlane (h w)) t := by
  have h1 := hk.hasDerivAt_base_proj hw hI
  have h2 := deriv_comp_mul_left (2 * Real.pi) (fun v => (win w).base (p (c' j v))) x
  rw [h2, h1.deriv, deriv_kinkPlane, smul_smul, div_eq_mul_inv]

omit [T2Space M] [T2Space F] in
/-- The velocity of the shadow of the curve, run through at the speed `2π`, at a parameter far
from all windows, read in a chart of the surface: the velocity of the shadow of the core of the
band. -/
theorem IsKinked.deriv_chart_proj_of_far [Finite W] (hk : IsKinked b win h c')
    (hw : IsWindowSystem o p b win) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (hF : Far win j (2 * Real.pi * x)) :
    deriv (fun y => e (p (c' j (2 * Real.pi * y)))) x =
      deriv (fun y => e (p (b j (2 * Real.pi * y, 0)))) x := by
  have hcont : ContinuousAt (fun y : ℝ => 2 * Real.pi * y) x := by fun_prop
  have hev : (fun y => e (p (c' j (2 * Real.pi * y)))) =ᶠ[𝓝 x]
      fun y => e (p (b j (2 * Real.pi * y, 0))) := by
    filter_upwards [hcont.eventually (hk.eventually_eq_of_far hw hF)] with y hy
    rw [hy]
  exact hev.deriv_eq

omit [T2Space F] in
/-- **The shadows of the kinked cores are regular.**  Let the family of bands `b` realise a
marked diagram and let the core system `c'` consist of the cores of `b` with kinks in the
windows of a system of windows.  Then the shadows of the curves `c'` are regular: their
velocities do not vanish, double points are transversal, and there are no triple points. -/
theorem IsKinked.isRegularOver [Finite W] (hk : IsKinked b win h c')
    (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (hps : Manifold.IsIBundleWithZeroSection I J p s) (hb : IsRealizationBand D o p b)
    (hw : IsWindowSystem o p b win)
    (hc' : IsCoreSystem I fun i y => c' i (2 * Real.pi * y)) :
    IsRegularOver o p (fun i y => c' i (2 * Real.pi * y)) univ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfib : IsFibred o p := isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hregb : IsRegularOver o p (fun i y => b i (2 * Real.pi * y, 0)) univ :=
    hb.isMarkedShadow.isRegularOver hps.isSectioned
  refine isRegularOver_of_exists_isFibreChart hc' (fun i x _ => ?_)
    (fun i j x x' _ heq hne => ?_) (fun i j k x x' x'' _ h1 h2 => ?_)
  · -- the velocity
    rcases inWindow_or_far hw i (2 * Real.pi * x) with ⟨w, t, hI⟩ | hF
    · refine ⟨(win w).base, (win w).chart, hw.isFibreChart w, hk.proj_mem_source hw hI, ?_⟩
      rw [hk.deriv_base_proj hw hI]
      exact smul_ne_zero (div_ne_zero hpi (hw.scale_pos w).ne')
        (deriv_kinkPlane_ne_zero (hk.sign_ne_zero w) t)
    · obtain ⟨e, ψ, hψ, hsrc⟩ := hfib _ (hc'.2.2.2.2 i x)
      refine ⟨e, ψ, hψ, hsrc, ?_⟩
      rw [hk.deriv_chart_proj_of_far hw e hF]
      refine hregb.1 e ψ hψ i x (mem_univ _) ?_
      have h1 : p (c' i (2 * Real.pi * x)) ∈ e.source := hsrc
      rwa [hk.apply_eq_of_far hF] at h1
  · -- double points
    have heq' : p (c' i (2 * Real.pi * x)) = p (c' j (2 * Real.pi * x')) := heq
    rcases inWindow_or_far hw i (2 * Real.pi * x) with ⟨w, t, hI⟩ | hF <;>
      rcases inWindow_or_far hw j (2 * Real.pi * x') with ⟨w', t', hI'⟩ | hF'
    · obtain ⟨rfl, -⟩ := hk.eq_of_proj_eq hw hI hI' heq'
      have htt : t ≠ t' := by
        rintro rfl
        exact hne (sameParam_two_pi_mul_iff.1 (hI.sameParam hI'))
      have hpt : kinkPlane (h w) t = kinkPlane (h w) t' := by
        have h1 := hk.base_proj_eq hw hI
        rw [heq', hk.base_proj_eq hw hI'] at h1
        exact h1.symm
      have hli := IsRegularArc.linearIndependent_deriv
        (isRegularArc_kinkPlane (hk.sign_ne_zero w) univ) (mem_univ t) (mem_univ t') htt hpt
      refine ⟨(win w).base, (win w).chart, hw.isFibreChart w, hk.proj_mem_source hw hI, ?_⟩
      rw [hk.deriv_base_proj hw hI, hk.deriv_base_proj hw hI']
      have h3 := hli.units_smul fun _ =>
        Units.mk0 (2 * Real.pi / (win w).scale) (div_ne_zero hpi (hw.scale_pos w).ne')
      convert h3 using 1
      ext k : 1
      fin_cases k <;> rfl
    · exact absurd heq' (hk.proj_ne_of_far hw hI hF')
    · exact absurd heq'.symm (hk.proj_ne_of_far hw hI' hF)
    · obtain ⟨e, ψ, hψ, hsrc⟩ := hfib _ (hc'.2.2.2.2 i x)
      refine ⟨e, ψ, hψ, hsrc, ?_⟩
      rw [hk.deriv_chart_proj_of_far hw e hF, hk.deriv_chart_proj_of_far hw e hF']
      have h1 : p (c' i (2 * Real.pi * x)) ∈ e.source := hsrc
      rw [hk.apply_eq_of_far hF] at h1
      rw [hk.apply_eq_of_far hF, hk.apply_eq_of_far hF'] at heq'
      exact hregb.2.1 e ψ hψ i j x x' (mem_univ _) h1 heq' hne
  · -- triple points
    rcases hk.sameParam_or_of_proj_eq hw hb h1 h2 with h3 | h3 | h3
    · exact Or.inl (sameParam_two_pi_mul_iff.1 h3)
    · exact Or.inr (Or.inl (sameParam_two_pi_mul_iff.1 h3))
    · exact Or.inr (Or.inr (sameParam_two_pi_mul_iff.1 h3))

/-- **The marked diagram of the kinked cores.**  Let the family of bands `b` realise the marked
diagram `D` and let the core system `c'` consist of the cores of `b` with kinks of signs `h w`
in the windows of a system of windows.  Then the curves `c'` have a marked shadow, and the Tait
number of each of its curves is that of `D` plus the sum of the signs of the kinks of the
curve. -/
theorem IsKinked.exists_isMarkedShadow [Fintype W] (hk : IsKinked b win h c')
    (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (hps : Manifold.IsIBundleWithZeroSection I J p s) (hb : IsRealizationBand D o p b)
    (hw : IsWindowSystem o p b win)
    (hc' : IsCoreSystem I fun i y => c' i (2 * Real.pi * y)) :
    ∃ D' : MarkedDiagram J F n, D'.IsMarkedShadow o p c' ∧
      ∀ i, D'.tait i = D.tait i + ∑ w, if (win w).comp = i then h w else 0 := by
  obtain ⟨D', hD'⟩ := (hk.isRegularOver hE hE' hps hb hw hc').exists_isMarkedShadow hE'
    (isFibred_of_isIBundleWithZeroSection hE hE' hps o) hps.isSectioned hc'
  exact ⟨D', hD', tait_kinked hE hE' o hps hb hw h hk.sign hc' hk.inside hk.outside hD'⟩

/-- **The diagram of the kinked cores.**  Curves `c'` which are the kinked cores in the windows
of a system of windows of a family of bands `b` realising the marked diagram `D`, and the cores
of `b` elsewhere, have a marked shadow whose Tait numbers are those of `D` plus the signs of the
kinks. -/
theorem exists_isMarkedShadow_kinked [Fintype W] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) {win : W → Window n M F}
    (hw : IsWindowSystem o p b win) (h : W → ℤ) (hh : ∀ w, h w = 1 ∨ h w = -1)
    {c' : Fin n → ℝ → M} (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c' i))
    (hper : ∀ i, Function.Periodic (c' i) (2 * Real.pi))
    (hint : ∀ i u, I.IsInteriorPoint (c' i u))
    (hinj : ∀ i j u t, c' i u = c' j t → SameParam i j u t)
    (hin : ∀ w t, |t| < 2 → c' (win w).comp ((win w).mid + (win w).scale * t) =
      (win w).chart !₂[kinkX t, h w * bump t, t])
    (hout : ∀ j u, (∀ w, (win w).comp = j → ∀ m : ℤ,
      1 ≤ |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale|) → c' j u = b j (u, 0)) :
    ∃ D' : MarkedDiagram J F n, D'.IsMarkedShadow o p c' ∧
      ∀ i, D'.tait i = D.tait i + ∑ w, if (win w).comp = i then h w else 0 :=
  have hk : IsKinked b win h c' := ⟨hper, hh, hin, hout⟩
  hk.exists_isMarkedShadow hE hE' hps hb hw (hk.isCoreSystem hw hb.1 hc' hint hinj)

end Skein.FramedKink
