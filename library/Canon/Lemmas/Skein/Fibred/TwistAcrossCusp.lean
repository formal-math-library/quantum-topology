/-
The half-twist number of a band germ drops by twice the sign of a cusp of the shadows.
-/
import Canon.Lemmas.Skein.Fibred.TwistInvariance
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.Analysis.AxisCrossingsCusp

/-!
# The half-twist number across a cusp of the shadows

Let `p : M → F` be a fibred map and `G u`, `0 ≤ u ≤ 1`, a smooth family of band germs of `M`
which moves only over a disc of the base chart of one fibre chart.  While the shadows of the
cores stay immersed, the half-twist number does not change
(`Skein.Fibred.IsHalfTwistNumber.eq_of_immersed`).  Here the shadows pass through a
nondegenerate cusp at one time `c`: the velocity of the shadow of one core vanishes at one
parameter, so that the core is vertical there, and the band is vertical there as well.  If this
vertical point is a simple zero of the twist function, it persists on both sides of the time `c`
and changes its sign, and the half-twist number drops by twice the sign of the cusp.

In the fibre chart the twist function `D` and the vertical component `L` of the transverse
derivative form a path `s ↦ (D, L)` in the plane, which at the time `c` passes through the
origin, in the way described by `AxisCrossings.sum_sign_eq_add_of_cusp`: the horizontal velocity
of the core vanishes with linearly independent derivatives in the time and in the parameter,
and the vertical velocity does not vanish, since the differential of the band is injective.  The
line of parameters is swept by intervals over the chart, which contain at most one translate of
the parameter of the cusp by an integer, and by intervals in the part which does not move
(`Skein.Fibred.finsum_twistSign_sub_eq`).

## Main definitions

* `Skein.Fibred.familyDeriv`: the derivatives of a family of maps of the strip, read in a fibre
  chart, as functions of the time and the parameter of the core.

## Main results

* `Skein.Fibred.IsCuspEvent.add_intCast`, `Skein.Fibred.cuspSign_add_intCast`: a cusp event of a
  family of closed curves and its sign at the translates of the parameter by the integers.
* `Skein.Fibred.IsFibreChart.sum_twistSign_sub_eq_of_cusp_of_contMDiff`,
  `Skein.Fibred.IsFibreChart.sum_twistSign_sub_eq_of_cusp`: the change of the signed count of
  the vertical points over an interval of parameters which stays over a fibre chart and
  contains the cusp, for a smooth family of maps of the strip which is immersed along the
  interval, and for a family of band germs.
* `Skein.Fibred.finsum_twistSign_sub_eq_of_isCuspEvent`: the change of the signed count of the
  vertical points of the component with the cusp.
* `Skein.Fibred.IsHalfTwistNumber.eq_sub_of_isCuspEvent`: the half-twist number after the cusp
  is the half-twist number before the cusp minus twice the sign of the cusp.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### The velocities of a family read in a fibre chart -/

section Velocity

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- The derivative of a family of maps of the strip read in the fibre chart `ψ`, in the
direction `w` of the space of times and parameters of the strip, at the point of parameter `q.2`
of the `i`-th core at the time `q.1`.  For `w = (0, 1, 0)` it is the velocity of the core, for
`w = (0, 0, 1)` the transverse derivative of the band. -/
def familyDeriv (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M)
    (i : Fin n) (w : ℝ × ℝ × ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) (q.1, q.2, 0) w

/-- The derivatives of a smooth family read in a fibre chart are continuously differentiable
functions of the time and the parameter of the core, where the core point lies in the chart. -/
theorem IsFibreChart.contDiffAt_familyDeriv (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    (w : ℝ × ℝ × ℝ) {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) :
    ContDiffAt ℝ 1 (familyDeriv ψ G i w) (u, s) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)))
      (u, s, 0) :=
    (h.contDiffAt_fibreInv_family hG i (q := (u, s, 0)) hs).fderiv_right (by norm_cast)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) (u, s) :=
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) (q.1, q.2, 0)) (u, s) :=
    ContDiffAt.comp (u, s) (g := fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)))
      (f := fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) h1 h2
  exact h3.clm_apply contDiffAt_const

/-- The velocity of the shadow of a core of a smooth family, read in the base chart, and the
velocity of its height are the horizontal part and the third coordinate of the velocity of the
core read in the fibre chart. -/
theorem IsFibreChart.deriv_core_eq_familyDeriv (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) :
    deriv (fun s' => e (p (G u i (s', 0)))) s = shadowL (familyDeriv ψ G i (0, 1, 0) (u, s)) ∧
      deriv (fun s' => chartHeight ψ (G u i (s', 0))) s =
        familyDeriv ψ G i (0, 1, 0) (u, s) 2 := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have h2 := h.deriv_comp_curve (contMDiff_of_contMDiff_family hG u i) h1 hs
  rw [h.fderiv_fibreInv_family hG i hs] at h2
  exact h2

/-- The twist function of a map of a smooth family, through the derivatives of the family read
in the fibre chart. -/
theorem IsFibreChart.twistDet_eq_familyDeriv (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) :
    twistDet p e (G u) i s = planeDet (shadowL (familyDeriv ψ G i (0, 1, 0) (u, s)))
      (shadowL (familyDeriv ψ G i (0, 0, 1) (u, s))) := by
  rw [h.twistDet_eq (fun j => contMDiff_of_contMDiff_family hG u j) i hs,
    h.fderiv_fibreInv_family hG i hs, h.fderiv_fibreInv_family hG i hs]
  rfl

/-- The vertical component of the transverse derivative of a map of a smooth family, through
the derivatives of the family read in the fibre chart. -/
theorem IsFibreChart.twistLift_eq_familyDeriv (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) :
    twistLift p e ψ (G u) i s = familyDeriv ψ G i (0, 0, 1) (u, s) 2 -
      inner ℝ (shadowL (familyDeriv ψ G i (0, 0, 1) (u, s)))
          (shadowL (familyDeriv ψ G i (0, 1, 0) (u, s))) /
        inner ℝ (shadowL (familyDeriv ψ G i (0, 1, 0) (u, s)))
          (shadowL (familyDeriv ψ G i (0, 1, 0) (u, s))) *
        familyDeriv ψ G i (0, 1, 0) (u, s) 2 := by
  rw [h.twistLift_eq (fun j => contMDiff_of_contMDiff_family hG u j) i hs,
    h.fderiv_fibreInv_family hG i hs, h.fderiv_fibreInv_family hG i hs]
  rfl

end Velocity


/-! ### Cusp events of families of closed curves -/

section Periodic

/-- The derivative of a function of period `1` has period `1`. -/
theorem deriv_add_intCast {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (hf : ∀ s, f (s + 1) = f s) (k : ℤ) (s : ℝ) : deriv f (s + k) = deriv f s := by
  have hk : (fun x => f (x + k)) = f := funext fun x => by
    have := (Function.Periodic.int_mul hf k) x
    simpa using this
  rw [← deriv_comp_add_const, hk]

/-- The iterated derivatives of a function of period `1` have period `1`. -/
theorem iteratedDeriv_add_intCast {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hf : ∀ s, f (s + 1) = f s) (m : ℕ) (k : ℤ) (s : ℝ) :
    iteratedDeriv m f (s + k) = iteratedDeriv m f s := by
  have hk : (fun x => f (x + k)) = f := funext fun x => by
    have := (Function.Periodic.int_mul hf k) x
    simpa using this
  have h := congrFun (iteratedDeriv_comp_add_const m f (k : ℝ)) s
  rw [hk] at h
  exact h.symm

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {C : ℝ → Fin n → ℝ → M} {c : ℝ} {i : Fin n} {s₀ : ℝ}

/-- A cusp event of a family of curves which are closed near the time of the event, at the
parameter `s₀`, is a cusp event at the parameters `s₀ + k` for the integers `k`. -/
theorem IsCuspEvent.add_intCast (hev : IsCuspEvent o p e C c i s₀)
    (hper : ∀ᶠ u in 𝓝 c, ∀ s, C u i (s + 1) = C u i s) (k : ℤ) :
    IsCuspEvent o p e C c i (s₀ + k) := by
  have hc : ∀ s, C c i (s + 1) = C c i s := hper.self_of_nhds
  have hpt : C c i (s₀ + k) = C c i s₀ := by
    have := (Function.Periodic.int_mul hc k) s₀
    simpa using this
  have hf : ∀ s, (fun s => e (p (C c i s))) (s + 1) = (fun s => e (p (C c i s))) s :=
    fun s => by simp only [hc s]
  have hu : (fun u => deriv (fun s => e (p (C u i s))) (s₀ + k)) =ᶠ[𝓝 c]
      fun u => deriv (fun s => e (p (C u i s))) s₀ := by
    filter_upwards [hper] with u hu
    exact deriv_add_intCast (f := fun s => e (p (C u i s))) (fun s => by simp only [hu s]) k s₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpt]
    exact hev.mem_source
  · rw [deriv_add_intCast hf]
    exact hev.deriv_eq_zero
  · rw [hu.deriv_eq, iteratedDeriv_add_intCast hf]
    exact hev.planeDet_time
  · rw [iteratedDeriv_add_intCast hf, iteratedDeriv_add_intCast hf]
    exact hev.planeDet_cusp
  · intro j s hjs
    rw [hpt] at hjs
    obtain ⟨hji, m, hm⟩ := hev.eq_of_proj_eq j s hjs
    exact ⟨hji, m - k, by rw [hm]; push_cast; ring⟩
  · rw [hpt]
    exact hev.isRegularOver

omit [TopologicalSpace M] in
/-- The sign of a cusp event of a family of curves which are closed near the time of the event
is the same at the parameters `s₀` and `s₀ + k` for the integers `k`. -/
theorem cuspSign_add_intCast (hper : ∀ᶠ u in 𝓝 c, ∀ s, C u i (s + 1) = C u i s) (k : ℤ) :
    cuspSign p e ψ C c i (s₀ + k) = cuspSign p e ψ C c i s₀ := by
  have hc : ∀ s, C c i (s + 1) = C c i s := hper.self_of_nhds
  have hf : ∀ s, (fun s => e (p (C c i s))) (s + 1) = (fun s => e (p (C c i s))) s :=
    fun s => by simp only [hc s]
  have hz : ∀ s, (fun s => chartHeight ψ (C c i s)) (s + 1) =
      (fun s => chartHeight ψ (C c i s)) s := fun s => by simp only [hc s]
  have hu : (fun u => deriv (fun s => e (p (C u i s))) (s₀ + k)) =ᶠ[𝓝 c]
      fun u => deriv (fun s => e (p (C u i s))) s₀ := by
    filter_upwards [hper] with u hu
    exact deriv_add_intCast (f := fun s => e (p (C u i s))) (fun s => by simp only [hu s]) k s₀
  rw [cuspSign, cuspSign, hu.deriv_eq, iteratedDeriv_add_intCast hf, deriv_add_intCast hz]

end Periodic

/-! ### The signed count over an interval of a fibre chart, across a cusp -/

section Interval

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- Let a jointly smooth family of maps of the strip have, for the parameters of an interval
`[x, y]` and the times of `[a, b]`, injective differential at the points of its `i`-th core,
which are interior points lying over the domain of a fibre chart, with nonzero horizontal
velocity except at one time `c` and one parameter `s₁` strictly inside, where the velocity of
the shadow vanishes, its time derivative and the acceleration of the shadow are linearly
independent, and the twist function at the time `c` has a simple zero.  If at the times `a` and
`b` the zeros of the twist function in `[x, y]` are simple and different from `x` and `y`, and
if the twist function and the vertical component either do not depend on the time at `x` and at
`y` or take the same values at `x` and at `y` at all times, then the sum of the signs of the
vertical points of `[x, y]` at the time `a` exceeds the sum at the time `b` by twice the sign of
the cusp.  Nothing is asked of the family away from the interval. -/
theorem IsFibreChart.sum_twistSign_sub_eq_of_cusp_of_contMDiff (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {a b c x y s₁ : ℝ} (hac : a < c) (hcb : c < b) (hxs : x < s₁) (hsy : s₁ < y)
    (hinj : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, 0)))
    (hint : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, I.IsInteriorPoint (G u i (s, 0)))
    (hsrc : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source)
    (himm : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, (u, s) ≠ (c, s₁) →
      deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0)
    (hends : (∀ u ∈ Icc a b,
        (twistDet p e (G u) i x = twistDet p e (G a) i x ∧
          twistLift p e ψ (G u) i x = twistLift p e ψ (G a) i x) ∧
        twistDet p e (G u) i y = twistDet p e (G a) i y ∧
          twistLift p e ψ (G u) i y = twistLift p e ψ (G a) i y) ∨
      ∀ u ∈ Icc a b, twistDet p e (G u) i y = twistDet p e (G u) i x ∧
        twistLift p e ψ (G u) i y = twistLift p e ψ (G u) i x)
    (hsa : ∀ s ∈ Icc x y, twistDet p e (G a) i s = 0 → deriv (twistDet p e (G a) i) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, twistDet p e (G b) i s = 0 → deriv (twistDet p e (G b) i) s ≠ 0)
    (hxa : twistDet p e (G a) i x ≠ 0) (hya : twistDet p e (G a) i y ≠ 0)
    (hxb : twistDet p e (G b) i x ≠ 0) (hyb : twistDet p e (G b) i y ≠ 0) {Za Zb : Finset ℝ}
    (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ twistDet p e (G a) i s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ twistDet p e (G b) i s = 0)
    (h0 : deriv (fun s => e (p (G c i (s, 0)))) s₁ = 0)
    (hdet : planeDet (deriv (fun u => deriv (fun s => e (p (G u i (s, 0)))) s₁) c)
      (iteratedDeriv 2 (fun s => e (p (G c i (s, 0)))) s₁) ≠ 0)
    (htw : deriv (twistDet p e (G c) i) s₁ ≠ 0) :
    ∑ s ∈ Za, twistSign p e ψ (G a) i s - ∑ s ∈ Zb, twistSign p e ψ (G b) i s =
      2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₁ := by
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have hs₁ : s₁ ∈ Icc x y := ⟨hxs.le, hsy.le⟩
  have hr : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, G u i (s, 0) ∈ range ψ := fun u hu s hs =>
    h.mem_range _ (hint u hu s hs) (hsrc u hu s hs)
  -- the velocity of the core and the transverse derivative, read in the chart
  set T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := familyDeriv ψ G i (0, 1, 0) with hT
  set N : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := familyDeriv ψ G i (0, 0, 1) with hN
  have hrc := hr c hcI s₁ hs₁
  have hTd : ContDiffAt ℝ 1 T (c, s₁) := h.contDiffAt_familyDeriv hG i _ hrc
  have hNd : ContDiffAt ℝ 1 N (c, s₁) := h.contDiffAt_familyDeriv hG i _ hrc
  have hTh : ContDiffAt ℝ 1 (fun q => shadowL (T q)) (c, s₁) :=
    shadowL.contDiff.contDiffAt.comp _ hTd
  have hνh : ContDiffAt ℝ 1 (fun q => shadowL (N q)) (c, s₁) :=
    shadowL.contDiff.contDiffAt.comp _ hNd
  have hTz : ContinuousAt (fun q => T q 2) (c, s₁) :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.comp hTd.continuousAt
  have hνz : ContinuousAt (fun q => N q 2) (c, s₁) :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.comp hNd.continuousAt
  have hcont : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG i).continuous.comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₁), G q.1 i (q.2, 0) ∈ range ψ :=
    hcont.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hrc)
  have hDeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₁),
      twistDet p e (G q.1) i q.2 = planeDet (shadowL (T q)) (shadowL (N q)) := by
    filter_upwards [hev] with q hq
    exact h.twistDet_eq_familyDeriv hG i hq
  have hLeq : ∀ᶠ q : ℝ × ℝ in 𝓝 (c, s₁), shadowL (T q) ≠ 0 →
      twistLift p e ψ (G q.1) i q.2 = N q 2 -
        inner ℝ (shadowL (N q)) (shadowL (T q)) / inner ℝ (shadowL (T q)) (shadowL (T q)) *
          T q 2 := by
    filter_upwards [hev] with q hq _
    exact h.twistLift_eq_familyDeriv hG i hq
  -- the values at the cusp
  have hcore := h.deriv_core_eq_familyDeriv hG i hrc
  have hT0 : shadowL (T (c, s₁)) = 0 := by
    rw [← hcore.1]
    exact h0
  have hTz0 : T (c, s₁) 2 ≠ 0 := by
    intro hz
    have hinj := h.injective_fderiv_fibreInv_comp (contMDiff_of_contMDiff_family hG c i) hrc
      (hinj c hcI s₁ hs₁)
    have hTeq : fderiv ℝ (fun y => fibreInv ψ (G c i y)) (s₁, 0) (1, 0) = T (c, s₁) :=
      h.fderiv_fibreInv_family hG i hrc (1, 0)
    have hzero : T (c, s₁) = 0 := by
      ext k
      fin_cases k
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hT0
        simpa using this
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hT0
        simpa using this
      · exact hz
    rw [hzero] at hTeq
    have h10 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (by rw [hTeq, map_zero])
    have := congrArg Prod.fst h10
    simp at this
  -- the partial derivatives of the horizontal velocity at the cusp
  have hThd : HasFDerivAt (fun q => shadowL (T q))
      (fderiv ℝ (fun q => shadowL (T q)) (c, s₁)) (c, s₁) :=
    (hTh.differentiableAt (by simp)).hasFDerivAt
  have hu : deriv (fun u => deriv (fun s => e (p (G u i (s, 0)))) s₁) c =
      fderiv ℝ (fun q => shadowL (T q)) (c, s₁) (1, 0) := by
    have hevu : ∀ᶠ u in 𝓝 c, G u i (s₁, 0) ∈ range ψ :=
      (hcont.comp (f := fun u : ℝ => (u, s₁)) (by fun_prop)).continuousAt.preimage_mem_nhds
        (h.isOpen_range.mem_nhds hrc)
    have heq : (fun u => deriv (fun s => e (p (G u i (s, 0)))) s₁) =ᶠ[𝓝 c]
        fun u => shadowL (T (u, s₁)) := by
      filter_upwards [hevu] with u hu
      exact (h.deriv_core_eq_familyDeriv hG i hu).1
    rw [heq.deriv_eq]
    have hγ : HasDerivAt (fun u : ℝ => (u, s₁)) ((1 : ℝ), (0 : ℝ)) c :=
      (hasDerivAt_id c).prodMk (hasDerivAt_const c s₁)
    exact (hThd.comp_hasDerivAt c hγ).deriv
  have hs : iteratedDeriv 2 (fun s => e (p (G c i (s, 0)))) s₁ =
      fderiv ℝ (fun q => shadowL (T q)) (c, s₁) (0, 1) := by
    have hevs : ∀ᶠ s in 𝓝 s₁, G c i (s, 0) ∈ range ψ :=
      (hcont.comp (f := fun s : ℝ => (c, s)) (by fun_prop)).continuousAt.preimage_mem_nhds
        (h.isOpen_range.mem_nhds hrc)
    have heq : deriv (fun s => e (p (G c i (s, 0)))) =ᶠ[𝓝 s₁] fun s => shadowL (T (c, s)) := by
      filter_upwards [hevs] with s hs
      exact (h.deriv_core_eq_familyDeriv hG i hs).1
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
    have hγ : HasDerivAt (fun s : ℝ => (c, s)) ((0 : ℝ), (1 : ℝ)) s₁ :=
      (hasDerivAt_const s₁ c).prodMk (hasDerivAt_id s₁)
    exact (hThd.comp_hasDerivAt s₁ hγ).deriv
  have key := AxisCrossings.sum_sign_eq_add_of_cusp (D := fun u s => twistDet p e (G u) i s)
    (L := fun u s => twistLift p e ψ (G u) i s) hac hcb hxs hsy
    (fun q hq => (h.continuousAt_twistDet_family hG i
      (hr q.1 hq.1 q.2 hq.2)).continuousWithinAt)
    (fun q hq => (h.continuousAt_twistLift_family hG i (hr q.1 hq.1.1 q.2 hq.1.2)
      (himm q.1 hq.1.1 q.2 hq.1.2 hq.2)).continuousWithinAt)
    (fun u hu s hs hne h0 => h.twistLift_ne_zero (contMDiff_of_contMDiff_family hG u) i
      (hr u hu s hs) (hinj u hu s hs) (himm u hu s hs hne) h0)
    hends hsa hsb hxa hya hxb hyb hZa hZb
    (Th := fun q => shadowL (T q)) (νh := fun q => shadowL (N q)) (Tz := fun q => T q 2)
    (νz := fun q => N q 2) hTh hνh hTz hνz hDeq hLeq hT0 hTz0
    (by rw [← hu, ← hs]; exact hdet) htw
  have hcs : cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₁ =
      SignType.sign (T (c, s₁) 2 * planeDet (fderiv ℝ (fun q => shadowL (T q)) (c, s₁) (1, 0))
        (fderiv ℝ (fun q => shadowL (T q)) (c, s₁) (0, 1))) := by
    simp only [cuspSign]
    rw [hu, hs, hcore.2]
  simp only [twistSign, neg_mul, Finset.sum_neg_distrib]
  rw [hcs]
  linarith

/-- Let the cores of a smooth family of band germs, for the parameters of an interval `[x, y]`
and the times of `[a, b]`, lie over the domain of a fibre chart, with nonzero horizontal
velocity except at one time `c` and one parameter `s₁` strictly inside, where the velocity of
the shadow vanishes, its time derivative and the acceleration of the shadow are linearly
independent, and the twist function at the time `c` has a simple zero.  If at the times `a` and
`b` the zeros of the twist function in `[x, y]` are simple and different from `x` and `y`, and
if either the twist function and the vertical component at `x` and at `y` do not depend on the
time or `[x, y]` is a period, then the sum of the signs of the vertical points of `[x, y]` at
the time `a` exceeds the sum at the time `b` by twice the sign of the cusp. -/
theorem IsFibreChart.sum_twistSign_sub_eq_of_cusp (h : IsFibreChart o p e ψ)
    (hG : IsGermFamily I G) (i : Fin n) {a b c x y s₁ : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hcb : c < b) (hb : b ≤ 1) (hxs : x < s₁) (hsy : s₁ < y)
    (hsrc : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source)
    (himm : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, (u, s) ≠ (c, s₁) →
      deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0)
    (hends : (∀ u ∈ Icc a b,
        (twistDet p e (G u) i x = twistDet p e (G a) i x ∧
          twistLift p e ψ (G u) i x = twistLift p e ψ (G a) i x) ∧
        twistDet p e (G u) i y = twistDet p e (G a) i y ∧
          twistLift p e ψ (G u) i y = twistLift p e ψ (G a) i y) ∨ y = x + 1)
    (hsa : ∀ s ∈ Icc x y, twistDet p e (G a) i s = 0 → deriv (twistDet p e (G a) i) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, twistDet p e (G b) i s = 0 → deriv (twistDet p e (G b) i) s ≠ 0)
    (hxa : twistDet p e (G a) i x ≠ 0) (hya : twistDet p e (G a) i y ≠ 0)
    (hxb : twistDet p e (G b) i x ≠ 0) (hyb : twistDet p e (G b) i y ≠ 0) {Za Zb : Finset ℝ}
    (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ twistDet p e (G a) i s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ twistDet p e (G b) i s = 0)
    (h0 : deriv (fun s => e (p (G c i (s, 0)))) s₁ = 0)
    (hdet : planeDet (deriv (fun u => deriv (fun s => e (p (G u i (s, 0)))) s₁) c)
      (iteratedDeriv 2 (fun s => e (p (G c i (s, 0)))) s₁) ≠ 0)
    (htw : deriv (twistDet p e (G c) i) s₁ ≠ 0) :
    ∑ s ∈ Za, twistSign p e ψ (G a) i s - ∑ s ∈ Zb, twistSign p e ψ (G b) i s =
      2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₁ := by
  have hIcc : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  refine h.sum_twistSign_sub_eq_of_cusp_of_contMDiff hG.1 i hac hcb hxs hsy
    (fun u hu s _ => (hG.2 u (hIcc u hu)).2.2.1 i s)
    (fun u hu s _ => (hG.2 u (hIcc u hu)).2.2.2.2 i s) hsrc himm ?_ hsa hsb hxa hya hxb hyb
    hZa hZb h0 hdet htw
  rcases hends with hends | rfl
  · exact Or.inl hends
  · refine Or.inr fun u hu => ⟨?_, ?_⟩
    · have := twistDet_add_intCast (p := p) (e := e) i ((hG.2 u (hIcc u hu)).2.1 i) 1 x
      simpa using this
    · have := twistLift_add_intCast (p := p) (e := e) (ψ := ψ) i
        ((hG.2 u (hIcc u hu)).2.1 i) 1 x
      simpa using this

end Interval

/-! ### The half-twist number across a cusp -/

section HalfTwistNumber

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- The translates of a real number by the integers have finitely many points in every bounded
interval. -/
theorem finite_setOf_eq_add_intCast_inter_Icc (s₀ x y : ℝ) :
    ({s : ℝ | ∃ k : ℤ, s = s₀ + k} ∩ Icc x y).Finite := by
  refine ((Set.finite_Icc ⌈x - s₀⌉ ⌊y - s₀⌋).image fun k : ℤ => s₀ + (k : ℝ)).subset ?_
  rintro s ⟨⟨k, rfl⟩, hx, hy⟩
  exact ⟨k, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩

/-- **The signed count of the vertical points of the component with the cusp.**  Let a smooth
family of band germs move only over a disc of the base chart `e` of a fibre chart, with regular
shadows of the cores at all times of `[a, b]` except one time `c` strictly in between, at which
the shadows have one nondegenerate cusp, on the `i`-th core, where the twist function of the
germ has a simple zero.  If the germs at the times `a` and `b` are regular, the sum of the signs
of the vertical points of the `i`-th component with parameter in `[0, 1)` at the time `a`
exceeds the sum at the time `b` by twice the sign of the cusp. -/
theorem finsum_twistSign_sub_eq_of_isCuspEvent [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) univ)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀)
    (htw : deriv (twistDet p e (G c) i) s₀ ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {τa τb : ℝ → ℤ}
    (hτa : ∀ s, IsVerticalAt o p (G a) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G a i (s, 0)) ∈ e'.source → τa s = twistSign p e' ψ' (G a) i s)
    (hτb : ∀ s, IsVerticalAt o p (G b) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G b i (s, 0)) ∈ e'.source → τb s = twistSign p e' ψ' (G b) i s) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p (G a) i s} ∩ Ico (0 : ℝ) 1, τa s -
        ∑ᶠ s ∈ {s | IsVerticalAt o p (G b) i s} ∩ Ico (0 : ℝ) 1, τb s =
      2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ := by
  have hab : a ≤ b := (hac.trans hcb).le
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have hIcc : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  have hc01 : Icc (0 : ℝ) 1 ∈ 𝓝 c := Icc_mem_nhds (ha.trans_lt hac) (hcb.trans_le hb)
  -- the cores are closed curves near the time of the cusp
  have hper : ∀ᶠ u in 𝓝 c, ∀ s, G u i (s + 1, 0) = G u i (s, 0) := by
    filter_upwards [hc01] with u hu s
    exact (hG.2 u hu).2.1 i s 0
  have hperc : ∀ s t, G c i (s + 1, t) = G c i (s, t) := (hG.2 c (hIcc c hcI)).2.1 i
  set ε : ℤ := cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ with hε
  set S₀ : Set ℝ := {s | ∃ k : ℤ, s = s₀ + k} with hS₀
  have hQ : ∀ x y, (S₀ ∩ Icc x y).Finite := finite_setOf_eq_add_intCast_inter_Icc s₀
  -- the cusp at the translates of its parameter by the integers
  have hevk : ∀ s ∈ S₀, IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s := by
    rintro s ⟨k, rfl⟩
    exact hev.add_intCast hper k
  have hεk : ∀ s ∈ S₀, cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s = ε := by
    rintro s ⟨k, rfl⟩
    exact cuspSign_add_intCast (C := fun u i s => G u i (s, 0)) hper k
  have htwk : ∀ s ∈ S₀, deriv (twistDet p e (G c) i) s ≠ 0 := by
    rintro s ⟨k, rfl⟩
    rw [deriv_add_intCast fun s => by
      simpa using twistDet_add_intCast (p := p) (e := e) i hperc 1 s]
    exact htw
  -- the shadow of the core is immersed off the cusp
  have himm : ∀ u ∈ Icc a b, ∀ s, p (G u i (s, 0)) ∈ e.source → (u = c → s ∉ S₀) →
      deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0 := by
    intro u hu s hsrc hus
    by_cases huc : u = c
    · subst huc
      exact hev.isRegularOver.1 e ψ hψ i s
        (fun hmem => hus rfl (hev.eq_of_proj_eq i s hmem).2) hsrc
    · exact (hreg u hu huc).1 e ψ hψ i s (mem_univ _) hsrc
  refine (finsum_twistSign_sub_eq hp hψ hG hloc ha hab hb hra hrb i hτa hτb (Q := S₀) hQ
    (J := fun x y => 2 * ε * ∑ᶠ s ∈ S₀ ∩ Ico x y, (1 : ℤ)) ?_ ?_ ?_ ?_).trans ?_
  · -- additivity
    intro x y z hxy hyz
    rw [finsum_mem_inter_Ico_add hQ _ hxy hyz, mul_add]
  · -- period
    intro x y
    congr 1
    refine finsum_mem_eq_of_bijOn (fun s : ℝ => s - 1) ⟨?_, ?_, ?_⟩ fun _ _ => rfl
    · rintro s ⟨⟨k, rfl⟩, hx, hy⟩
      exact ⟨⟨k - 1, by push_cast; ring⟩, by linarith, by linarith⟩
    · intro s _ s' _ hss
      exact sub_left_injective hss
    · rintro z ⟨⟨k, rfl⟩, hx, hy⟩
      exact ⟨s₀ + k + 1, ⟨⟨k + 1, by push_cast; ring⟩, by linarith, by linarith⟩, by ring⟩
  · -- no cusp where nothing moves
    intro x y _ hstat
    have hempty : S₀ ∩ Ico x y = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
      have hconst : (fun u => deriv (fun s' => e (p (G u i (s', 0)))) s) =ᶠ[𝓝 c]
          fun _ => deriv (fun s' => e (p (G 0 i (s', 0)))) s := by
        filter_upwards [hc01] with u hu
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hstat s ⟨hs.2.1, hs.2.2.le⟩ u hu] with s' hs'
        rw [hs']
      have h1 := (hevk s hs.1).planeDet_time
      rw [hconst.deriv_eq, deriv_const, planeDet_zero_left] at h1
      exact h1 rfl
    rw [hempty]
    simp
  · -- the intervals of parameters over the chart
    intro x y hxy hy1 hsrc hends hxa hya hxb hyb hxQ hyQ Za Zb hZa hZb
    have hsrc' : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source :=
      fun u hu s hs => hsrc u (hIcc u hu) s hs
    have hsa : ∀ s ∈ Icc x y, twistDet p e (G a) i s = 0 →
        deriv (twistDet p e (G a) i) s ≠ 0 :=
      fun s hs h0 => hra.2.2 e ψ hψ i s (hsrc' a ⟨le_rfl, hab⟩ s hs) h0
    have hsb : ∀ s ∈ Icc x y, twistDet p e (G b) i s = 0 →
        deriv (twistDet p e (G b) i) s ≠ 0 :=
      fun s hs h0 => hrb.2.2 e ψ hψ i s (hsrc' b ⟨hab, le_rfl⟩ s hs) h0
    have hIco : ∀ s ∈ Icc x y, s ∈ S₀ → s ∈ S₀ ∩ Ico x y := fun s hs hsS =>
      ⟨hsS, hs.1, lt_of_le_of_ne hs.2 fun hy => hyQ (hy ▸ hsS)⟩
    by_cases hne : (S₀ ∩ Ico x y).Nonempty
    · obtain ⟨s₁, hs₁S, hs₁x, hs₁y⟩ := hne
      have hxs : x < s₁ := lt_of_le_of_ne hs₁x fun hx => hxQ (hx ▸ hs₁S)
      have hsingle : S₀ ∩ Ico x y = {s₁} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hs₁S, hs₁x, hs₁y⟩, fun s hs => ?_⟩
        obtain ⟨k₁, hk₁⟩ := hs₁S
        obtain ⟨⟨k, hk⟩, hsx, hsy⟩ := hs
        have h1 : ((k - k₁ : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h2 : (-1 : ℝ) < ((k - k₁ : ℤ) : ℝ) := by push_cast; linarith
        have h3 : k - k₁ < 1 := by exact_mod_cast h1
        have h4 : -1 < k - k₁ := by exact_mod_cast h2
        have h5 : k = k₁ := by omega
        rw [hk, hk₁, h5]
      rw [hsingle, finsum_mem_singleton, mul_one, ← hεk s₁ hs₁S]
      have hevs := hevk s₁ hs₁S
      refine hψ.sum_twistSign_sub_eq_of_cusp hG i ha hac hcb hb hxs hs₁y hsrc' ?_ hends hsa hsb
        hxa hya hxb hyb hZa hZb hevs.deriv_eq_zero hevs.planeDet_time (htwk s₁ hs₁S)
      intro u hu s hs hus
      refine himm u hu s (hsrc' u hu s hs) fun huc hsS => hus ?_
      have hs1 := hIco s hs hsS
      rw [hsingle] at hs1
      rw [huc, hs1]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have himm' : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
          deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0 := by
        intro u hu s hs
        refine himm u hu s (hsrc' u hu s hs) fun _ hsS => ?_
        have hs1 := hIco s hs hsS
        rw [hne] at hs1
        exact hs1
      rw [hne, hψ.sum_twistSign_eq_of_immersed hG i ha hab hb hxy.le hsrc' himm' hends hsa hsb
        hxa hya hxb hyb hZa hZb]
      simp
  · -- one translate in a period
    have hsingle : S₀ ∩ Ico (0 : ℝ) 1 = {Int.fract s₀} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨-⌊s₀⌋, ?_⟩, Int.fract_nonneg s₀,
        Int.fract_lt_one s₀⟩, ?_⟩
      · rw [← Int.self_sub_floor]
        push_cast
        ring
      · rintro s ⟨⟨k, rfl⟩, h0, h1⟩
        have hk : ⌊s₀ + k⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
        rw [Int.floor_add_intCast] at hk
        have hk' : k = -⌊s₀⌋ := by omega
        rw [hk', ← Int.self_sub_floor]
        push_cast
        ring
    rw [hsingle, finsum_mem_singleton, mul_one]

/-- **Across a cusp of the shadows the half-twist number drops by twice the sign of the cusp**,
over a fibred map.  Let a smooth family of band germs move only over a disc of the base chart of
a fibre chart, with regular shadows of the cores at all times of `[a, b]` except one time `c`
strictly in between, at which the shadows have one nondegenerate cusp where the twist function
of the germ has a simple zero.  If the germs at the times `a` and `b` are regular, the
half-twist number at the time `b` is the one at the time `a` minus twice the sign of the
cusp. -/
theorem IsHalfTwistNumber.eq_sub_of_isCuspEvent_of_isFibred [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) univ)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀)
    (htw : deriv (twistDet p e (G c) i) s₀ ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {ka kb : ℤ}
    (hka : IsHalfTwistNumber o p (G a) ka) (hkb : IsHalfTwistNumber o p (G b) kb) :
    kb = ka - 2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ := by
  have hab : a ≤ b := (hac.trans hcb).le
  obtain ⟨τa, hτa⟩ := hra.exists_forall_eq_twistSign hp
  obtain ⟨τb, hτb⟩ := hrb.exists_forall_eq_twistSign hp
  rw [hka.eq_sum_finsum hp hra.1.2.2.2.2 hτa, hkb.eq_sum_finsum hp hrb.1.2.2.2.2 hτb]
  have hcomp : ∀ j, ∑ᶠ s ∈ {s | IsVerticalAt o p (G a) j s} ∩ Ico (0 : ℝ) 1, τa j s -
      ∑ᶠ s ∈ {s | IsVerticalAt o p (G b) j s} ∩ Ico (0 : ℝ) 1, τb j s =
      if j = i then 2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ else 0 := by
    intro j
    split_ifs with hji
    · rw [hji]
      exact finsum_twistSign_sub_eq_of_isCuspEvent hp hψ hG hloc ha hac hcb hb hreg hev htw
        hra hrb (hτa i) (hτb i)
    · refine sub_eq_zero.2 (finsum_twistSign_eq_of_immersed hp hψ hG hloc ha hab hb j ?_
        hra hrb (hτa j) (hτb j))
      intro u hu s hsrc
      by_cases huc : u = c
      · subst huc
        exact hev.isRegularOver.1 e ψ hψ j s
          (fun hmem => hji (hev.eq_of_proj_eq j s hmem).1) hsrc
      · exact (hreg u hu huc).1 e ψ hψ j s (mem_univ _) hsrc
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hcomp j
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i] at hsum
  simp only [Finset.mem_univ, if_true] at hsum
  linarith

/-- **Across a cusp of the shadows the half-twist number drops by twice the sign of the cusp.**
Let a smooth family of band germs over a smoothly fibred map to a surface move only over a disc
of the base chart of a fibre chart, with regular shadows of the cores at all times of `[a, b]`
except one time `c` strictly in between, at which the shadows have one nondegenerate cusp where
the twist function of the germ has a simple zero.  If the germs at the times `a` and `b` are
regular, the half-twist number at the time `b` is the one at the time `a` minus twice the sign
of the cusp: the vertical point at the cusp changes its sign. -/
theorem IsHalfTwistNumber.eq_sub_of_isCuspEvent [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hp : IsSmoothlyFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) univ)
    {i : Fin n} {s₀ : ℝ} (hev : IsCuspEvent o p e (fun u i s => G u i (s, 0)) c i s₀)
    (htw : deriv (twistDet p e (G c) i) s₀ ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {ka kb : ℤ}
    (hka : IsHalfTwistNumber o p (G a) ka) (hkb : IsHalfTwistNumber o p (G b) kb) :
    kb = ka - 2 * cuspSign p e ψ (fun u i s => G u i (s, 0)) c i s₀ :=
  hka.eq_sub_of_isCuspEvent_of_isFibred hp.1 hψ hG hloc ha hac hcb hb hreg hev htw hra hrb hkb

end HalfTwistNumber

end Skein.Fibred
