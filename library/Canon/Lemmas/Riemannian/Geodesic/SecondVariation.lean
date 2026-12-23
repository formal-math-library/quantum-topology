/-
The second variation of energy in coordinates.
-/
import Canon.Lemmas.Analysis.SecondDerivativeApply
import Canon.Lemmas.Riemannian.CurvatureTensor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The second variation of energy

Let `g` be a metric in coordinates on `U` and `V s u` a variation inside `U` of a geodesic
`u ↦ V 0 u` with velocity `T`, variation field `J` and second derivative `Q` in `s`.  With
`DJ = J' + Γ(T, J)` and `A = Q + Γ(J, J)`, the energy `∫ g(∂ᵤV, ∂ᵤV)` is at most
`E₀ + 2 s [g(J, T)] + s² (∫ (|DJ|² - g(R(T, J) J, T)) + [g(A, T)] + ε)` near `s = 0`
(`Riemannian.IsMetricOn.eventually_energy_le`).  This is the second variation formula in the form
which gives upper supports of squared distance functions.
-/

open Set Filter
open scoped Topology ContDiff
open SecondDerivative (continuousOn_fderiv_apply continuousOn_fderiv_fderiv_apply
  hasDerivAt_fderiv_apply hasFDerivAt_fderiv_apply)

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- A function with second derivative at most `c` on an interval about `0` lies below its Taylor
polynomial with coefficient `c`. -/
theorem le_taylor_of_second_deriv_le {f f' f'' : ℝ → ℝ} {δ c : ℝ}
    (hf : ∀ s ∈ Icc (-δ) δ, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc (-δ) δ, HasDerivAt f' (f'' s) s)
    (hc : ∀ s ∈ Icc (-δ) δ, f'' s ≤ c) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    f s ≤ f 0 + s * f' 0 + s ^ 2 / 2 * c := by
  set k : ℝ → ℝ := fun t => f t - (f 0 + t * f' 0 + t ^ 2 / 2 * c)
  have hk : ∀ t ∈ Icc (-δ) δ, HasDerivAt k (f' t - (f' 0 + t * c)) t := fun t ht => by
    refine ((hf t ht).sub ((((hasDerivAt_id t).mul_const (f' 0)).const_add (f 0)).add
      (((hasDerivAt_pow 2 t).div_const 2).mul_const c))).congr_deriv ?_
    simp
  have hk' : ∀ t ∈ Icc (-δ) δ, HasDerivAt (fun t => f' t - (f' 0 + t * c)) (f'' t - c) t :=
    fun t ht => ((hf' t ht).sub (((hasDerivAt_id t).mul_const c).const_add (f' 0))).congr_deriv
      (by simp)
  have anti : AntitoneOn (fun t => f' t - (f' 0 + t * c)) (Icc (-δ) δ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hk' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hk' t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => sub_nonpos.2 (hc t (interior_subset ht))
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hk0 : k 0 = 0 := by simp [k]
  suffices k s ≤ k 0 by rw [hk0] at this; simp only [k] at this; linarith
  rcases le_total 0 s with h | h
  · have hsub : Icc 0 s ⊆ Icc (-δ) δ := Icc_subset_Icc h0.1 hs.2
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
      (fun t ht => (hk t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hk t (hsub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    simpa using anti h0 (hsub (interior_subset ht)) (interior_subset ht).1
  · have hsub : Icc s 0 ⊆ Icc (-δ) δ := Icc_subset_Icc hs.1 h0.2
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s 0)
      (fun t ht => (hk t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hk t (hsub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    simpa using anti (hsub (interior_subset ht)) h0 (interior_subset ht).2

/-- A jointly continuous function on a rectangle is continuous along the second variable. -/
theorem continuousOn_slice {F : Type*} [TopologicalSpace F] {φ : ℝ → ℝ → F} {S T : Set ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (S ×ˢ T)) {s : ℝ} (hs : s ∈ S) :
    ContinuousOn (φ s) T :=
  hφ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu => ⟨hs, hu⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

namespace IsMetricOn

/-- The integrand of the second derivative of energy, at one point of a geodesic, is twice the
index integrand plus the derivative of twice the boundary term. -/
theorem second_variation_eq (h : IsMetricOn g U) (hy : y ∈ U) (T J J' Q Q' : E) :
    fderiv ℝ (fderiv ℝ g) y J J T T + fderiv ℝ g y Q T T + 4 * fderiv ℝ g y J J' T
        + 2 * g y Q' T + 2 * g y J' J' =
      2 * (g y (J' + christoffelCLM g y T J) (J' + christoffelCLM g y T J)
          - g y (curvature g y T J J) T)
        + 2 * (fderiv ℝ g y T (Q + christoffelCLM g y J J) T
          + g y (Q' + fderiv ℝ (christoffelCLM g) y T J J
            + (christoffelCLM g y J' J + christoffelCLM g y J J')) T
          + g y (Q + christoffelCLM g y J J) (-christoffelCLM g y T T)) := by
  set C := christoffelCLM g with hC
  set D := fderiv ℝ C y with hD
  have hc : ∀ z ∈ U, ∀ p q r, fderiv ℝ g z p q r = g z (C z p q) r + g z q (C z p r) :=
    fun z hz p q r => by
      simpa [hC] using fderiv_eq_christoffel h.symm (h.isInvertible hz) p q r
  have hsym : ∀ p q, C y p q = C y q p := fun p q => by
    simp [hC, christoffel_comm h.symm y p q]
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have key : fderiv ℝ (fderiv ℝ g) y J J T T =
      2 * (fderiv ℝ g y J (C y J T) T + g y (D J J T) T) := by
    have hl := ((hasFDerivAt_fderiv_apply (h.contDiffAt hy) J).clm_apply
      (hasFDerivAt_const T y)).clm_apply (hasFDerivAt_const T y)
    have e1 := (hgd.clm_apply (((h.differentiableAt_christoffelCLM hy).hasFDerivAt.clm_apply
      (hasFDerivAt_const J y)).clm_apply (hasFDerivAt_const T y))).clm_apply
      (hasFDerivAt_const T y)
    have := congrArg (fun L : E →L[ℝ] ℝ => L J) (hl.unique
      ((e1.const_mul 2).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => by
        dsimp only
        rw [hc z hz J T T, h.symm z T]
        ring)))
    simpa [hC, hD, mul_add, add_comm] using this
  have hDsym : D J T J = D J J T := by
    have hd : HasFDerivAt C D y := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
    have := congrArg (fun L : E →L[ℝ] E => L J) (((hd.clm_apply
      (hasFDerivAt_const T y)).clm_apply
      (hasFDerivAt_const J y)).unique (((hd.clm_apply (hasFDerivAt_const J y)).clm_apply
        (hasFDerivAt_const T y)).congr_of_eventuallyEq (Eventually.of_forall fun z => by
          simp [hC, christoffel_comm h.symm z T J])))
    simpa using this
  rw [key, h.curvature_eq hy, hc y hy, hc y hy, hc y hy, hc y hy]
  simp only [← hC, ← hD, hDsym, map_add, map_sub, map_neg, add_apply, sub_apply, hsym J' J,
    hsym Q T, hsym J T]
  linarith [h.symm y (C y T J) J', h.symm y J' (C y T J), h.symm y T (C y T Q),
    h.symm y (C y J J') T, h.symm y T (C y J J'), h.symm y (C y T (C y J J)) T,
    h.symm y (C y J J) (C y T T), h.symm y Q (C y T T), h.symm y J' T]

/-- **The second variation of energy**, as an upper bound near the geodesic. -/
theorem eventually_energy_le (h : IsMetricOn g U) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {V Vu Vs Vsu Vss Vssu : ℝ → ℝ → E}
    (hU : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, V s u ∈ U)
    (cV : ContinuousOn (Function.uncurry V) (Icc (-δ) δ ×ˢ Icc a b))
    (cVu : ContinuousOn (Function.uncurry Vu) (Icc (-δ) δ ×ˢ Icc a b))
    (cVs : ContinuousOn (Function.uncurry Vs) (Icc (-δ) δ ×ˢ Icc a b))
    (cVsu : ContinuousOn (Function.uncurry Vsu) (Icc (-δ) δ ×ˢ Icc a b))
    (cVss : ContinuousOn (Function.uncurry Vss) (Icc (-δ) δ ×ˢ Icc a b))
    (cVssu : ContinuousOn (Function.uncurry Vssu) (Icc (-δ) δ ×ˢ Icc a b))
    (dV : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => V r u) (Vs s u) s)
    (dVs : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => Vs r u) (Vss s u) s)
    (dVu : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => Vu r u) (Vsu s u) s)
    (dVsu : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => Vsu r u) (Vssu s u) s)
    (dT : ∀ u ∈ Ioo a b, HasDerivAt (V 0) (Vu 0 u) u)
    (dgeo : ∀ u ∈ Ioo a b,
      HasDerivAt (Vu 0) (-christoffel g (V 0 u) (Vu 0 u) (Vu 0 u)) u)
    (dJ : ∀ u ∈ Ioo a b, HasDerivAt (Vs 0) (Vsu 0 u) u)
    (dQ : ∀ u ∈ Ioo a b, HasDerivAt (Vss 0) (Vssu 0 u) u)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (∫ u in a..b, g (V s u) (Vu s u) (Vu s u)) ≤
      (∫ u in a..b, g (V 0 u) (Vu 0 u) (Vu 0 u))
        + 2 * s * (g (V 0 b) (Vs 0 b) (Vu 0 b) - g (V 0 a) (Vs 0 a) (Vu 0 a))
        + s ^ 2 * ((∫ u in a..b,
            (g (V 0 u) (Vsu 0 u + christoffel g (V 0 u) (Vu 0 u) (Vs 0 u))
                (Vsu 0 u + christoffel g (V 0 u) (Vu 0 u) (Vs 0 u))
              - g (V 0 u) (curvature g (V 0 u) (Vu 0 u) (Vs 0 u) (Vs 0 u)) (Vu 0 u)))
          + (g (V 0 b) (Vss 0 b + christoffel g (V 0 b) (Vs 0 b) (Vs 0 b)) (Vu 0 b)
            - g (V 0 a) (Vss 0 a + christoffel g (V 0 a) (Vs 0 a) (Vs 0 a)) (Vu 0 a))
          + ε) := by
  set K : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc a b with hK
  have hmaps : MapsTo (Function.uncurry V) K U := fun p hp => hU p.1 hp.1 p.2 hp.2
  have cG : ContinuousOn (fun p : ℝ × ℝ => g (V p.1 p.2)) K :=
    h.contDiffOn.continuousOn.comp cV hmaps
  set f : ℝ → ℝ → ℝ := fun s u => g (V s u) (Vu s u) (Vu s u) with hf
  set f1 : ℝ → ℝ → ℝ := fun s u =>
    fderiv ℝ g (V s u) (Vs s u) (Vu s u) (Vu s u) + 2 * g (V s u) (Vsu s u) (Vu s u) with hf1
  set f2 : ℝ → ℝ → ℝ := fun s u =>
    fderiv ℝ (fderiv ℝ g) (V s u) (Vs s u) (Vs s u) (Vu s u) (Vu s u)
      + fderiv ℝ g (V s u) (Vss s u) (Vu s u) (Vu s u)
      + 4 * fderiv ℝ g (V s u) (Vs s u) (Vsu s u) (Vu s u)
      + 2 * g (V s u) (Vssu s u) (Vu s u) + 2 * g (V s u) (Vsu s u) (Vsu s u) with hf2
  have cf : ContinuousOn (Function.uncurry f) K := (cG.clm_apply cVu).clm_apply cVu
  have cf1 : ContinuousOn (Function.uncurry f1) K :=
    (((continuousOn_fderiv_apply h.contDiffOn h.isOpen cV hmaps cVs).clm_apply cVu).clm_apply
      cVu).add (((cG.clm_apply cVsu).clm_apply cVu).const_mul 2)
  have cf2 : ContinuousOn (Function.uncurry f2) K :=
    (((((continuousOn_fderiv_fderiv_apply h.contDiffOn h.isOpen cV hmaps cVs cVs).clm_apply
        cVu).clm_apply cVu).add
      (((continuousOn_fderiv_apply h.contDiffOn h.isOpen cV hmaps cVss).clm_apply cVu).clm_apply
        cVu)).add
      ((((continuousOn_fderiv_apply h.contDiffOn h.isOpen cV hmaps cVs).clm_apply cVsu).clm_apply
        cVu).const_mul 4)).add
      (((cG.clm_apply cVssu).clm_apply cVu).const_mul 2) |>.add
      (((cG.clm_apply cVsu).clm_apply cVsu).const_mul 2)
  have dG : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b,
      HasDerivAt (fun r => g (V r u)) (fderiv ℝ g (V s u) (Vs s u)) s := fun s hs u hu =>
    ((h.contDiffAt (hU s hs u hu)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (dV s hs u hu)
  have df : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => f r u) (f1 s u) s := by
    intro s hs u hu
    refine (((dG s hs u hu).clm_apply (dVu s hs u hu)).clm_apply (dVu s hs u hu)).congr_deriv ?_
    simp only [hf1, add_apply]
    rw [h.symm (V s u) (Vu s u) (Vsu s u)]
    ring
  have df1 : ∀ s ∈ Icc (-δ) δ, ∀ u ∈ Icc a b, HasDerivAt (fun r => f1 r u) (f2 s u) s := by
    intro s hs u hu
    refine (((hasDerivAt_fderiv_apply (V := fun r => V r u) (h.contDiffAt (hU s hs u hu))
      (dV s hs u hu) (dVs s hs u hu)).clm_apply (dVu s hs u hu)).clm_apply (dVu s hs u hu)).add
      ((((dG s hs u hu).clm_apply (dVsu s hs u hu)).clm_apply
        (dVu s hs u hu)).const_mul 2) |>.congr_deriv ?_
    simp only [hf2, add_apply]
    rw [fderiv_bilin_symm h.symm (V s u) (Vs s u) (Vu s u) (Vsu s u)]
    ring
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hint : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc a b) →
      IntervalIntegrable φ MeasureTheory.volume a b := fun hφ => hφ.intervalIntegrable_of_Icc hab
  have cV₀ := continuousOn_slice cV (s := 0) h0
  have cVu₀ := continuousOn_slice cVu (s := 0) h0
  have cVs₀ := continuousOn_slice cVs (s := 0) h0
  have cVsu₀ := continuousOn_slice cVsu (s := 0) h0
  have cVss₀ := continuousOn_slice cVss (s := 0) h0
  have cf₀ := continuousOn_slice cf (s := 0) h0
  have cf1₀ := continuousOn_slice cf1 (s := 0) h0
  have cf2₀ := continuousOn_slice cf2 (s := 0) h0
  have cc : ContinuousOn (fun u => g (V 0 u)) (Icc a b) :=
    h.contDiffOn.continuousOn.comp cV₀ fun u hu => hU 0 h0 u hu
  have cC : ContinuousOn (fun u => christoffelCLM g (V 0 u)) (Icc a b) :=
    h.contDiffOn_christoffelCLM.continuousOn.comp cV₀ fun u hu => hU 0 h0 u hu
  have dGu : ∀ u ∈ Ioo a b,
      HasDerivAt (fun r => g (V 0 r)) (fderiv ℝ g (V 0 u) (Vu 0 u)) u := fun u hu =>
    ((h.contDiffAt (hU 0 h0 u (Ioo_subset_Icc_self hu))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt u (dT u hu)
  -- the boundary terms
  have e1 : (∫ u in a..b, f1 0 u) =
      2 * g (V 0 b) (Vs 0 b) (Vu 0 b) - 2 * g (V 0 a) (Vs 0 a) (Vu 0 a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (((cc.clm_apply cVs₀).clm_apply cVu₀).const_mul 2)
      (fun u hu => ?_) (hint cf1₀)
    refine ((((dGu u hu).clm_apply (dJ u hu)).clm_apply (dgeo u hu)).const_mul 2).congr_deriv ?_
    have hy := hU 0 h0 u (Ioo_subset_Icc_self hu)
    simp only [hf1, add_apply, map_neg]
    rw [fderiv_eq_christoffel h.symm (h.isInvertible hy),
      fderiv_eq_christoffel h.symm (h.isInvertible hy),
      christoffel_comm h.symm (V 0 u) (Vs 0 u) (Vu 0 u),
      h.symm (V 0 u) (Vu 0 u) (christoffel g (V 0 u) (Vu 0 u) (Vs 0 u))]
    ring
  set I : ℝ → ℝ := fun u =>
    g (V 0 u) (Vsu 0 u + christoffel g (V 0 u) (Vu 0 u) (Vs 0 u))
      (Vsu 0 u + christoffel g (V 0 u) (Vu 0 u) (Vs 0 u))
      - g (V 0 u) (curvature g (V 0 u) (Vu 0 u) (Vs 0 u) (Vs 0 u)) (Vu 0 u) with hI
  have cA : ContinuousOn (fun u => Vsu 0 u + christoffelCLM g (V 0 u) (Vu 0 u) (Vs 0 u))
      (Icc a b) :=
    cVsu₀.add ((cC.clm_apply cVu₀).clm_apply cVs₀)
  have cI : ContinuousOn I (Icc a b) := by
    have cD : ContinuousOn (fun u => fderiv ℝ (christoffelCLM g) (V 0 u)) (Icc a b) :=
      (h.contDiffOn_christoffelCLM.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).continuousOn.comp
        cV₀ fun u hu => hU 0 h0 u hu
    have cR : ContinuousOn (fun u => curvature g (V 0 u) (Vu 0 u) (Vs 0 u) (Vs 0 u)) (Icc a b) :=
      ((((((cD.clm_apply cVu₀).clm_apply cVs₀).clm_apply cVs₀).sub
        (((cD.clm_apply cVs₀).clm_apply cVu₀).clm_apply cVs₀)).add
        ((cC.clm_apply cVu₀).clm_apply ((cC.clm_apply cVs₀).clm_apply cVs₀))).sub
        ((cC.clm_apply cVs₀).clm_apply ((cC.clm_apply cVu₀).clm_apply cVs₀))).congr
        fun u hu => h.curvature_eq (hU 0 h0 u hu) _ _ _
    exact ((cc.clm_apply cA).clm_apply cA).sub ((cc.clm_apply cR).clm_apply cVu₀)
  set B : ℝ → ℝ := fun u =>
    2 * g (V 0 u) (Vss 0 u + christoffel g (V 0 u) (Vs 0 u) (Vs 0 u)) (Vu 0 u) with hB
  have e2 : (∫ u in a..b, f2 0 u) = 2 * (∫ u in a..b, I u) + (B b - B a) := by
    have h2I := (hint cI).const_mul 2
    rw [← sub_eq_iff_eq_add', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint cf2₀) h2I]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (((cc.clm_apply (cVss₀.add ((cC.clm_apply cVs₀).clm_apply
        cVs₀))).clm_apply cVu₀).const_mul 2)
      (fun u hu => ?_) ((hint cf2₀).sub h2I)
    have hy := hU 0 h0 u (Ioo_subset_Icc_self hu)
    have dC := (h.differentiableAt_christoffelCLM hy).hasFDerivAt.comp_hasDerivAt u (dT u hu)
    refine ((((dGu u hu).clm_apply ((dQ u hu).add ((dC.clm_apply (dJ u hu)).clm_apply
      (dJ u hu)))).clm_apply (dgeo u hu)).const_mul 2).congr_deriv ?_
    have key := h.second_variation_eq hy (Vu 0 u) (Vs 0 u) (Vsu 0 u) (Vss 0 u) (Vssu 0 u)
    simp only [hf2, hI, Function.comp_apply, Pi.add_apply, add_apply, christoffelCLM_apply,
      map_add, map_neg] at key ⊢
    linarith
  -- uniform Taylor bound
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η * (b - a) ≤ 2 * ε := by
    refine ⟨2 * ε / (b - a + 1), by have := sub_nonneg.2 hab; positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cf2) η hη
  set r := min δ (ρ / 2)
  have hr : 0 < r := lt_min hδ (half_pos hρ)
  have hsub : Icc (-r) r ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hr) hr] with s hs
  have hpt : ∀ u ∈ Icc a b, f s u ≤ f 0 u + s * f1 0 u + s ^ 2 / 2 * (f2 0 u + η) := fun u hu =>
    le_taylor_of_second_deriv_le (fun t ht => df t (hsub ht) u hu)
      (fun t ht => df1 t (hsub ht) u hu) (fun t ht => by
        have hd : dist (t, u) ((0 : ℝ), u) < ρ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
          exact (abs_le.2 ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
        have := huc (t, u) ⟨hsub ht, hu⟩ (0, u) ⟨h0, hu⟩ hd
        rw [Real.dist_eq] at this
        simp only [Function.uncurry_apply_pair] at this
        linarith [(abs_lt.1 this).2]) hs
  have i0 := hint cf₀
  have i1 := (hint cf1₀).const_mul s
  have i2 := ((hint cf2₀).add (intervalIntegrable_const (c := η))).const_mul (s ^ 2 / 2)
  have hle := intervalIntegral.integral_mono_on hab
    (hint (continuousOn_slice cf (s := s) (hsub hs)))
    ((i0.add i1).add i2) hpt
  rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint cf2₀) intervalIntegrable_const, e1, e2,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  simp only [hf, hB] at hle
  have := mul_le_mul_of_nonneg_left hηε (div_nonneg (sq_nonneg s) zero_le_two)
  linarith

end IsMetricOn

end Riemannian
