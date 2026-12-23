/-
Totally geodesic immersions in coordinates, and the metric of a retraction.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# The metric of a retraction makes the submanifold totally geodesic

Let `φ` parametrise a submanifold of a Euclidean space, `R` be a left inverse of it on an open
set and `S x = x - φ (R x)`.  A metric `h` of the parameters gives the metric `R^* h + S^* ⟨·, ·⟩`
of the ambient space.  For it `φ` is isometric and its second fundamental form vanishes, so the
curvature of the ambient metric on tangent vectors is that of `h`.

## Main results

* `Riemannian.Width.map_christoffel_of_retraction`: the second fundamental form vanishes.
* `Riemannian.Width.map_curvature_of_totallyGeodesic`: curvature of a totally geodesic immersion.
-/

open Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

namespace Riemannian.Width

variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {h : F → F →L[ℝ] F →L[ℝ] ℝ} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set F} {V : Set E}
  {φ : F → E} {R : E → F} {y : F}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- **The retraction metric.**  If `G` is `R^* h + S^* ⟨·, ·⟩` near `φ y` for a left inverse `R`
of `φ` and `S x = x - φ (R x)`, then `φ` is isometric at `y`. -/
theorem map_apply_of_retraction (hφ : ContDiffAt ℝ 2 φ y) (hR : ContDiffAt ℝ 2 R (φ y))
    (hinv : ∀ᶠ z in 𝓝 y, R (φ z) = z)
    (hG : ∀ a b, G (φ y) a b = h (R (φ y)) (fderiv ℝ R (φ y) a) (fderiv ℝ R (φ y) b) +
      ⟪a - fderiv ℝ φ (R (φ y)) (fderiv ℝ R (φ y) a),
        b - fderiv ℝ φ (R (φ y)) (fderiv ℝ R (φ y) b)⟫) (u v : F) :
    G (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) = h y u v := by
  have hc : ∀ w, fderiv ℝ R (φ y) (fderiv ℝ φ y w) = w := fun w => by
    have h1 : HasFDerivAt (R ∘ φ) ((fderiv ℝ R (φ y)).comp (fderiv ℝ φ y)) y :=
      ((hR.differentiableAt (by simp)).hasFDerivAt).comp y
        (hφ.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (R ∘ φ) (ContinuousLinearMap.id ℝ F) y :=
      (hasFDerivAt_id y).congr_of_eventuallyEq hinv
    exact congrArg (fun L : F →L[ℝ] F => L w) (h1.unique h2)
  rw [hG, hinv.self_of_nhds, hc, hc]
  simp

/-- **The second fundamental form of the retraction metric vanishes.** -/
theorem map_christoffel_of_retraction (hh : IsMetricOn h W) (hG' : IsMetricOn G V) (hy : y ∈ W)
    (hy' : φ y ∈ V) (hφ : ContDiffAt ℝ 3 φ y) (hR : ContDiffAt ℝ 2 R (φ y))
    (hinv : ∀ᶠ z in 𝓝 y, R (φ z) = z)
    (hG : ∀ᶠ x in 𝓝 (φ y), ∀ a b, G x a b = h (R x) (fderiv ℝ R x a) (fderiv ℝ R x b) +
      ⟪a - fderiv ℝ φ (R x) (fderiv ℝ R x a), b - fderiv ℝ φ (R x) (fderiv ℝ R x b)⟫) (u v : F) :
    fderiv ℝ φ y (christoffel h y u v) =
      fderiv ℝ (fderiv ℝ φ) y u v +
        christoffel G (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) := by
  have hR0 : R (φ y) = y := hinv.self_of_nhds
  set A := fderiv ℝ φ y with hA
  set B := fderiv ℝ (fderiv ℝ φ) y with hB
  set P := fderiv ℝ R (φ y) with hP
  set Q := fderiv ℝ (fderiv ℝ R) (φ y) with hQ
  have hBs : ∀ a b, B a b = B b a := fun a b =>
    ((hφ.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq a b
  have hQs : ∀ a b, Q a b = Q b a := fun a b => (hR.isSymmSndFDerivAt (by simp)).eq a b
  have hφd : HasFDerivAt φ A y := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hRd : HasFDerivAt R P (φ y) := (hR.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ φ) B y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hPd : HasFDerivAt (fderiv ℝ R) Q (φ y) :=
    ((hR.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hhd : HasFDerivAt h (fderiv ℝ h y) y :=
    ((hh.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of `R ∘ φ = id`, once and twice
  have hev : ∀ᶠ z in 𝓝 y, ∀ w, fderiv ℝ R (φ z) (fderiv ℝ φ z w) = w := by
    filter_upwards [hinv.eventually_nhds, (hφ.of_le (m := 1) (by norm_num)).eventually (by simp),
      hφd.continuousAt.eventually ((hR.of_le (m := 1) (by norm_num)).eventually (by simp))]
      with z hz hφz hRz
    intro w
    have h1 : HasFDerivAt (R ∘ φ) ((fderiv ℝ R (φ z)).comp (fderiv ℝ φ z)) z :=
      ((hRz.differentiableAt one_ne_zero).hasFDerivAt).comp z
        (hφz.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (R ∘ φ) (ContinuousLinearMap.id ℝ F) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq hz
    exact congrArg (fun L : F →L[ℝ] F => L w) (h1.unique h2)
  have hPA : ∀ w, P (A w) = w := hev.self_of_nhds
  have hQB : ∀ a b, Q (A a) (A b) + P (B a b) = 0 := fun a b => by
    have e1 := (hPd.comp y hφd).clm_apply (hAd.clm_apply (hasFDerivAt_const b y))
    have e2 : HasFDerivAt (fun z => fderiv ℝ R (φ z) (fderiv ℝ φ z b)) (0 : F →L[ℝ] F) y :=
      (hasFDerivAt_const b y).congr_of_eventuallyEq (hev.mono fun z hz => hz b)
    have e := congrArg (fun L : F →L[ℝ] F => L a) (e1.unique e2)
    simp [← hA, ← hP] at e
    rw [add_comm] at e
    exact e
  -- the derivative of the retraction metric
  set N : E → E →L[ℝ] E := fun x => ContinuousLinearMap.id ℝ E - (fderiv ℝ φ (R x)).comp (fderiv ℝ R x)
    with hN
  have hAdR : HasFDerivAt (fun x => fderiv ℝ φ (R x)) (B.comp P) (φ y) := by
    have h : HasFDerivAt (fderiv ℝ φ) B (R (φ y)) := by rwa [hR0]
    exact h.comp (φ y) hRd
  have hhdR : HasFDerivAt (fun x => h (R x)) ((fderiv ℝ h y).comp P) (φ y) := by
    have h' : HasFDerivAt h (fderiv ℝ h y) (R (φ y)) := by rwa [hR0]
    exact h'.comp (φ y) hRd
  have hN0 : ∀ a, N (φ y) (A a) = 0 := fun a => by simp [hN, hR0, ← hA, ← hP, hPA]
  have hN1 : ∀ w a, fderiv ℝ N (φ y) w (A a) = -(B (P w) a + A (Q w (A a))) := fun w a => by
    have e := ((hAdR.clm_comp hPd).const_sub (ContinuousLinearMap.id ℝ E)).fderiv
    rw [hN, e]
    simp [hR0, ← hA, ← hP, hPA]
    abel
  have hNd : DifferentiableAt ℝ N (φ y) :=
    ((hAdR.clm_comp hPd).const_sub (ContinuousLinearMap.id ℝ E)).differentiableAt
  have hd : ∀ w a b, fderiv ℝ G (φ y) w a b =
      fderiv ℝ h y (P w) (P a) (P b) + h y (Q w a) (P b) + h y (P a) (Q w b) +
        (⟪fderiv ℝ N (φ y) w a, N (φ y) b⟫ + ⟪N (φ y) a, fderiv ℝ N (φ y) w b⟫) := fun w a b => by
    have h1 := (hhdR.clm_apply (hPd.clm_apply (hasFDerivAt_const a (φ y)))).clm_apply
      (hPd.clm_apply (hasFDerivAt_const b (φ y)))
    have h2 := (hNd.hasFDerivAt.clm_apply (hasFDerivAt_const a (φ y))).inner ℝ
      (hNd.hasFDerivAt.clm_apply (hasFDerivAt_const b (φ y)))
    have e : fderiv ℝ (fun x => G x a b) (φ y) w = _ :=
      congrArg (fun L : E →L[ℝ] ℝ => L w)
        ((h1.add h2).congr_of_eventuallyEq (hG.mono fun x hx => by
          simp only [hN, Pi.add_apply]
          exact hx a b)).fderiv
    rw [fderiv_bilin_apply ((hG'.contDiffAt hy').differentiableAt (by simp))] at e
    rw [e]
    simp [hR0, ← hP, fderivInnerCLM_apply]
    ring
  have key : ∀ w, G (φ y) (A (christoffel h y u v)) w =
      G (φ y) (B u v + christoffel G (φ y) (A u) (A v)) w := fun w => by
    have hGy : ∀ a b, G (φ y) a b = h y (P a) (P b) + ⟪N (φ y) a, N (φ y) b⟫ := fun a b => by
      rw [hG.self_of_nhds a b]
      simp [hN, hR0, ← hP]
    have hl : ∀ (g' : E → E →L[ℝ] E →L[ℝ] ℝ) (z a b c : E), (g' z).IsInvertible →
        g' z (christoffel g' z a b) c = christoffelLower g' z a b c := fun g' z a b c hz => by
      rw [christoffel, hz.self_apply_inverse]
    have hl' : ∀ c, h y (christoffel h y u v) c = christoffelLower h y u v c := fun c => by
      rw [christoffel, (hh.isInvertible hy).self_apply_inverse]
    have hq1 : P (B u v) = -Q (A u) (A v) := eq_neg_of_add_eq_zero_right (hQB u v)
    have hb : N (φ y) (B u v) = B u v + A (Q (A u) (A v)) := by
      simp [hN, hR0, ← hA, ← hP, hq1]
    rw [map_add, add_apply, hl G (φ y) _ _ _ (hG'.isInvertible hy'), hGy, hGy, hN0, hPA, hl',
      inner_zero_left, add_zero, hq1, hb, christoffelLower_eq, christoffelLower_eq, hd, hd, hd]
    simp only [hPA, hN0, inner_zero_left, inner_zero_right, hN1, map_neg, neg_apply,
      inner_neg_left, inner_add_left, inner_add_right, inner_neg_right]
    rw [hQs (A v) w, hQs (A v) (A u), hQs w (A u), hBs v u, hh.symm y (Q (A u) w) v]
    ring
  refine sub_eq_zero.1 (by_contra fun hne => (hG'.pos _ hy' _ hne).ne' ?_)
  rw [map_sub (G (φ y)), sub_apply, key, sub_self]

/-- **Curvature along a totally geodesic immersion.** -/
theorem map_curvature_of_totallyGeodesic (hh : IsMetricOn h W) (hG' : IsMetricOn G V) (hy : y ∈ W)
    (hy' : φ y ∈ V) (hφ : ContDiffAt ℝ 3 φ y)
    (hev : ∀ᶠ z in 𝓝 y, ∀ a b, fderiv ℝ φ z (christoffel h z a b) =
      fderiv ℝ (fderiv ℝ φ) z a b + christoffel G (φ z) (fderiv ℝ φ z a) (fderiv ℝ φ z b))
    (u v w : F) :
    fderiv ℝ φ y (curvature h y u v w) =
      curvature G (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  set A := fderiv ℝ φ y with hA
  set B := fderiv ℝ (fderiv ℝ φ) y with hB
  set C := christoffelCLM h with hC
  set C' := christoffelCLM G with hC'
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) y with hT
  have hT3 : ContDiffAt ℝ 2 (fderiv ℝ φ) y := hφ.fderiv_right (by norm_num)
  have hTs : ∀ a b c, T a b c = T b a c := fun a b c =>
    congrArg (fun L : F →L[ℝ] E => L c) ((hT3.isSymmSndFDerivAt (by simp)).eq a b)
  have hBs : ∀ a b, B a b = B b a := fun a b =>
    ((hφ.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq a b
  have hφd : HasFDerivAt φ A y := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hAd : HasFDerivAt (fderiv ℝ φ) B y := (hT3.differentiableAt (by simp)).hasFDerivAt
  have hBd : HasFDerivAt (fderiv ℝ (fderiv ℝ φ)) T y :=
    ((hT3.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hCd : HasFDerivAt C (fderiv ℝ C y) y := (hh.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hC'd : HasFDerivAt C' (fderiv ℝ C' (φ y)) (φ y) :=
    (hG'.differentiableAt_christoffelCLM hy').hasFDerivAt
  have h0 : ∀ a b, A (C y a b) = B a b + C' (φ y) (A a) (A b) := fun a b => by
    simpa [hC, hC'] using hev.self_of_nhds a b
  have key : ∀ r p q, B r (C y p q) + A (fderiv ℝ C y r p q) = T r p q +
      (fderiv ℝ C' (φ y) (A r) (A p) (A q) + C' (φ y) (B r p) (A q) +
        C' (φ y) (A p) (B r q)) := fun r p q => by
    have e1 := hAd.clm_apply ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply
      (hasFDerivAt_const q y))
    have e2 := ((hBd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const q y)).add
      (((hC'd.comp y hφd).clm_apply (hAd.clm_apply (hasFDerivAt_const p y))).clm_apply
        (hAd.clm_apply (hasFDerivAt_const q y)))
    have e := congrArg (fun L : F →L[ℝ] E => L r)
      (e1.unique (e2.congr_of_eventuallyEq (hev.mono fun z hz => by simpa [hC, hC'] using hz p q)))
    simp [← hA] at e
    rw [add_comm] at e
    refine e.trans ?_
    abel
  have k1 := key u v w
  have k2 := key v u w
  have k3 := h0 u (C y v w)
  have k4 := h0 v (C y u w)
  rw [h0 v w, map_add] at k3
  rw [h0 u w, map_add] at k4
  rw [hh.curvature_eq hy, hG'.curvature_eq hy']
  simp only [map_add, map_sub, ← hC, ← hC']
  rw [hBs v u, hTs v u w] at k2
  linear_combination (norm := abel) k1 - k2 + k3 - k4

end Riemannian.Width
