/-
The linearised equation across a layer.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerGradient
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# The linearised equation across a layer

The pull-back of `*d_A b` to coordinates is the linearised curvature, and the derivative at `A` of
the gradient of a layer in the direction `b` vanishes off the layer and on the loops which `b`
does not see.  So a solution of the linearised equation without component across the layers that
vanishes at one height vanishes at all.

## Main definitions

* `FarTopology.InstantonClosed.Casson.layerLinearCurvature`: the linearised curvature.

## Main results

* `FarTopology.InstantonClosed.Casson.layerLinearCurvature_eq`: it is `*d_A b` against the minors.
* `FarTopology.InstantonClosed.Casson.IsLayer.hasDerivAt_gradient`: the derivative of the gradient.
* `FarTopology.InstantonClosed.Casson.IsLayer.derivAlong_gradient_add_smul`: it is linear.
* `FarTopology.InstantonClosed.Casson.IsLayer.eq_zero_of_linearised`: uniqueness across a layer.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

section Pullback

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The linearisation at `A` of the pulled back curvature in the direction `b`. -/
def layerLinearCurvature (φ : P → M) (A b : Form M) (t v w : P) : ℍ[ℝ] :=
  fderiv ℝ (fun t' => layerPullback e φ b t' w) t v -
    fderiv ℝ (fun t' => layerPullback e φ b t' v) t w +
    (⁅layerPullback e φ A t v, layerPullback e φ b t w⁆ +
      ⁅layerPullback e φ b t v, layerPullback e φ A t w⁆)

variable {e} [FiniteDimensional ℝ P] {φ : P → M} {A b : Form M}

omit [FiniteDimensional ℝ P] in
/-- The pull-back is additive in the form. -/
theorem layerPullback_add (A b : Form M) (t v : P) :
    layerPullback e φ (A + b) t v = layerPullback e φ A t v + layerPullback e φ b t v := by
  simp [layerPullback, smul_add, Finset.sum_add_distrib]

/-- The pulled back curvature along a sum is linear up to the bracket of the added form. -/
theorem layerCurvature_add (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (hA : IsConnection A)
    (hb : IsConnection b) (t v w : P) :
    layerCurvature e φ (A + b) t v w = layerCurvature e φ A t v w +
      (layerLinearCurvature e φ A b t v w +
        ⁅layerPullback e φ b t v, layerPullback e φ b t w⁆) := by
  have hd : ∀ {B : Form M} (u : P), IsConnection B →
      DifferentiableAt ℝ (fun t' => layerPullback e φ B t' u) t := fun u hB =>
    ((contDiff_layerPullback hφ hB u).differentiable (by simp)) t
  simp only [layerCurvature, layerLinearCurvature, layerPullback_add]
  rw [fderiv_fun_add (hd w hA) (hd w hb), fderiv_fun_add (hd v hA) (hd v hb)]
  simp only [add_apply, Ring.lie_def, add_mul, mul_add]
  abel

/-- **The linearised curvature in coordinates**: `*d_A b` against the minors. -/
theorem layerLinearCurvature_eq (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ) (hA : IsConnection A)
    (hb : IsConnection b) (t v w : P) :
    layerLinearCurvature e φ A b t v w =
      ∑ a : Fin 3, layerMinor e φ t v w a • starCovCurl e A b a (φ t) := by
  have hAb : IsConnection (A + b) := hA.add hb
  have h := layerCurvature_add (e := e) hφ hA hb t v w
  rw [layerCurvature_eq hφ hAb, layerCurvature_eq hφ hA, lie_layerPullback] at h
  have h' : ∑ a : Fin 3, layerMinor e φ t v w a • (starCurvature e (A + b) a (φ t) -
      starCurvature e A a (φ t) - ⁅b (a + 1) (φ t), b (a + 2) (φ t)⁆) =
      layerLinearCurvature e φ A b t v w := by
    simp only [smul_sub, Finset.sum_sub_distrib, h]
    abel
  rw [← h']
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [starCurvature_add_sub hA hb]
  simp only [starCovCurl, Ring.lie_def]
  abel

end Pullback

/-- A solution of `β' = -[α, β]` for imaginary `α` keeps its norm, so vanishes if it does at one
time. -/
theorem eq_zero_of_parallel {α β : ℝ → ℍ[ℝ]} {l h c : ℝ} (hα : ∀ σ, (α σ).re = 0)
    (hβ : ∀ σ ∈ Icc l h, HasDerivWithinAt β (-⁅α σ, β σ⁆) (Icc l h) σ) (hc : c ∈ Icc l h)
    (h0c : β c = 0) {σ : ℝ} (hσ : σ ∈ Icc l h) : β σ = 0 := by
  have hd : ∀ r ∈ Icc l h, HasDerivWithinAt (fun r => ⟪β r, β r⟫) 0 (Icc l h) r := fun r hr => by
    refine ((hβ r hr).inner ℝ (hβ r hr)).congr_deriv ?_
    simp [Quaternion.inner_def, Ring.lie_def, hα r]
    ring
  have h0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun r _ => by simp)
    (convex_Icc l h) hc hσ
  simp only [h0c, inner_zero_left, sub_zero, zero_mul, norm_le_zero_iff] at h0
  exact inner_self_eq_zero.1 h0

variable {e} {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A b : Form M}

/-- A form which does not see the loop through a point does not change the holonomy there. -/
theorem layerHolonomy_add_of_eq_zero (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (h : ∀ r, layerPullback e φ b (t.1 + r, t.2) (layerVec 0) = 0) :
    layerHolonomy e φ (A + b) t = layerHolonomy e φ A t := by
  have hc : ∀ (B : Form M) r, alongCurve e B (fun r' => φ (t.1 + r', t.2)) r =
      layerPullback e φ B (t.1 + r, t.2) (layerVec 0) := fun B r =>
    alongCurve_comp hs (HasDerivAt.prodMk ((hasDerivAt_id r).const_add t.1)
      (hasDerivAt_const r t.2))
  have heq : IsTransport e (A + b) (fun r' => φ (t.1 + r', t.2)) =
      IsTransport e A (fun r' => φ (t.1 + r', t.2)) := funext fun u => by
    simp only [IsTransport, hc, layerPullback_add, h, add_zero]
  simp only [layerHolonomy, holonomy]
  generalize IsTransport e (A + b) (fun r' => φ (t.1 + r', t.2)) = Q at heq ⊢
  subst heq
  rfl

/-- Where the Jacobian does not vanish a triple is determined by its values on the coordinate
vectors. -/
theorem eq_zero_of_layerPullback {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hJ : layerJacobian e φ t ≠ 0) (h : ∀ i, layerPullback e φ b t (layerVec i) = 0) (a : Fin 3) :
    b a (φ t) = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left hJ
  calc layerJacobian e φ t • b a (φ t)
      = layerMinor e φ t (layerVec 1) (layerVec 2) a • layerPullback e φ b t (layerVec 0) +
          layerMinor e φ t (layerVec 2) (layerVec 0) a • layerPullback e φ b t (layerVec 1) +
          layerMinor e φ t (layerVec 0) (layerVec 1) a • layerPullback e φ b t (layerVec 2) := by
        simp only [layerJacobian, layerMinor, layerPullback, Fin.sum_univ_three,
          Matrix.det_fin_three, Matrix.of_apply]
        fin_cases a <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
          show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; module)
    _ = 0 := by rw [h, h, h, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {hφ : IsLayer e φ}
  {ν : Form M → Form M} (hν : ∀ B, IsConnection B → IsGradient e (hφ.datum.eval e) B (ν B))
  (hA : IsConnection A) (hb : IsConnection b)
include hν hA hb

/-- The derivative of the gradient vanishes off the layer. -/
theorem IsLayer.derivAlong_gradient_eq_zero {x : M}
    (hx : x ∉ φ '' (univ ×ˢ closedBall 0 (1 / 2))) (a : Fin 3) :
    derivAlong ν 1 A b a x = 0 := by
  have h : (fun r : ℝ => ν (A + r • b) a x) = fun _ => 0 := funext fun r => by
    have hr : IsConnection (A + r • b) := hA.add (hb.smul r)
    exact hφ.gradient_eq_zero hr (hν _ hr) hx a
  simp [derivAlong, h]

/-- **The derivative of the gradient in the layer**: that of the imaginary part of the
holonomy. -/
theorem IsLayer.hasDerivAt_gradient {t : ℝ × EuclideanSpace ℝ (Fin 2)} (ht : ‖t.2‖ < 1)
    (a : Fin 3) {H : ℍ[ℝ]}
    (hH : HasDerivAt (fun r : ℝ => imPart (layerHolonomy e φ (A + r • b) t)) H 0) :
    HasDerivAt (fun r : ℝ => ν (A + r • b) a (φ t))
      ((layerDensity t.2 / layerJacobian e φ t * layerCoeff e φ t (layerVec 0) a) • H) 0 := by
  refine (hH.const_smul (layerDensity t.2 / layerJacobian e φ t *
    layerCoeff e φ t (layerVec 0) a)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have hr : IsConnection (A + r • b) := hA.add (hb.smul r)
  exact hφ.gradient_apply hr (hν _ hr) ht a

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] hν in
/-- The imaginary part of the holonomy is differentiable along a line of connections. -/
theorem IsLayer.exists_hasDerivAt_imPart_layerHolonomy (hφ : IsLayer e φ)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ∃ H, HasDerivAt (fun r : ℝ => imPart (layerHolonomy e φ (A + r • b) t)) H 0 := by
  have hc := (contDiff_imPart.comp ((contDiff_pi.1 (contDiff_loopHolonomy_line e 0
    (q := fun _ : Fin 1 => fun p : ℝ × EuclideanSpace ℝ (Fin 2) => φ (t.1 + p.1, p.2))
    (fun _ => hφ.contMDiff.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (t.1 + p.1, p.2))
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (t.1 + p.1, p.2)).contMDiff) hA hb)) 0)).comp
    (f := fun r : ℝ => (r, t.2)) (by fun_prop)
  refine ⟨_, ((hc.differentiable (by simp)) 0).hasDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)⟩
  have hr : IsConnection (A + r • b) := hA.add (hb.smul r)
  exact congrArg imPart (holonomy_eq_transport e
    (q := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => φ (t.1 + p.1, p.2))
    (hφ.contMDiff.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (t.1 + p.1, p.2)).contMDiff) hr 0 t.2)

/-- The gradient is differentiable along a line of connections, point by point. -/
theorem IsLayer.hasDerivAt_derivAlong_gradient (a : Fin 3) (x : M) :
    HasDerivAt (fun r : ℝ => ν (A + r • b) a x) (derivAlong ν 1 A b a x) 0 := by
  suffices h : DifferentiableAt ℝ (fun r : ℝ => ν (A + r • b) a x) 0 by
    simpa [derivAlong] using h.hasDerivAt
  by_cases hx : x ∈ φ '' (univ ×ˢ closedBall 0 (1 / 2))
  · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hx
    obtain ⟨H, hH⟩ := IsLayer.exists_hasDerivAt_imPart_layerHolonomy hA hb hφ t
    exact (hφ.hasDerivAt_gradient hν hA hb
      ((mem_closedBall_zero_iff.1 ht).trans_lt (by norm_num)) a hH).differentiableAt
  · refine (differentiableAt_const (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)
    have hr : IsConnection (A + r • b) := hA.add (hb.smul r)
    exact hφ.gradient_eq_zero hr (hν _ hr) hx a

/-- The derivative of the gradient is a multiple of the velocity of the loops. -/
theorem IsLayer.exists_derivAlong_gradient
    (hinj : ∀ t t', φ t = φ t' → t.2 = t'.2) (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ∃ X : ℍ[ℝ], (∀ a, derivAlong ν 1 A b a (φ t) = layerCoeff e φ t (layerVec 0) a • X) ∧
      ((∀ r, layerPullback e φ b (t.1 + r, t.2) (layerVec 0) = 0) → X = 0) := by
  by_cases ht : ‖t.2‖ < 1
  · obtain ⟨H, hH⟩ := IsLayer.exists_hasDerivAt_imPart_layerHolonomy hA hb hφ t
    refine ⟨(layerDensity t.2 / layerJacobian e φ t) • H, fun a => ?_, fun hz => ?_⟩
    · rw [derivAlong, iteratedDeriv_one, (hφ.hasDerivAt_gradient hν hA hb ht a hH).deriv,
        smul_smul, mul_comm]
    · have hc : (fun r : ℝ => imPart (layerHolonomy e φ (A + r • b) t)) =
          fun _ => imPart (layerHolonomy e φ A t) := funext fun r => by
        refine congrArg imPart (layerHolonomy_add_of_eq_zero hφ.contMDiff fun r' => ?_)
        simp only [layerPullback, Pi.smul_apply, smul_comm _ r, ← Finset.smul_sum]
        exact (congrArg (r • ·) (hz r')).trans (smul_zero r)
      rw [hH.unique (hc ▸ hasDerivAt_const (0 : ℝ) _), smul_zero]
  · refine ⟨0, fun a => ?_, fun _ => rfl⟩
    rw [smul_zero]
    refine IsLayer.derivAlong_gradient_eq_zero hν hA hb ?_ a
    rintro ⟨t', ⟨-, hy⟩, h⟩
    rw [← hinj t' t h] at ht
    exact ht ((mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num))

/-- **The derivative of the gradient is linear** in the direction. -/
theorem IsLayer.derivAlong_gradient_add_smul {b' : Form M} (hb' : IsConnection b') (r : ℝ)
    (a : Fin 3) (x : M) :
    derivAlong ν 1 A (b + r • b') a x = derivAlong ν 1 A b a x + r • derivAlong ν 1 A b' a x := by
  have hbr : IsConnection (b + r • b') := hb.add (hb'.smul r)
  by_cases hx : x ∈ φ '' (univ ×ˢ closedBall 0 (1 / 2))
  · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hx
    have ht' : ‖t.2‖ < 1 := (mem_closedBall_zero_iff.1 ht).trans_lt (by norm_num)
    have hsh : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (t.1 + p.1, p.2) := by fun_prop
    set q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun p => φ (t.1 + p.1, p.2)
    have hq : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q :=
      fun _ => hφ.contMDiff.comp hsh.contMDiff
    set β : Fin 2 → Form M := ![b, b']
    have hβ : ∀ i, IsConnection (β i) := by
      intro i
      fin_cases i
      exacts [hb, hb']
    set G : (Fin 2 → ℝ) → ℍ[ℝ] := fun c =>
      imPart (loopHolonomy e 0 (fun _ : Fin 1 => q) (A + ∑ i, c i • β i) t.2 0)
    have hG : ContDiff ℝ ∞ G :=
      (contDiff_imPart.comp ((contDiff_pi.1 (contDiff_loopHolonomy_family e 0 hq hA hβ)) 0)).comp
        (f := fun c : Fin 2 → ℝ => (c, t.2)) (by fun_prop)
    set κ := layerDensity t.2 / layerJacobian e φ t * layerCoeff e φ t (layerVec 0) a
    have key : ∀ v : Fin 2 → ℝ, ∀ u : Form M, IsConnection u → ∑ i, v i • β i = u →
        derivAlong ν 1 A u a (φ t) = κ • fderiv ℝ G 0 v := fun v u hu hvu => by
      have hd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h1 : HasDerivAt (fun s : ℝ => G (s • v)) (fderiv ℝ G 0 v) 0 := by
        have h := ((hG.differentiable (by simp)) ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hd
        rwa [zero_smul] at h
      have h2 : (fun s : ℝ => G (s • v)) =
          fun s => imPart (layerHolonomy e φ (A + s • u) t) := funext fun s => by
        have hs : ∑ i, (s • v) i • β i = s • u := by
          simp [← hvu, smul_smul]
        simp only [G, hs]
        exact congrArg imPart (holonomy_eq_transport e (q := q) (hq 0)
          (hA.add (hu.smul s)) 0 t.2).symm
      rw [derivAlong, iteratedDeriv_one, (hφ.hasDerivAt_gradient hν hA hu ht' a (h2 ▸ h1)).deriv]
    rw [key ![1, r] _ hbr (by simp [β]), key ![1, 0] b hb (by simp [β]),
      key ![0, 1] b' hb' (by simp [β]),
      show (![1, r] : Fin 2 → ℝ) = ![1, 0] + r • ![0, 1] by ext i; fin_cases i <;> simp,
      map_add, map_smul, smul_add, smul_comm]
  · rw [IsLayer.derivAlong_gradient_eq_zero hν hA hbr hx,
      IsLayer.derivAlong_gradient_eq_zero hν hA hb hx,
      IsLayer.derivAlong_gradient_eq_zero hν hA hb' hx, smul_zero, add_zero]

/-- **Uniqueness across a layer**: a solution of the linearised equation without component across
the layer which vanishes at one height in `[l, h]` vanishes at every height there. -/
theorem IsLayer.eq_zero_of_linearised (hinj : ∀ t t', φ t = φ t' → t.2 = t'.2)
    (hJ : ∀ t, layerJacobian e φ t ≠ 0) (s : ℝ) {l h c : ℝ} (hc : c ∈ Icc l h)
    (hv : ∀ t, t.2 1 ∈ Icc l h → ∀ᶠ t' in 𝓝 t, layerPullback e φ b t' (layerVec 2) = 0)
    (heq : ∀ t, t.2 1 ∈ Icc l h → ∀ a,
      starCovCurl e A b a (φ t) + s • derivAlong ν 1 A b a (φ t) = 0)
    (hzero : ∀ t, t.2 1 = c → ∀ a, b a (φ t) = 0) {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (ht : t.2 1 ∈ Icc l h) (a : Fin 3) : b a (φ t) = 0 := by
  set z : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun t σ =>
    (t.1, !₂[t.2 0, σ])
  have hz : ∀ t σ, HasDerivAt (z t) (layerVec 2) σ := fun t σ => by
    have hp : ∀ r, z t r = (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        r • EuclideanSpace.single (1 : Fin 2) 1) := fun r => by
      refine Prod.ext rfl ?_
      ext j
      fin_cases j <;> simp [z]
    rw [funext hp]
    exact HasDerivAt.prodMk (hasDerivAt_const σ t.1)
      ((((hasDerivAt_id σ).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
  have hzt : ∀ t, z t (t.2 1) = t := fun t => by
    refine Prod.ext rfl ?_
    ext j
    fin_cases j <;> simp [z]
  have hz1 : ∀ t σ, (z t σ).2 1 = σ := fun t σ => by simp [z]
  -- the equation in coordinates, and the component along a coordinate
  have hcurv : ∀ t, t.2 1 ∈ Icc l h → ∀ v w, layerLinearCurvature e φ A b t v w +
      s • ∑ c, layerMinor e φ t v w c • derivAlong ν 1 A b c (φ t) = 0 := fun t ht v w => by
    rw [layerLinearCurvature_eq hφ.contMDiff hA hb, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [smul_comm, ← smul_add, heq t ht c, smul_zero]
  have hline : ∀ i, (∀ t, t.2 1 ∈ Icc l h →
      layerLinearCurvature e φ A b t (layerVec 2) (layerVec i) = 0) →
      ∀ t, t.2 1 ∈ Icc l h → layerPullback e φ b t (layerVec i) = 0 := fun i hi t ht => by
    have h0 := eq_zero_of_parallel
      (α := fun σ => layerPullback e φ A (z t σ) (layerVec 2))
      (β := fun σ => layerPullback e φ b (z t σ) (layerVec i)) (l := l) (h := h)
      (fun σ => re_layerPullback hA _ _) (fun σ hσ => ?_) hc ?_ ht
    · rwa [hzt] at h0
    · have hd := (((contDiff_layerPullback (e := e) hφ.contMDiff hb (layerVec i)).differentiable
        (by simp)) (z t σ)).hasFDerivAt.comp_hasDerivAt σ (hz t σ)
      have h2 := hi (z t σ) (by rwa [hz1])
      have hv' := hv (z t σ) (by rwa [hz1])
      rw [layerLinearCurvature, Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℍ[ℝ])) hv',
        hv'.self_of_nhds] at h2
      refine (hd.congr_deriv (eq_neg_of_add_eq_zero_left ?_)).hasDerivWithinAt
      simpa [Ring.lie_def] using h2
    · simp [layerPullback, hzero (z t c) (hz1 t c)]
  have hX : ∀ t, ∃ X : ℍ[ℝ], (∀ c, derivAlong ν 1 A b c (φ t) =
      layerCoeff e φ t (layerVec 0) c • X) ∧
      ((∀ r, layerPullback e φ b (t.1 + r, t.2) (layerVec 0) = 0) → X = 0) :=
    fun t => IsLayer.exists_derivAlong_gradient hν hA hb hinj t
  have h0 := hline 0 fun t ht => by
    obtain ⟨X, hX, -⟩ := hX t
    have h1 := hcurv t ht (layerVec 2) (layerVec 0)
    rw [show ∑ c, layerMinor e φ t (layerVec 2) (layerVec 0) c • derivAlong ν 1 A b c (φ t) =
        (0 : ℍ[ℝ]) by
      simp only [hX, smul_smul, ← Finset.sum_smul, Fin.sum_univ_three, layerMinor,
        show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      exact smul_eq_zero.2 (Or.inl (by ring)), smul_zero, add_zero] at h1
    exact h1
  have h1 := hline 1 fun t ht => by
    obtain ⟨X, hX, hX0⟩ := hX t
    have h2 := hcurv t ht (layerVec 2) (layerVec 1)
    simp only [hX, hX0 fun r => h0 _ ht, smul_zero, Finset.sum_const_zero, add_zero] at h2
    exact h2
  refine eq_zero_of_layerPullback (hJ t) (fun i => ?_) a
  fin_cases i
  exacts [h0 t ht, h1 t ht, (hv t ht).self_of_nhds]

end FarTopology.InstantonClosed.Casson

end
