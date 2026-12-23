/-
The foliations of the eigendirections of a hyperbolic matrix on the torus.
-/
import Canon.Surface.MeasuredFoliationPair
import Canon.Lemmas.Topology.TorusLoop
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Linear Anosov maps of the torus are pseudo-Anosov

An integer matrix of determinant `d = ± 1` whose trace `t` has `|t| > 2` for `d = 1` and `t ≠ 0`
for `d = -1` has two real eigenvalues, of absolute values `c > 1` and `c⁻¹`.  In coordinates
along its eigendirections the lifts to the plane give a transverse pair of measured foliations
without singular points, which the map of the matrix stretches by `c`.

## Main results

* `Torus.exists_eigenCoordinates`: the coordinates along the eigendirections.
* `Torus.isPseudoAnosovMap_of_eigenCoordinates`: the pseudo-Anosov map.
-/

open Set Filter Topology Complex

noncomputable section

namespace Torus

/-- The covering of the torus by the plane. -/
def planeCover (z : ℂ) : Circle × Circle :=
  (Circle.exp z.re, Circle.exp z.im)

/-- The linear map of an integer matrix on the plane. -/
def planeAct (A : Matrix (Fin 2) (Fin 2) ℤ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' r z := by apply Complex.ext <;> simp <;> ring

/-- The covering intertwines the linear map of a matrix with its monomial map. -/
theorem planeCover_planeAct (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    planeCover (planeAct A z) = monomialMap A (planeCover z) := by
  simp [planeCover, planeAct, monomialMap_apply, Circle.exp_add, Circle.exp_intCast_mul]

/-- The covering is a local homeomorphism. -/
theorem isLocalHomeomorph_planeCover : IsLocalHomeomorph planeCover :=
  have h : IsLocalHomeomorph fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2) := fun p => by
    obtain ⟨a, ha, ea⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph p.1
    obtain ⟨b, hb, eb⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph p.2
    exact ⟨a.prod b, ⟨ha, hb⟩, funext fun q => Prod.ext (congrFun ea q.1) (congrFun eb q.2)⟩
  h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

/-- The covering reaches every point. -/
theorem surjective_planeCover : Function.Surjective planeCover := fun q => by
  obtain ⟨a, ha⟩ := Circle.exp_surjective q.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective q.2
  exact ⟨⟨a, b⟩, Prod.ext ha hb⟩

/-- Two continuous lifts of one map differ locally by a translation. -/
theorem eventually_eq_add_of_planeCover {X : Type*} [TopologicalSpace X] {x : X} (u v : X → ℂ)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (h : ∀ᶠ w in 𝓝 x, planeCover (u w) = planeCover (v w)) :
    ∀ᶠ w in 𝓝 x, v w = u w + (v x - u x) := by
  have key : ∀ f : ℂ →L[ℝ] ℝ, (∀ᶠ w in 𝓝 x, Circle.exp (f (u w)) = Circle.exp (f (v w))) →
      ∀ᶠ w in 𝓝 x, f (v w) - f (u w) = f (v x) - f (u x) := fun f hf => by
    have hc : ContinuousAt (fun w => f (v w) - f (u w)) x :=
      (f.continuous.continuousAt.comp hv).sub (f.continuous.continuousAt.comp hu)
    filter_upwards [hf, hc.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with w hw hb
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hw
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hf.self_of_nhds
    rw [Real.dist_eq, hm, hk] at hb
    have h1 : |((k : ℝ) - m)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      calc |((k : ℝ) - m) * (2 * Real.pi)| = _ := by congr 1; ring
        _ < _ := hb
    have h2 : |k - m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    obtain rfl : k = m := by
      have := abs_lt.1 h2
      omega
    linarith
  filter_upwards [key Complex.reCLM (h.mono fun w hw => congrArg Prod.fst hw),
    key Complex.imCLM (h.mono fun w hw => congrArg Prod.snd hw)] with w h1 h2
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
  apply Complex.ext <;> simp <;> linarith

/-- Coordinates along the eigendirections of a hyperbolic matrix. -/
theorem exists_eigenCoordinates {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A.det = 1 ∧ 2 < |A.trace| ∨ A.det = -1 ∧ A.trace ≠ 0) :
    ∃ (L : ℂ ≃ₜ ℂ) (c : ℝ) (σ τ : ℤˣ), (∀ a b, L (a + b) = L a + L b) ∧ 1 < c ∧
      ∀ z, L (planeAct A z) =
        ⟨(σ : ℤ) * c * (L z).re, (τ : ℤ) * c⁻¹ * (L z).im⟩ := by
  obtain ⟨d, hd, hdu, hhyp⟩ : ∃ d : ℤˣ, A.det = d ∧ ((d : ℤ) = 1 ∨ (d : ℤ) = -1) ∧
      ((d : ℤ) = 1 ∧ 2 < |A.trace| ∨ (d : ℤ) = -1 ∧ A.trace ≠ 0) := by
    rcases hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, h1, .inl rfl, .inl ⟨rfl, h2⟩⟩
    · exact ⟨-1, h1, .inr rfl, .inr ⟨rfl, h2⟩⟩
  have hc0 : A 1 0 ≠ 0 := fun h => by
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
    rw [Matrix.trace_fin_two] at hhyp
    rcases hhyp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hd
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rw [a, b] at h2 <;> norm_num at h2
    · rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 hd with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rw [a, b] at h2 <;> norm_num at h2
  set t : ℝ := (A.trace : ℝ)
  set D : ℝ := t ^ 2 - 4 * ((d : ℤ) : ℝ)
  have hdsq : ((d : ℤ) : ℝ) * ((d : ℤ) : ℝ) = 1 := by
    rcases hdu with h | h <;> simp [h]
  have htD : |t| + Real.sqrt D > 2 ∧ 0 < D := by
    rcases hhyp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht : (2 : ℝ) < |t| := by
        simp only [t, ← Int.cast_abs]
        exact_mod_cast h2
      refine ⟨by linarith [Real.sqrt_nonneg D], ?_⟩
      simp only [D, h1, Int.cast_one]
      nlinarith [sq_abs t, ht]
    · have ht : (1 : ℝ) ≤ |t| := by
        simp only [t, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h2
      have hD : D = t ^ 2 + 4 := by simp [D, h1]
      have h2D : 2 < Real.sqrt D := by
        rw [hD, Real.lt_sqrt (by norm_num)]
        nlinarith [sq_abs t]
      exact ⟨by linarith [abs_nonneg t], hD ▸ by positivity⟩
  have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt htD.2.le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * |t| = t := by
    rcases le_total 0 t with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  have hσsq : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  set c : ℝ := (|t| + Real.sqrt D) / 2
  have hc : 1 < c := by
    simp only [c]
    linarith [htD.1]
  -- the two eigenvalues
  set l : ℝ := ((σ : ℤ) : ℝ) * c
  set m : ℝ := (((d * σ : ℤˣ) : ℤ) : ℝ) * c⁻¹
  have hl : l ^ 2 - t * l + ((d : ℤ) : ℝ) = 0 := by
    have : c ^ 2 - |t| * c + ((d : ℤ) : ℝ) = 0 := by
      simp only [c]
      linear_combination (1 / 4 : ℝ) * hsD + (-1 / 4 : ℝ) * sq_abs t
    simp only [l]
    linear_combination this + (c ^ 2) * hσsq - (c * |t|) * hσsq +
      (((σ : ℤ) : ℝ) * c) * hσ
  have hlm : l * m = ((d : ℤ) : ℝ) := by
    simp only [l, m, Units.val_mul, Int.cast_mul]
    field_simp
    linear_combination hσsq
  have hl0 : l ≠ 0 := fun h => by
    rw [h, zero_mul] at hlm
    rw [← hlm] at hdsq
    norm_num at hdsq
  have hm : m ^ 2 - t * m + ((d : ℤ) : ℝ) = 0 := by
    refine (mul_eq_zero.1 (?_ : l ^ 2 * (m ^ 2 - t * m + ((d : ℤ) : ℝ)) = 0)).resolve_left
      (pow_ne_zero 2 hl0)
    linear_combination (l * m + ((d : ℤ) : ℝ) - t * l) * hlm + ((d : ℤ) : ℝ) * hl
  have hne : l ≠ m := fun h => by
    rw [← h] at hlm
    have : (c ^ 2 : ℝ) = ((d : ℤ) : ℝ) := by
      rw [← hlm]
      simp only [l]
      linear_combination -(c ^ 2) * hσsq
    have h1 : ((d : ℤ) : ℝ) ≤ 1 := by rcases hdu with h | h <;> simp [h]
    nlinarith
  have htt : t = (A 0 0 : ℝ) + (A 1 1 : ℝ) := by
    simp [t, Matrix.trace_fin_two]
  have hdd : (A 0 0 : ℝ) * A 1 1 - (A 0 1 : ℝ) * A 1 0 = ((d : ℤ) : ℝ) := by
    rw [← hd, Matrix.det_fin_two]
    push_cast
    ring
  have hc0' : (A 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc0
  -- the two eigenforms
  let L₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨A 1 0 * z.re + (l - A 0 0) * z.im, A 1 0 * z.re + (m - A 0 0) * z.im⟩
      map_add' := fun z w => by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r z => by apply Complex.ext <;> simp <;> ring }
  have hinj : Function.Injective L₀ := by
    refine (injective_iff_map_eq_zero L₀).2 fun z hz => ?_
    have h1 : (A 1 0 : ℝ) * z.re + (l - A 0 0) * z.im = 0 := congrArg Complex.re hz
    have h2 : (A 1 0 : ℝ) * z.re + (m - A 0 0) * z.im = 0 := congrArg Complex.im hz
    have h3 : (l - m) * z.im = 0 := by linear_combination h1 - h2
    have him : z.im = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    rw [him, mul_zero, add_zero] at h1
    exact Complex.ext ((mul_eq_zero.1 h1).resolve_left hc0') him
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L₀
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  refine ⟨L.toHomeomorph, c, σ, d * σ, fun a b => map_add L a b, hc, fun z => ?_⟩
  show L₀ (planeAct A z) = _
  apply Complex.ext
  · show (A 1 0 : ℝ) * (A 0 0 * z.re + A 0 1 * z.im) +
        (l - A 0 0) * (A 1 0 * z.re + A 1 1 * z.im) =
      l * (A 1 0 * z.re + (l - A 0 0) * z.im)
    linear_combination (-z.im) * hl + z.im * (-hdd) + (-(l * z.im)) * htt
  · show (A 1 0 : ℝ) * (A 0 0 * z.re + A 0 1 * z.im) +
        (m - A 0 0) * (A 1 0 * z.re + A 1 1 * z.im) =
      m * (A 1 0 * z.re + (m - A 0 0) * z.im)
    linear_combination (-z.im) * hm + z.im * (-hdd) + (-(m * z.im)) * htt

/-- A homeomorphism of a closed surface covered by a matrix in coordinates along its
eigendirections is pseudo-Anosov. -/
theorem isPseudoAnosovMap_of_eigenCoordinates {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [T2Space Sbar] {ι : S → Sbar} {g : ℕ}
    (hS : Surface.IsPuncturedSurface ι g 0) (e : S ≃ₜ Circle × Circle) {ψ : S ≃ₜ S}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {L : ℂ ≃ₜ ℂ} {c : ℝ} {σ τ : ℤˣ}
    (hL : ∀ a b, L (a + b) = L a + L b) (hc : 1 < c)
    (hA : ∀ z, L (planeAct A z) = ⟨(σ : ℤ) * c * (L z).re, (τ : ℤ) * c⁻¹ * (L z).im⟩)
    (hψ : ∀ w, e (ψ w) = monomialMap A (e w)) : Surface.IsPseudoAnosovMap ι ψ := by
  let charts : Set (OpenPartialHomeomorph S ℂ) :=
    {u | ∀ w ∈ u.source, planeCover (L.symm (u w)) = e w}
  have hlift : ∀ u ∈ charts, ∀ x ∈ u.source, ContinuousAt (fun w => L.symm (u w)) x :=
    fun u _ x hx => L.symm.continuous.continuousAt.comp (u.continuousAt hx)
  let F : Surface.TransverseMeasuredFoliations ι :=
    { t2Space := inferInstance
      isOpenEmbedding := hS.2.1
      finite_punctures := hS.2.2.1
      singular := ∅
      charts := charts
      finite_singular := finite_empty
      disjoint_singular := fun _ _ => disjoint_empty _
      exists_chart := fun x _ => by
        obtain ⟨y, hy⟩ := surjective_planeCover (e x)
        obtain ⟨H, hyH, hH⟩ := isLocalHomeomorph_planeCover y
        refine ⟨e.toOpenPartialHomeomorph.trans (H.symm.trans L.toOpenPartialHomeomorph),
          fun w hw => ?_, ?_⟩
        · have hwt : e w ∈ H.target := by simpa using hw
          show planeCover (L.symm (L (H.symm (e w)))) = e w
          rw [L.symm_apply_apply, hH, H.right_inv hwt]
        · have : e x ∈ H.target := by
            rw [← hy, hH]
            exact H.map_source hyH
          simpa using this
      compatible := fun u hu u' hu' x hx => by
        refine ⟨1, L (L.symm (u' x) - L.symm (u x)), ?_⟩
        have hp : ∀ᶠ w in 𝓝 x, planeCover (L.symm (u w)) = planeCover (L.symm (u' w)) := by
          filter_upwards [u.open_source.mem_nhds hx.1, u'.open_source.mem_nhds hx.2] with w h1 h2
          rw [hu w h1, hu' w h2]
        filter_upwards [eventually_eq_add_of_planeCover _ _ (hlift u hu x hx.1)
          (hlift u' hu' x hx.2) hp] with w hw
        have := congrArg L hw
        rw [hL, L.apply_symm_apply, L.apply_symm_apply] at this
        simpa using this
      prongs := fun q hq => by
        rw [(ncard_eq_zero hS.2.2.1).1 hS.2.2.2] at hq
        simp at hq }
  refine ⟨⟨g, 0, hS⟩, c, F, hc, image_empty _, fun u hu u' hu' x hx hx' => ?_⟩
  let n : ℂ := L (L.symm (u' (ψ x)) - planeAct A (L.symm (u x)))
  refine ⟨σ, τ, n.re, n.im, ?_⟩
  have hp : ∀ᶠ w in 𝓝 x, planeCover (planeAct A (L.symm (u w))) =
      planeCover (L.symm (u' (ψ w))) := by
    filter_upwards [u.open_source.mem_nhds hx,
      ψ.continuous.continuousAt.eventually (u'.open_source.mem_nhds hx')] with w h1 h2
    rw [planeCover_planeAct, hu w h1, hu' _ h2, hψ]
  filter_upwards [eventually_eq_add_of_planeCover _ _
    ((planeAct A).continuous_of_finiteDimensional.continuousAt.comp (hlift u hu x hx))
    ((hlift u' hu' _ hx').comp ψ.continuous.continuousAt) hp] with w hw
  have := congrArg L hw
  simp only [Function.comp_apply, L.apply_symm_apply, hL, hA] at this
  rw [this]
  simp [n]

end Torus

end
