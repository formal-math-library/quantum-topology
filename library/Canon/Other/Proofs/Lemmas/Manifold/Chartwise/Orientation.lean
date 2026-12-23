import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomeomorphPush
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Complex.Circle

/-!
# The suspended pair of circle maps

A real function, small only inside an open set, and two circle maps on that set give a map of the
space to the three-sphere: a fixed collapse of the cube about `(0, -1, -1)` in `ℝ × S¹ × S¹`,
extended by the north pole. It is natural, depends only on the homotopy classes of the data, and
is regular at a point alone over the south pole where the three differentials are independent.
This detects the orientation of a diffeomorphism from circle maps alone.

## Main results

* `pairCollapse`: the map to the sphere.
* `homotopic_pairCollapse`, `pairCollapse_comp`.
* `mdifferentiableAt_pairCollapse`.
-/

noncomputable section

open Module Set Filter Metric
open scoped Manifold Topology ContDiff unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- The point of the cube over which the collapse is the south pole. -/
private def base : ℝ × ℂ × ℂ := (0, -1, -1)

/-- The squared distance from the base point. -/
private def sqDist (q : ℝ × ℂ × ℂ) : ℝ :=
  q.1 ^ 2 + Complex.normSq (q.2.1 + 1) + Complex.normSq (q.2.2 + 1)

/-- The weight of a point: positive inside the ball of radius one half about the base point. -/
private def weight (q : ℝ × ℂ × ℂ) : ℝ := max 0 (1 / 4 - sqDist q)

/-- The collapse before normalisation. -/
private def cubeVector (q : ℝ × ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[weight q * q.1, weight q * q.2.1.im, weight q * q.2.2.im, sqDist q - weight q]

private theorem continuous_cubeVector : Continuous cubeVector := by
  unfold cubeVector weight sqDist
  fun_prop

private theorem cubeVector_ne_zero (q : ℝ × Circle × Circle) :
    cubeVector (q.1, q.2.1, q.2.2) ≠ 0 := by
  intro h
  have e : ∀ i, cubeVector (q.1, q.2.1, q.2.2) i = 0 := fun i ↦ by rw [h]; rfl
  set p : ℝ × ℂ × ℂ := (q.1, q.2.1, q.2.2)
  have h3 : sqDist p - weight p = 0 := by simpa [cubeVector] using e 3
  rcases le_total (1 / 4 - sqDist p) 0 with hle | hle
  · rw [weight, max_eq_left hle] at h3
    linarith
  · have hw : weight p = 1 / 4 - sqDist p := max_eq_right hle
    have hpos : weight p ≠ 0 := by linarith
    have h0 : q.1 = 0 := by simpa [cubeVector, p, hpos] using e 0
    have h1 : (q.2.1 : ℂ).im = 0 := by simpa [cubeVector, p, hpos] using e 1
    have h2 : (q.2.2 : ℂ).im = 0 := by simpa [cubeVector, p, hpos] using e 2
    have ha := Circle.normSq_coe q.2.1
    have hb := Circle.normSq_coe q.2.2
    simp only [sqDist, p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, h0, h1, h2] at h3 hw ha hb
    nlinarith [sq_nonneg ((q.2.1 : ℂ).re + 1), sq_nonneg ((q.2.2 : ℂ).re + 1)]

/-- The north pole of the three-sphere. -/
def collapseInfinity : UnitSphere 3 := ⟨EuclideanSpace.single 3 1, by simp⟩

/-- The south pole of the three-sphere. -/
def collapseCentre : UnitSphere 3 := ⟨EuclideanSpace.single 3 (-1), by simp⟩

/-- The collapse of the complement of the ball of radius one half about `(0, -1, -1)` in
`ℝ × S¹ × S¹` to the north pole. -/
def cubeCollapse : C(ℝ × Circle × Circle, UnitSphere 3) :=
  (unitSphereRetraction _).comp ⟨fun q ↦ ⟨_, cubeVector_ne_zero q⟩,
    (continuous_cubeVector.comp (by fun_prop)).subtype_mk _⟩

private theorem coe_cubeCollapse (q : ℝ × Circle × Circle) :
    (cubeCollapse q : EuclideanSpace ℝ (Fin 4)) =
      ‖cubeVector (q.1, q.2.1, q.2.2)‖⁻¹ • cubeVector (q.1, q.2.1, q.2.2) := rfl

/-- Where the first coordinate is not small the collapse is the north pole. -/
theorem cubeCollapse_eq_infinity {q : ℝ × Circle × Circle} (h : 1 ≤ |q.1|) :
    cubeCollapse q = collapseInfinity := by
  set p : ℝ × ℂ × ℂ := (q.1, q.2.1, q.2.2)
  have hr : 1 ≤ sqDist p := by
    have : 1 ≤ q.1 ^ 2 := by rw [← sq_abs]; nlinarith
    have := Complex.normSq_nonneg ((q.2.1 : ℂ) + 1)
    have := Complex.normSq_nonneg ((q.2.2 : ℂ) + 1)
    simp only [sqDist, p]
    linarith
  have hw : weight p = 0 := max_eq_left (by linarith)
  have hv : cubeVector p = EuclideanSpace.single 3 (sqDist p) := by
    ext i
    fin_cases i <;> simp [cubeVector, hw]
  refine Subtype.ext ?_
  rw [coe_cubeCollapse, hv, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  ext i
  fin_cases i <;> simp [collapseInfinity, show sqDist p ≠ 0 by linarith]

/-- The only point over the south pole is `(0, -1, -1)`. -/
theorem cubeCollapse_eq_centre_iff {q : ℝ × Circle × Circle} :
    cubeCollapse q = collapseCentre ↔ q.1 = 0 ∧ (q.2.1 : ℂ) = -1 ∧ (q.2.2 : ℂ) = -1 := by
  set p : ℝ × ℂ × ℂ := (q.1, q.2.1, q.2.2)
  constructor
  · intro h
    have e : ∀ i, ‖cubeVector p‖⁻¹ * cubeVector p i = collapseCentre.1 i := fun i ↦ by
      rw [← h, coe_cubeCollapse]; rfl
    have h3 := e 3
    simp only [cubeVector, collapseCentre] at h3
    simp at h3
    have hneg : sqDist p < weight p := by
      by_contra hle
      have := mul_nonneg (inv_nonneg.2 (norm_nonneg (cubeVector p))) (sub_nonneg.2 (not_lt.1 hle))
      simp only [cubeVector] at this
      linarith
    have hr : 0 ≤ sqDist p := add_nonneg (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
    have hpos : 0 < weight p := hr.trans_lt hneg
    have hw : weight p = 1 / 4 - sqDist p :=
      max_eq_right (le_of_lt ((lt_max_iff.1 hpos).resolve_left (lt_irrefl 0)))
    have hn : ‖cubeVector p‖ ≠ 0 := norm_ne_zero_iff.2 (cubeVector_ne_zero q)
    have hz : ∀ i, i ≠ 3 → cubeVector p i = 0 := fun i hi ↦ by
      simpa [collapseCentre, hn, hi] using e i
    have h0 : q.1 = 0 := by simpa [cubeVector, hpos.ne', p] using hz 0 (by decide)
    have h1 : (q.2.1 : ℂ).im = 0 := by simpa [cubeVector, hpos.ne', p] using hz 1 (by decide)
    have h2 : (q.2.2 : ℂ).im = 0 := by simpa [cubeVector, hpos.ne', p] using hz 2 (by decide)
    have ha := Circle.normSq_coe q.2.1
    have hb := Circle.normSq_coe q.2.2
    simp only [sqDist, p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, h0, h1, h2] at hneg hw ha hb
    refine ⟨h0, Complex.ext ?_ (by simp [h1]), Complex.ext ?_ (by simp [h2])⟩
    all_goals
      rcases mul_self_eq_one_iff.1 (show (q.2.1 : ℂ).re * (q.2.1 : ℂ).re = 1 by linarith)
        with ha' | ha' <;>
      rcases mul_self_eq_one_iff.1 (show (q.2.2 : ℂ).re * (q.2.2 : ℂ).re = 1 by linarith)
        with hb' | hb' <;>
      simp [ha', hb'] at hneg hw ⊢ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    have hr : sqDist p = 0 := by simp [sqDist, p, h0, h1, h2]
    have hv : cubeVector p = EuclideanSpace.single 3 (-(1 / 4)) := by
      ext i
      fin_cases i <;> simp [cubeVector, weight, hr] <;> simp [p, h0, h1, h2]
    refine Subtype.ext ?_
    rw [coe_cubeCollapse, hv, PiLp.norm_single]
    ext i
    fin_cases i <;> norm_num [collapseCentre]

private theorem continuous_pairCollapse {W : Set M} (hW : IsOpen W) (g : C(M, ℝ))
    (a b : C(W, Circle)) (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W)
    {F : M → UnitSphere 3} (hF : ∀ (x : M) (hx : x ∈ W),
      F x = cubeCollapse (g x, a ⟨x, hx⟩, b ⟨x, hx⟩))
    (hF' : ∀ x ∉ W, F x = collapseInfinity) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ W
  · have hr : ContinuousOn F W := by
      rw [continuousOn_iff_continuous_domRestrict,
        show W.domRestrict F = fun y : W ↦ cubeCollapse (g y, a y, b y) from
          funext fun y ↦ hF y y.2]
      fun_prop
    exact hr.continuousAt (hW.mem_nhds hx)
  · refine (continuousAt_const (y := collapseInfinity)).congr (EventuallyEq.symm ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hx (hg h)] with y hy
    by_cases hyW : y ∈ W
    · rw [hF y hyW, cubeCollapse_eq_infinity]
      exact not_lt.1 fun h ↦ hy (subset_closure (abs_lt.1 h))
    · exact hF' y hyW

open Classical in
/-- The collapse of a small function and two circle maps on an open set, extended by the north
pole. -/
def pairCollapse {W : Set M} (hW : IsOpen W) (g : C(M, ℝ)) (a b : C(W, Circle))
    (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) : C(M, UnitSphere 3) where
  toFun x := if hx : x ∈ W then cubeCollapse (g x, a ⟨x, hx⟩, b ⟨x, hx⟩) else collapseInfinity
  continuous_toFun := continuous_pairCollapse hW g a b hg (fun _ hx ↦ dif_pos hx) fun _ hx ↦
    dif_neg hx

variable {W : Set M} {hW : IsOpen W} {g g' : C(M, ℝ)} {a a' b b' : C(W, Circle)}

/-- On the open set the collapse is that of the three coordinates. -/
theorem pairCollapse_of_mem (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) {x : M} (hx : x ∈ W) :
    pairCollapse hW g a b hg x = cubeCollapse (g x, a ⟨x, hx⟩, b ⟨x, hx⟩) :=
  dif_pos hx

/-- Where the function is not small, in particular off the open set, the collapse is the north
pole. -/
theorem pairCollapse_of_notMem (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) {x : M}
    (hx : x ∉ W ∨ g x ∉ Ioo (-1 : ℝ) 1) : pairCollapse hW g a b hg x = collapseInfinity := by
  by_cases hW' : x ∈ W
  · rw [pairCollapse_of_mem hg hW', cubeCollapse_eq_infinity]
    exact not_lt.1 fun h ↦ hx.elim (fun h' ↦ h' hW') fun h' ↦ h' (abs_lt.1 h)
  · exact dif_neg hW'

/-- The collapse is natural. -/
theorem pairCollapse_comp {M' : Type*} [TopologicalSpace M'] (f : C(M', M)) {W' : Set M'}
    (hW' : IsOpen W') {u v : C(W', Circle)} (hmap : MapsTo f W' W)
    (hu : ∀ y : W', u y = a ⟨f y, hmap y.2⟩) (hv : ∀ y : W', v y = b ⟨f y, hmap y.2⟩)
    (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) (hg' : closure ((g.comp f) ⁻¹' Ioo (-1) 1) ⊆ W') :
    (pairCollapse hW g a b hg).comp f = pairCollapse hW' (g.comp f) u v hg' := by
  refine ContinuousMap.ext fun y ↦ ?_
  by_cases hy : y ∈ W'
  · rw [ContinuousMap.comp_apply, pairCollapse_of_mem hg (hmap hy), pairCollapse_of_mem hg' hy,
      hu ⟨y, hy⟩, hv ⟨y, hy⟩]
    rfl
  · have h : g (f y) ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hy (hg' (subset_closure h))
    rw [ContinuousMap.comp_apply, pairCollapse_of_notMem hg (Or.inr h),
      pairCollapse_of_notMem hg' (Or.inl hy)]

/-- Homotopic data, the function small only inside one closed subset of the open set during the
homotopy, give homotopic collapses. -/
theorem homotopic_pairCollapse (H : C(I × M, ℝ)) (h₀ : ∀ x, H (0, x) = g x)
    (h₁ : ∀ x, H (1, x) = g' x) {K : Set M} (hK : IsClosed K) (hKW : K ⊆ W)
    (hH : ∀ t x, H (t, x) ∈ Ioo (-1 : ℝ) 1 → x ∈ K)
    (ha : a.Homotopic a') (hb : b.Homotopic b')
    (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) (hg' : closure (g' ⁻¹' Ioo (-1) 1) ⊆ W) :
    (pairCollapse hW g a b hg).Homotopic (pairCollapse hW g' a' b' hg') := by
  obtain ⟨α⟩ := ha
  obtain ⟨β⟩ := hb
  let j : C((Prod.snd : I × M → M) ⁻¹' W, I × W) :=
    ⟨fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩), by fun_prop⟩
  have hW' : IsOpen ((Prod.snd : I × M → M) ⁻¹' W) := hW.preimage continuous_snd
  have hH' : closure (H ⁻¹' Ioo (-1) 1) ⊆ (Prod.snd : I × M → M) ⁻¹' W :=
    (closure_minimal (fun q hq ↦ hH q.1 q.2 hq) (hK.preimage continuous_snd)).trans
      (preimage_mono hKW)
  let Ψ := pairCollapse hW' H (α.toContinuousMap.comp j) (β.toContinuousMap.comp j) hH'
  refine ⟨⟨Ψ, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · change Ψ (0, x) = _
    by_cases hx : x ∈ W
    · rw [pairCollapse_of_mem hH' (x := (0, x)) hx, pairCollapse_of_mem hg hx, h₀]
      exact congrArg cubeCollapse (Prod.ext rfl (Prod.ext (α.apply_zero _) (β.apply_zero _)))
    · rw [pairCollapse_of_notMem hg (Or.inl hx),
        pairCollapse_of_notMem hH' (x := (0, x)) (Or.inl hx)]
  · change Ψ (1, x) = _
    by_cases hx : x ∈ W
    · rw [pairCollapse_of_mem hH' (x := (1, x)) hx, pairCollapse_of_mem hg' hx, h₁]
      exact congrArg cubeCollapse (Prod.ext rfl (Prod.ext (α.apply_one _) (β.apply_one _)))
    · rw [pairCollapse_of_notMem hg' (Or.inl hx),
        pairCollapse_of_notMem hH' (x := (1, x)) (Or.inl hx)]

/-- The points over the south pole. -/
theorem pairCollapse_eq_centre_iff (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) {x : M} :
    pairCollapse hW g a b hg x = collapseCentre ↔
      g x = 0 ∧ ∃ hx : x ∈ W, (a ⟨x, hx⟩ : ℂ) = -1 ∧ (b ⟨x, hx⟩ : ℂ) = -1 := by
  by_cases hx : x ∈ W
  · rw [pairCollapse_of_mem hg hx, cubeCollapse_eq_centre_iff]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · rw [pairCollapse_of_notMem hg (Or.inl hx)]
    refine iff_of_false (fun h ↦ ?_) fun ⟨_, hx', _⟩ ↦ hx hx'
    have := congrArg (fun v : UnitSphere 3 ↦ v.1 3) h
    simp [collapseInfinity, collapseCentre] at this
    norm_num at this

private theorem contDiffAt_normalize_cubeVector :
    ContDiffAt ℝ 1 (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base ∧
      ∀ i, fderiv ℝ (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base i 0 = i.1 ∧
        fderiv ℝ (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base i 1 = i.2.1.im ∧
        fderiv ℝ (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base i 2 = i.2.2.im := by
  have hr : ContDiff ℝ 1 sqDist := by
    unfold sqDist
    simp only [Complex.normSq_eq_norm_sq]
    exact ((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp (by fun_prop))).add
      ((contDiff_norm_sq ℝ).comp (by fun_prop))
  have hr0 : sqDist base = 0 := by simp [sqDist, base]
  have hw : ContDiffAt ℝ 1 weight base := by
    refine (contDiffAt_const.sub hr.contDiffAt).congr_of_eventuallyEq
      (f := fun q ↦ 1 / 4 - sqDist q) ?_
    filter_upwards [hr.continuous.continuousAt.eventually_lt continuousAt_const
      (show sqDist base < 1 / 4 by rw [hr0]; norm_num)] with q hq
    exact max_eq_right (by linarith)
  have hw0 : weight base = 1 / 4 := by simp [weight, hr0]
  have hu0 : cubeVector base = EuclideanSpace.single 3 (-(1 / 4)) := by
    ext i
    fin_cases i <;> simp [cubeVector, hr0, hw0] <;> simp [base]
  have hu : ContDiffAt ℝ 1 cubeVector base := by
    rw [contDiffAt_piLp]
    intro i
    fin_cases i <;> simp only [cubeVector] <;> simp <;>
      first
      | exact hw.mul (contDiffAt_fst)
      | exact hw.mul (Complex.imCLM.contDiff.contDiffAt.comp _ (by fun_prop))
      | exact hr.contDiffAt.sub hw
  have hn : ‖cubeVector base‖ = 1 / 4 := by rw [hu0, PiLp.norm_single]; norm_num
  have hinv : ContDiffAt ℝ 1 (fun q ↦ ‖cubeVector q‖⁻¹) base :=
    (hu.norm ℝ (by rw [hu0]; simp)).inv (by rw [hn]; norm_num)
  have hQ : ContDiffAt ℝ 1 (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base := hinv.smul hu
  refine ⟨hQ, ?_⟩
  have key : ∀ (j : Fin 4) (l : ℝ × ℂ × ℂ →L[ℝ] ℝ), l base = 0 →
      (∀ q, cubeVector q j = weight q * l q) → ∀ i,
      fderiv ℝ (fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) base i j = l i := fun j l hl hj i ↦ by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp base
      (hQ.differentiableAt one_ne_zero).hasFDerivAt)
    have h2 := (((hinv.differentiableAt one_ne_zero).mul
      (hw.differentiableAt one_ne_zero)).hasFDerivAt.mul (l.hasFDerivAt (x := base)))
    have he : (EuclideanSpace.proj (𝕜 := ℝ) j ∘ fun q ↦ ‖cubeVector q‖⁻¹ • cubeVector q) =
        fun q ↦ ‖cubeVector q‖⁻¹ * weight q * l q := funext fun q ↦ by
      simp [hj, mul_assoc]
    rw [he] at h1
    have := DFunLike.congr_fun (h1.unique h2) i
    simpa [hl, hn, hw0] using this
  exact fun i ↦
    ⟨key 0 (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)) rfl (fun q ↦ by simp [cubeVector]) i,
    key 1 (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))) (by simp [base]) (fun q ↦ by simp [cubeVector]) i,
    key 2 (Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))) (by simp [base]) (fun q ↦ by simp [cubeVector]) i⟩

/-- Read in the preferred chart a map to a vector space has its differential as derivative. -/
private theorem hasFDerivAt_readInChart {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {f : M → E} {x : M}
    (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) f x) :
    HasFDerivAt (f ∘ (extChartAt (𝓡 m) x).symm) (differential (𝓡 m) 𝓘(ℝ, E) f x)
      (extChartAt (𝓡 m) x x) := by
  have := hf.hasMFDerivAt.2
  rw [show range (𝓡 m) = univ from range_id] at this
  exact hasFDerivWithinAt_univ.1 this

/-- Over the south pole the collapse is regular where the differentials of the function and of the
two circle maps are independent. -/
theorem mdifferentiableAt_pairCollapse [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W) {x : M}
    (hx : pairCollapse hW g a b hg x = collapseCentre)
    (hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x) {A B : M → ℂ}
    (hA : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ W, A y = a ⟨y, hy⟩)
    (hB : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ W, B y = b ⟨y, hy⟩)
    (hAd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) A x) (hBd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) B x)
    (hinj : ∀ v, differential (𝓡 3) 𝓘(ℝ) g x v = 0 →
      (differential (𝓡 3) 𝓘(ℝ, ℂ) A x v).im = 0 →
      (differential (𝓡 3) 𝓘(ℝ, ℂ) B x v).im = 0 → v = 0) :
    MDifferentiableAt (𝓡 3) (𝓡 3) (pairCollapse hW g a b hg) x ∧
      Function.Bijective (differential (𝓡 3) (𝓡 3) (pairCollapse hW g a b hg) x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set Γ := pairCollapse hW g a b hg
  obtain ⟨hgx, hxW, hax, hbx⟩ := (pairCollapse_eq_centre_iff hg).1 hx
  obtain ⟨hQ, hQd⟩ := contDiffAt_normalize_cubeVector
  set Q := fun q : ℝ × ℂ × ℂ ↦ ‖cubeVector q‖⁻¹ • cubeVector q
  set e := extChartAt (𝓡 3) x
  have hex : e.symm (e x) = x := extChartAt_to_inv x
  have hFe : (fun v ↦ (g (e.symm v), A (e.symm v), B (e.symm v))) (e x) = base := by
    simp only [hex, hgx, hA.self_of_nhds hxW, hB.self_of_nhds hxW, hax, hbx]
    rfl
  have hFd : HasFDerivAt (fun v ↦ (g (e.symm v), A (e.symm v), B (e.symm v))) _ (e x) :=
    (hasFDerivAt_readInChart hgd).prodMk
      ((hasFDerivAt_readInChart hAd).prodMk (hasFDerivAt_readInChart hBd))
  -- The collapse, seen in space, in the chart at the point.
  have hcomp : HasFDerivAt (fun v ↦ (Γ (e.symm v) : EuclideanSpace ℝ (Fin 4)))
      ((fderiv ℝ Q base).comp ((differential (𝓡 3) 𝓘(ℝ) g x).prod
        ((differential (𝓡 3) 𝓘(ℝ, ℂ) A x).prod (differential (𝓡 3) 𝓘(ℝ, ℂ) B x)))) (e x) := by
    have h := (hFe ▸ (hQ.differentiableAt one_ne_zero).hasFDerivAt :
      HasFDerivAt Q (fderiv ℝ Q base) _).comp (e x) hFd
    refine h.congr_of_eventuallyEq ?_
    have hs : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
      have := hc.tendsto
      rwa [hex] at this
    filter_upwards [hs.eventually (hW.eventually_mem hxW), hs.eventually hA, hs.eventually hB]
      with v hv ha' hb'
    simp only [Γ, Function.comp_apply, pairCollapse_of_mem hg hv, coe_cubeCollapse, ha' hv, hb' hv,
      Q]
  have hιd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y ↦ (Γ y : EuclideanSpace ℝ (Fin 4))) x := by
    refine (hcomp.differentiableAt.comp_mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ x))).congr_of_eventuallyEq ?_
    filter_upwards [(extChartAt_source_mem_nhds x : e.source ∈ 𝓝 x)] with y hy
    simp only [Function.comp_apply]
    rw [show e.symm (extChartAt (𝓡 3) x y) = y from e.left_inv hy]
  have hΓd : MDifferentiableAt (𝓡 3) (𝓡 3) Γ x := by
    refine mdifferentiableAt_iff_target.2 ⟨Γ.continuous.continuousAt, ?_⟩
    set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
      (ne_zero_of_mem_unit_sphere (-Γ x))).repr
    have hc : ContDiffAt ℝ 1
        (fun v ↦ U (stereoToFun ((-Γ x : UnitSphere 3) : EuclideanSpace ℝ (Fin 4)) v))
        (Γ x : EuclideanSpace ℝ (Fin 4)) := by
      refine U.contDiff.contDiffAt.comp _ (contDiffOn_stereoToFun.contDiffAt ?_)
      refine (isOpen_ne.preimage (innerSL ℝ _).continuous).mem_nhds ?_
      change innerSL ℝ _ _ ≠ 1
      simp
      norm_num
    have h := (hc.differentiableAt one_ne_zero).comp_mdifferentiableAt
      (f := fun y ↦ (Γ y : EuclideanSpace ℝ (Fin 4))) hιd
    exact h
  refine ⟨hΓd, ?_⟩
  have hinj' : ∀ v, differential (𝓡 3) (𝓡 3) Γ x v = 0 → v = 0 := fun v hv ↦ by
    have h1 := mfderiv_comp x
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (3 + 1))) (m := 1)
        (n := 3)).mdifferentiable one_ne_zero (Γ x)) hΓd
    have h2 : differential (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y ↦ (Γ y : EuclideanSpace ℝ (Fin 4))) x v = 0 := by
      change mfderiv _ _ (Subtype.val ∘ Γ) x v = 0
      refine (DFunLike.congr_fun h1 v).trans ?_
      refine Eq.trans ?_ (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 + 1)))
        (Subtype.val : UnitSphere 3 → EuclideanSpace ℝ (Fin (3 + 1))) (Γ x)))
      exact congrArg _ hv
    rw [(hasFDerivAt_readInChart hιd).unique hcomp, ContinuousLinearMap.comp_apply] at h2
    obtain ⟨d0, d1, d2⟩ := hQd ((differential (𝓡 3) 𝓘(ℝ) g x).prod
      ((differential (𝓡 3) 𝓘(ℝ, ℂ) A x).prod (differential (𝓡 3) 𝓘(ℝ, ℂ) B x)) v)
    simp only [Q, h2] at d0 d1 d2
    exact hinj v (by simpa using d0.symm) (by simpa using d1.symm) (by simpa using d2.symm)
  have hI : Function.Injective (differential (𝓡 3) (𝓡 3) Γ x).toLinearMap :=
    (injective_iff_map_eq_zero _).2 hinj'
  exact ⟨hI, LinearMap.injective_iff_surjective.1 hI⟩

/-- A diffeomorphism of closed connected oriented three-manifolds preserves orientation when it
pulls a pair with one regular point over the south pole back, up to homotopy of collapses, as an
orientation-preserving homeomorphism does. -/
theorem isOrientationPreserving_of_homotopic_pairCollapse {M M' : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [PreconnectedSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'} {h : M ≃ₜ M'}
    (hh : IsTopologicallyOrientationPreserving o o' h) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') {W : Set M'}
    {hW : IsOpen W} {g : C(M', ℝ)} {a b : C(W, Circle)}
    {hg : closure (g ⁻¹' Ioo (-1) 1) ⊆ W} {p : M'}
    (hp : pairCollapse hW g a b hg p = collapseCentre)
    (huniq : ∀ y, pairCollapse hW g a b hg y = collapseCentre → y = p)
    (hreg : MDifferentiableAt (𝓡 3) (𝓡 3) (pairCollapse hW g a b hg) p ∧
      Function.Bijective (differential (𝓡 3) (𝓡 3) (pairCollapse hW g a b hg) p))
    (hhom : ((pairCollapse hW g a b hg).comp (h : C(M, M'))).Homotopic
      ((pairCollapse hW g a b hg).comp ⟨Φ, Φ.continuous⟩)) :
    IsOrientationPreserving o o' Φ :=
  isOrientationPreserving_of_homotopic_comp hh Φ (ManifoldOrientation.sphere 3) _
    (fun y hy ↦ huniq y (hy.trans hp)) hreg.1 hreg.2 hhom

end Canon

end
