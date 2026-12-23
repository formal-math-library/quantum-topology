import Canon.Lemmas.Manifold3.CliffordTurnedKnot
import Canon.Lemmas.Manifold3.TrefoilDiagram.PushPoint

/-!
# The standard circles are no diagram of the trefoil

The trefoil `Manifold3.TrefoilDiagram.knot` crosses the Clifford torus in two points and has a
diagram of genus one on sheared circles. Its arc in the lower solid torus turns by more than a full
angle in the second complex coordinate, so it bounds no disc with an arc of the torus that misses
the standard lower circle: the standard circles, which meet in one point, are no diagram of it.

## Main results

* `Supplements.TrefoilStandardCircles.sub_eq_arg_sub`: along an arc that is pushed off the
  surface an angle that cannot pass `π` on the surface changes as the principal argument does.
* `Supplements.TrefoilStandardCircles.not_isKnotDiagram`: the standard lower circle is compatible
  with the trefoil for no upper circle and no basepoints.
-/

open Real Metric Set Topology Knot Manifold3

namespace Supplements.TrefoilStandardCircles

/-- Let `D` be an embedded disc in the handlebody `H`, off the curves `C`, that meets the other
handlebody `H'` along the upper half of its boundary circle, and let `κ` run in the disc from a
point of `H'` to a point of `H'`. If `p` is a continuous complex function without zeros on `H` that
avoids the negative real axis on the surface off the curves, then the angle `θ` of `p` along `κ`
changes as the principal argument of `p` does. -/
theorem sub_eq_arg_sub {M : Type*} [TopologicalSpace M] {H H' C : Set M} {p : M → ℂ}
    (hp : ContinuousOn p H) (hp0 : ∀ x ∈ H, p x ≠ 0)
    (hsurf : ∀ x ∈ (H ∩ H') \ C, p x ∈ Complex.slitPlane)
    {D : closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D) (hDH : range D ⊆ H \ C)
    (hDH' : ∀ x : closedBall (0 : ℂ) 1, D x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    {κ : ℝ → M} {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hκ : Continuous κ) (hθ : Continuous θ)
    (hmem : ∀ t ∈ Icc a b, κ t ∈ range D) (ha : κ a ∈ H') (hb : κ b ∈ H')
    (hr : ∀ t, ∃ r : ℝ, 0 < r ∧ p (κ t) = r * Complex.exp (θ t * Complex.I)) :
    θ b - θ a = (p (κ b)).arg - (p (κ a)).arg := by
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := hconv.contractibleSpace ⟨0, h0⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hconv.locallyPathConnectedSpace
  -- a logarithm of `p` on the disc
  have hH : ∀ x, D x ∈ H := fun x => (hDH (mem_range_self x)).1
  let G : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun x => p (D x), hp.comp_continuous hD.continuous hH⟩
  have hG0 : ∀ x, G x ∈ ({0}ᶜ : Set ℂ) := fun x => hp0 _ (hH x)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts G
    (a₀ := ⟨0, h0⟩) (e₀ := Complex.log (G ⟨0, h0⟩)) (Complex.exp_log (hG0 _)) hG0
  have hexp : ∀ x, Complex.exp (L x) = G x := fun x => congrFun hL x
  -- the curve in the disc
  choose! g hg using hmem
  have hgc : ContinuousOn g (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, hD.continuous_iff]
    exact (hκ.comp continuous_subtype_val).congr fun t => (hg t.1 t.2).symm
  -- along it the logarithm has the imaginary part `θ`, up to a constant
  have e1 : (L (g a)).im - θ a = (L (g b)).im - θ b := by
    have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * π) : AddSubgroup ℝ) : Set ℝ) :=
      isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples (2 * π))
    refine isPreconnected_Icc.constant_of_mapsTo (f := fun t => (L (g t)).im - θ t) hT
      ((Complex.continuous_im.comp L.continuous).comp_continuousOn hgc |>.sub hθ.continuousOn)
      (fun t ht => ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    obtain ⟨r, hr0, hr⟩ := hr t
    have h1 : Complex.exp (L (g t)) = Complex.exp (log r + θ t * Complex.I) := by
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, exp_log hr0, ← hr, ← hg t ht]
      rfl
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    change n • (2 * π) = (L (g t)).im - θ t
    rw [zsmul_eq_mul, h2]
    ring
  -- along the upper half of the boundary circle it is the principal angle, up to a constant
  let c : ℝ → closedBall (0 : ℂ) 1 := fun t => ⟨Complex.exp (t * Complex.I), by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩
  have hcc : Continuous c := (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _
  have hslit : ∀ t ∈ Icc 0 π, G (c t) ∈ Complex.slitPlane := fun t ht =>
    hsurf _ ⟨⟨hH _, (hDH' _).2 ⟨Complex.norm_exp_ofReal_mul_I t, by
      rw [show ((c t : closedBall (0 : ℂ) 1) : ℂ).im = sin t from Complex.exp_ofReal_mul_I_im t]
      exact sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2⟩⟩, (hDH (mem_range_self _)).2⟩
  have e2 : ∀ x, D x ∈ H' → (L x).im - (G x).arg = (L (c 0)).im - (G (c 0)).arg := fun x hx => by
    obtain ⟨h1, h2⟩ := (hDH' x).1 hx
    have h3 : c (x : ℂ).arg = x := Subtype.ext (by
      have := Complex.norm_mul_exp_arg_mul_I (x : ℂ)
      rwa [h1, Complex.ofReal_one, one_mul] at this)
    have h4 := Complex.arg_nonneg_iff.2 h2
    rw [← h3]
    exact (im_sub_arg_eq_of_mem_slitPlane L.continuous hexp hcc h4 fun t ht =>
      hslit t ⟨ht.1, ht.2.trans (Complex.arg_le_pi _)⟩).symm
  have e3 := e2 (g a) (by rwa [hg a (left_mem_Icc.2 hab)])
  have e4 := e2 (g b) (by rwa [hg b (right_mem_Icc.2 hab)])
  rw [← hg a (left_mem_Icc.2 hab), ← hg b (right_mem_Icc.2 hab)]
  change _ = (G (g b)).arg - (G (g a)).arg
  linarith

/-- A point of the Clifford torus whose second complex coordinate is not positive is on the standard
lower circle `u ↦ (u, -1) / √2`. -/
theorem mem_circleSet {α : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)
    (h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 ≤ 0) (h3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0) :
    x ∈ circleSet α := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hn := norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 x.2] at hn
  rw [h3] at hn hx
  have h4 : (x : EuclideanSpace ℝ (Fin 4)) 2 = -1 / √2 := by
    rw [eq_div_iff hs.ne']
    nlinarith
  have hu : ‖(⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 0, √2 * (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ)‖
      = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  let u : Circle := ⟨_, mem_sphere_zero_iff_norm.2 hu⟩
  refine Manifold3.mem_circleSet.2 ⟨0, u, Subtype.ext ((hα 0 u).trans ?_)⟩
  rw [euclidean_four_ext_iff]
  simp only [Matrix.cons_val]
  exact ⟨mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ hs.ne', h4.symm, h3.symm⟩

/-- **The standard lower circle is compatible with no diagram of the trefoil**: the arc of the knot
in the lower solid torus turns by `12 π / 5` in the second complex coordinate. -/
theorem not_isKnotDiagram {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    {w z : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    ¬ IsKnotDiagram 1 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β w z TrefoilDiagram.knot := by
  intro h
  obtain ⟨D, hD, -, hDH', -, hcov⟩ := h.lower_arcs
  have hπ := pi_gt_three
  have hmem : ∀ t ∈ Icc (-(2 * π / 5)) (2 * π / 5), cos (2 * π / 5) ≤ cos t := fun t ht => by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) (abs_le.2 ht)
  have hup : ∀ t, cos t = cos (2 * π / 5) → TrefoilDiagram.knot 0 t ∈
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
    fun t ht => by
      rw [TrefoilDiagram.knot_eq_pushPoint, ht, sub_self, zero_div]
      exact TrefoilDiagram.pushPoint_mem_upper t le_rfl (by norm_num)
  have key := sub_eq_arg_sub
    (p := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ))
    (κ := TrefoilDiagram.knot 0) (θ := fun t => 3 * t) (a := -(2 * π / 5)) (b := 2 * π / 5)
    ?_ ?_ ?_ (hD 0).1 (hD 0).2 (hDH' 0) (by linarith) (TrefoilDiagram.knot.contMDiff 0).continuous
    (by fun_prop) (fun t ht => ?_) (hup _ (cos_neg _)) (hup _ rfl) fun t => ?_
  · linarith [Complex.neg_pi_lt_arg (⟨(TrefoilDiagram.knot 0 (-(2 * π / 5))).1 2,
        (TrefoilDiagram.knot 0 (-(2 * π / 5))).1 3⟩ : ℂ),
      Complex.arg_le_pi (⟨(TrefoilDiagram.knot 0 (2 * π / 5)).1 2,
        (TrefoilDiagram.knot 0 (2 * π / 5)).1 3⟩ : ℂ)]
  · have h : ∀ y : EuclideanSpace ℝ (Fin 4), (⟨y 2, y 3⟩ : ℂ) = y 2 + y 3 * Complex.I := fun y => by
      apply Complex.ext <;> simp
    simp only [h]
    exact Continuous.continuousOn (by fun_prop)
  · intro x hx h0
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re h0
    have h3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im h0
    have hn := norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 x.2] at hn
    rw [mem_ofPred_eq, h2, h3] at hx
    rw [h2, h3] at hn
    linarith
  · rintro x ⟨⟨h1, h2⟩, hC⟩
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    exact hC (mem_circleSet hα (le_antisymm h1 h2) hcon.1 hcon.2)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨mem_iUnion.2 ⟨0, mem_range_self t⟩, by
      rw [TrefoilDiagram.knot_eq_pushPoint]
      exact TrefoilDiagram.pushPoint_mem_lower t (by linarith [hmem t ht])
        (by linarith [cos_le_one t, neg_one_le_cos (2 * π / 5)])⟩)
    rwa [Subsingleton.elim i 0] at hi
  · refine ⟨sin (TrefoilDiagram.knotAngle t), ?_, ?_⟩
    · rw [← TrefoilDiagram.pushAngle_one]
      exact TrefoilDiagram.sin_pushAngle_pos ⟨zero_le_one, le_rfl⟩ t
    · apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rfl
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        rfl

end Supplements.TrefoilStandardCircles
