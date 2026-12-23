/-
The sign of a crossing of a lower and an upper circle on a Heegaard surface is determined by the
crossing.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The sign of a crossing is determined

`Manifold3.IsHeegaardCrossing o H₁ H₂ a b s t ε` asks for a chart which straightens the two
handlebodies and the two circles at the point `a s = b t`. Two such charts differ by a local
diffeomorphism of `ℝ³` at the origin which preserves orientation, keeps the two half spaces and
maps each of the first two coordinate axes into itself. So the two charts give the same sign.

## Main results

* `Manifold3.flat_sign_rigidity_of_eventually`: the rigidity of the sign at a flat crossing, for
  a map which is only known near the origin.
* `Manifold3.eventually_exists_axis_eq`: two injective paths through the same point of an
  embedded circle, both running along the circle, have the same germ of image at that point.
* `Manifold3.IsHeegaardCrossing.sign_eq`: two simple closed curves on a Heegaard surface cross
  with at most one sign at a given point.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Manifold3

/-- If `c * x * h x ≥ 0` for all `x` near `0` and `h` vanishes at `0`, then `c * h' ≥ 0` for the
derivative `h'` of `h` at `0`. -/
theorem mul_deriv_nonneg_of_eventually_mul_nonneg {h : ℝ → ℝ} {h' c : ℝ}
    (hd : HasDerivAt h h' 0) (h0 : h 0 = 0) (hs : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ c * x * h x) :
    0 ≤ c * h' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).const_mul c
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with x hx hsx
  have hx0 : x ≠ 0 := hx
  rw [slope_def_field, h0, sub_zero, sub_zero]
  have : c * (h x / x) = c * x * h x / x ^ 2 := by
    field_simp
  rw [this]
  exact div_nonneg hsx (sq_nonneg x)

/-- **Rigidity of the sign at a flat crossing, local form.** Let `ψ` be a map of `ℝ³` fixing the
origin, differentiable there with positive determinant, such that near the origin the third
coordinate of the image of a point of the third axis has the sign of the point. If near the
origin `ψ` maps the first axis into itself, in the direction `c₁`, and the second axis into
itself, in the direction `c₂`, then `c₁ c₂ ≥ 0`. -/
theorem flat_sign_rigidity_of_eventually
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : DifferentiableAt ℝ ψ 0) (h0 : ψ 0 = 0)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ ψ 0 (EuclideanSpace.single j (1 : ℝ)))
    {c₁ c₂ : ℝ}
    (hx : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ c₁ * x * ψ (EuclideanSpace.single 0 x) 0 ∧
      ψ (EuclideanSpace.single 0 x) 1 = 0 ∧ ψ (EuclideanSpace.single 0 x) 2 = 0)
    (hy : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ c₂ * y * ψ (EuclideanSpace.single 1 y) 1 ∧
      ψ (EuclideanSpace.single 1 y) 0 = 0 ∧ ψ (EuclideanSpace.single 1 y) 2 = 0)
    (hz : ∀ᶠ z : ℝ in 𝓝 0, 0 ≤ z * ψ (EuclideanSpace.single 2 z) 2) :
    0 ≤ c₁ * c₂ := by
  have hs0 : ∀ j : Fin 3, (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun j => by
      ext k
      simp
  -- the derivative of a coordinate of `ψ` along a coordinate axis
  have hcurve : ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => ψ (EuclideanSpace.single j t) i)
      (fderiv ℝ ψ 0 (EuclideanSpace.single j (1 : ℝ)) i) 0 := by
    intro i j
    have hlin : HasDerivAt (fun t : ℝ => (EuclideanSpace.single j t : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h := (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
          (x := 0)).hasDerivAt
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      ext k
      simp
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ 0)
        ((EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
      rw [hs0]
      exact hψ.hasFDerivAt
    have hcomp := hψ'.comp_hasDerivAt (0 : ℝ) hlin
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    exact hproj
  have hzero : ∀ j : Fin 3, ψ (EuclideanSpace.single j (0 : ℝ)) = 0 := fun j => by
    rw [hs0, h0]
  -- the entries of the matrix of the derivative
  have e01 : fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0 :=
    (hcurve 1 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun t ht => ht.2.1))
  have e02 : fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 2 = 0 :=
    (hcurve 2 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (hx.mono fun t ht => ht.2.2))
  have e10 : fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 0 = 0 :=
    (hcurve 0 1).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (hy.mono fun t ht => ht.2.1))
  have e12 : fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 2 = 0 :=
    (hcurve 2 1).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (hy.mono fun t ht => ht.2.2))
  have p00 : 0 ≤ c₁ * fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    mul_deriv_nonneg_of_eventually_mul_nonneg (hcurve 0 0) (by rw [hzero]; rfl)
      (hx.mono fun x hx => hx.1)
  have p11 : 0 ≤ c₂ * fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 1 :=
    mul_deriv_nonneg_of_eventually_mul_nonneg (hcurve 1 1) (by rw [hzero]; rfl)
      (hy.mono fun y hy => hy.1)
  have p22 : 0 ≤ 1 * fderiv ℝ ψ 0 (EuclideanSpace.single 2 (1 : ℝ)) 2 :=
    mul_deriv_nonneg_of_eventually_mul_nonneg (hcurve 2 2) (by rw [hzero]; rfl)
      (hz.mono fun z hz => by simpa using hz)
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, e01, e02, e10, e12] at hdet
  set A := fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 0
  set B := fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 1
  set r := fderiv ℝ ψ 0 (EuclideanSpace.single 2 (1 : ℝ)) 2
  have hABr : 0 < A * B * r := by
    nlinarith [hdet]
  rw [one_mul] at p22
  have hr : 0 < r := by
    rcases p22.lt_or_eq with h | h
    · exact h
    · rw [← h] at hABr
      simp at hABr
  have hAB : 0 < A * B := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith
  by_contra hneg
  have hneg' := not_le.1 hneg
  nlinarith [mul_nonneg p00 p11]

/-- The angle of a path which runs along an embedded circle, measured from a point `s` of the
circle and kept strictly between `-π` and `π`, is continuous. -/
theorem continuous_angle_of_isEmbedding {X : Type*} [TopologicalSpace X] {c : Circle → X}
    (hc : Topology.IsEmbedding c) (s : Circle) {γ : ℝ → X} (hγ : Continuous γ) {T : ℝ → ℝ}
    (hT : ∀ x, |T x| < π) (h : ∀ x, γ x = c (s * Circle.exp (T x))) : Continuous T := by
  have hu : Continuous fun x => s * Circle.exp (T x) := by
    rw [hc.isInducing.continuous_iff]
    exact hγ.congr h
  have hT' : ∀ x, T x = Complex.arg ((s⁻¹ * (s * Circle.exp (T x)) : Circle) : ℂ) := by
    intro x
    rw [inv_mul_cancel_left,
      Circle.arg_exp (by linarith [(abs_lt.1 (hT x)).1]) (abs_lt.1 (hT x)).2.le]
  rw [continuous_iff_continuousAt]
  intro x
  have hx : ContinuousAt
      (fun x => Complex.arg ((s⁻¹ * (s * Circle.exp (T x)) : Circle) : ℂ)) x := by
    have hcoe : Continuous fun x => ((s⁻¹ * (s * Circle.exp (T x)) : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_const.mul hu)
    refine ContinuousAt.comp (g := Complex.arg)
      (f := fun x => ((s⁻¹ * (s * Circle.exp (T x)) : Circle) : ℂ))
      (Complex.continuousAt_arg ?_) hcoe.continuousAt
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Circle.coe_ne_zero _⟩
    rw [← hT' x]
    exact ((abs_lt.1 (hT x)).2).ne
  exact hx.congr (Eventually.of_forall fun y => (hT' y).symm)

/-- Let `γ` and `γ'` be injective paths through the point `c s` of an embedded circle `c`, both
running along the circle: `γ x` is the point of the circle at an angle `θ` from `s`, strictly
between `-π` and `π`, with `κ x θ ≥ 0`, and likewise for `γ'` with a non-zero number `κ'`. Then
every point `γ x` with `x` near `0` is a point `γ' x'` with `κ κ' x x' ≥ 0`. -/
theorem eventually_exists_axis_eq {X : Type*} [TopologicalSpace X] {c : Circle → X}
    (hc : Topology.IsEmbedding c) (s : Circle) {γ γ' : ℝ → X} (hγ : Continuous γ)
    (hγ' : Continuous γ') (hinj : Function.Injective γ) (hinj' : Function.Injective γ')
    (h0 : γ 0 = c s) (h0' : γ' 0 = c s) {κ κ' : ℝ} (hκ' : κ' ≠ 0)
    (h : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ * x * θ ∧ γ x = c (s * Circle.exp θ))
    (h' : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ' * x * θ ∧ γ' x = c (s * Circle.exp θ)) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∃ x' : ℝ, γ' x' = γ x ∧ 0 ≤ κ * κ' * x * x' := by
  choose T hTπ hTs hT using h
  choose T' hTπ' hTs' hT' using h'
  have hTc : Continuous T := continuous_angle_of_isEmbedding hc s hγ hTπ hT
  have hTc' : Continuous T' := continuous_angle_of_isEmbedding hc s hγ' hTπ' hT'
  -- the angle vanishes only at the origin
  have hz : ∀ x, T x = 0 → x = 0 := fun x hx =>
    hinj (by rw [hT x, hx, Circle.exp_zero, mul_one, h0])
  have hz' : ∀ x, T' x = 0 → x = 0 := fun x hx =>
    hinj' (by rw [hT' x, hx, Circle.exp_zero, mul_one, h0'])
  have hT0 : T 0 = 0 := by
    have h1 := hT 0
    rw [h0] at h1
    have h2 : Circle.exp (T 0) = 1 := by
      have h3 := hc.injective h1
      exact mul_eq_left.1 h3.symm
    have h4 := Circle.arg_exp (x := T 0) (by linarith [(abs_lt.1 (hTπ 0)).1])
      (abs_lt.1 (hTπ 0)).2.le
    rw [h2] at h4
    simpa using h4.symm
  -- the angles of `γ'` at `1` and at `-1` have strictly opposite signs
  have hp : 0 < κ' * T' 1 := by
    have h1 : 0 ≤ κ' * T' 1 := by simpa using hTs' 1
    have hne : T' 1 ≠ 0 := fun h => one_ne_zero (hz' 1 h)
    exact lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero hκ' hne))
  have hn : κ' * T' (-1) < 0 := by
    have h1 : 0 ≤ κ' * (-1) * T' (-1) := hTs' (-1)
    have hne : T' (-1) ≠ 0 := fun h => by
      have := hz' (-1) h
      norm_num at this
    have h2 : κ' * T' (-1) ≤ 0 := by linarith
    exact lt_of_le_of_ne h2 (mul_ne_zero hκ' hne)
  have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), T x ∈ uIcc (T' (-1)) (T' 1) := by
    rcases lt_or_gt_of_ne hκ' with hk | hk
    · have h1 : T' 1 < 0 := by nlinarith
      have h2 : 0 < T' (-1) := by nlinarith
      have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), T x ∈ Ioo (T' 1) (T' (-1)) :=
        hTc.continuousAt.eventually_mem (by rw [hT0]; exact Ioo_mem_nhds h1 h2)
      filter_upwards [h3] with x hx
      rw [uIcc_of_ge (by linarith)]
      exact Ioo_subset_Icc_self hx
    · have h1 : 0 < T' 1 := by nlinarith
      have h2 : T' (-1) < 0 := by nlinarith
      have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), T x ∈ Ioo (T' (-1)) (T' 1) :=
        hTc.continuousAt.eventually_mem (by rw [hT0]; exact Ioo_mem_nhds h2 h1)
      filter_upwards [h3] with x hx
      rw [uIcc_of_le (by linarith)]
      exact Ioo_subset_Icc_self hx
  filter_upwards [hmem] with x hx
  obtain ⟨x', -, hx'⟩ := intermediate_value_uIcc hTc'.continuousOn hx
  refine ⟨x', by rw [hT' x', hx', hT x], ?_⟩
  by_cases hθ : T x = 0
  · rw [hz x hθ]
    simp
  · have h1 := hTs x
    have h2 := hTs' x'
    rw [hx'] at h2
    have h3 : 0 ≤ (κ * x * T x) * (κ' * x' * T x) := mul_nonneg h1 h2
    have h4 : 0 < T x ^ 2 := by positivity
    by_contra hneg
    have hneg' := not_le.1 hneg
    nlinarith

/-- **The sign of a crossing is determined.** Let `a` and `b` be simple closed curves on the
Heegaard surface of a Heegaard splitting `(H₁, H₂)` of an oriented manifold `M` modelled on a
vector space. If `a` and `b` cross at the point `a s = b t` with sign `ε` and also with sign
`ε'`, then `ε = ε'`. -/
theorem IsHeegaardCrossing.sign_eq {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M} {H₁ H₂ : Set M} {a b : Circle → M}
    {s t : Circle} {ε ε' : ℤˣ}
    (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) (h' : IsHeegaardCrossing o H₁ H₂ a b s t ε') :
    ε = ε' := by
  obtain ⟨-, ha, hb, -, -, ψ, hψs, hψi, hψo, hψa, hψb, hψ1, hψ2, hψx, hψy⟩ := h
  obtain ⟨-, -, -, -, -, ψ', hψs', hψi', hψo', hψa', hψb', hψ1', hψ2', hψx', hψy'⟩ := h'
  -- the model space is finite-dimensional, hence complete
  have : FiniteDimensional ℝ E := by
    obtain ⟨A, -, -⟩ := hψo' 0
    have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact LinearEquiv.finiteDimensional A
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the second chart is an open embedding
  have hbij' : ∀ x, Function.Bijective (mfderiv (𝓡 3) 𝓘(ℝ, E) ψ' x) := fun x => by
    obtain ⟨A, hA, -⟩ := hψo' x
    have hfun : ⇑(mfderiv (𝓡 3) 𝓘(ℝ, E) ψ' x) = ⇑A := funext fun v => (hA v).symm
    rw [hfun]
    exact A.bijective
  have hopen : IsOpenMap ψ' :=
    Manifold.isOpenMap_of_bijective_mfderiv (hψs'.of_le (by norm_num)) hbij'
  have hemb : Topology.IsOpenEmbedding ψ' :=
    .of_continuous_injective_isOpenMap hψs'.continuous hψi' hopen
  set e := hemb.toOpenPartialHomeomorph ψ' with he
  have hecoe : ⇑e = ψ' := hemb.toOpenPartialHomeomorph_apply ψ'
  have hetarget : e.target = range ψ' := hemb.toOpenPartialHomeomorph_target ψ'
  have hleft : ∀ w, e.symm (ψ' w) = w := fun w => hemb.toOpenPartialHomeomorph_left_inv ψ'
  -- the transition map from the first chart to the second
  set φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => e.symm (ψ v) with hφ
  have h00 : ψ 0 = ψ' 0 := hψa.trans hψa'.symm
  have hφ0 : φ 0 = 0 := by
    rw [hφ]
    simp only
    rw [h00, hleft]
  have hnhds : ψ ⁻¹' (range ψ') ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
    hψs.continuous.continuousAt.preimage_mem_nhds (hemb.isOpen_range.mem_nhds ⟨0, h00.symm⟩)
  have hfact : ∀ v ∈ ψ ⁻¹' (range ψ'), ψ' (φ v) = ψ v := fun v hv =>
    hemb.toOpenPartialHomeomorph_right_inv ψ' hv
  -- the transition map is differentiable at the origin
  have hsymm : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ e.symm (ψ 0) := by
    refine e.contMDiffAt_symm_of_bijective_mfderiv ?_ (by simp) ?_ ?_
    · rw [hetarget]
      exact ⟨0, h00.symm⟩
    · rw [hecoe]
      exact hψs' _
    · rw [hecoe]
      exact hbij' _
  have hφs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ 0 :=
    hsymm.comp (0 : EuclideanSpace ℝ (Fin 3)) (hψs 0)
  have hφmd : MDifferentiableAt (𝓡 3) (𝓡 3) φ 0 := hφs.mdifferentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ 0 := mdifferentiableAt_iff_differentiableAt.1 hφmd
  -- it preserves the orientation of `ℝ³` at the origin
  have hor : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      φ 0 := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ') (o'' := o) ?_ ?_ ?_ hφmd
    · rw [hφ0]
      exact hψo' 0
    · refine (hψo 0).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with v hv
      exact (hfact v hv).symm
    · rw [hφ0]
      exact (hψs' 0).mdifferentiableAt (by simp)
  have hdet := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 hor
  -- the coordinate axes
  have hs0 : ∀ j : Fin 3, (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun j => by
      ext k
      simp
  have hcs : ∀ j : Fin 3,
      Continuous fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) := by
    intro j
    have hsm : (fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3))) =
        fun z : ℝ => z • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
      funext z
      ext k
      simp
    rw [hsm]
    exact continuous_id.smul continuous_const
  have hsi : ∀ j : Fin 3, Function.Injective
      fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) := by
    intro j x y hxy
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hxy
    simpa using this
  have hax : ∀ j : Fin 3, ∀ᶠ z : ℝ in 𝓝 0,
      (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) ∈ ψ ⁻¹' (range ψ') := by
    intro j
    refine (hcs j).continuousAt.preimage_mem_nhds ?_
    rw [hs0]
    exact hnhds
  -- the third axis stays on its side of the plane
  have hz : ∀ᶠ z : ℝ in 𝓝 0, 0 ≤ z * φ (EuclideanSpace.single 2 z) 2 := by
    filter_upwards [hax 2] with z hz
    have hv2 : (EuclideanSpace.single 2 z : EuclideanSpace ℝ (Fin 3)) 2 = z := by simp
    rcases le_total 0 z with h | h
    · refine mul_nonneg h ?_
      rw [← hψ2', hfact _ hz, hψ2, hv2]
      exact h
    · refine mul_nonneg_of_nonpos_of_nonpos h ?_
      rw [← hψ1', hfact _ hz, hψ1, hv2]
      exact h
  -- the first axis is mapped into itself, keeping its direction
  have hx : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ 1 * x * φ (EuclideanSpace.single 0 x) 0 ∧
      φ (EuclideanSpace.single 0 x) 1 = 0 ∧ φ (EuclideanSpace.single 0 x) 2 = 0 := by
    have hev := eventually_exists_axis_eq ha s (γ := fun x : ℝ => ψ (EuclideanSpace.single 0 x))
      (γ' := fun x : ℝ => ψ' (EuclideanSpace.single 0 x)) (κ := 1) (κ' := 1)
      (hψs.continuous.comp (hcs 0)) (hψs'.continuous.comp (hcs 0)) (hψi.comp (hsi 0))
      (hψi'.comp (hsi 0)) (by rw [hs0, hψa]) (by rw [hs0, hψa'])
      one_ne_zero
      (fun x => by
        obtain ⟨θ, h1, h2, h3⟩ := hψx x
        exact ⟨θ, h1, by simpa using h2, by rw [← vec_eq_single_zero]; exact h3⟩)
      (fun x => by
        obtain ⟨θ, h1, h2, h3⟩ := hψx' x
        exact ⟨θ, h1, by simpa using h2, by rw [← vec_eq_single_zero]; exact h3⟩)
    filter_upwards [hev] with x hx
    obtain ⟨x', hx', hsign⟩ := hx
    have hφx : φ (EuclideanSpace.single 0 x) = EuclideanSpace.single 0 x' := by
      rw [hφ]
      simp only at hx' ⊢
      rw [← hx', hleft]
    rw [hφx]
    refine ⟨by simpa using hsign, by simp, by simp⟩
  -- the second axis is mapped into itself, in the direction given by the two signs
  have hy : ∀ᶠ y : ℝ in 𝓝 0,
      0 ≤ (((ε : ℤ) : ℝ) * ((ε' : ℤ) : ℝ)) * y * φ (EuclideanSpace.single 1 y) 1 ∧
      φ (EuclideanSpace.single 1 y) 0 = 0 ∧ φ (EuclideanSpace.single 1 y) 2 = 0 := by
    have hev := eventually_exists_axis_eq hb t (γ := fun y : ℝ => ψ (EuclideanSpace.single 1 y))
      (γ' := fun y : ℝ => ψ' (EuclideanSpace.single 1 y)) (κ := ((ε : ℤ) : ℝ))
      (κ' := ((ε' : ℤ) : ℝ))
      (hψs.continuous.comp (hcs 1)) (hψs'.continuous.comp (hcs 1)) (hψi.comp (hsi 1))
      (hψi'.comp (hsi 1)) (by rw [hs0, hψb]) (by rw [hs0, hψb'])
      (Int.cast_ne_zero.2 (Units.ne_zero ε'))
      (fun y => by
        obtain ⟨θ, h1, h2, h3⟩ := hψy y
        exact ⟨θ, h1, h2, by rw [← vec_eq_single_one]; exact h3⟩)
      (fun y => by
        obtain ⟨θ, h1, h2, h3⟩ := hψy' y
        exact ⟨θ, h1, h2, by rw [← vec_eq_single_one]; exact h3⟩)
    filter_upwards [hev] with y hy
    obtain ⟨y', hy', hsign⟩ := hy
    have hφy : φ (EuclideanSpace.single 1 y) = EuclideanSpace.single 1 y' := by
      rw [hφ]
      simp only at hy' ⊢
      rw [← hy', hleft]
    rw [hφy]
    refine ⟨by simpa using hsign, by simp, by simp⟩
  have hfinal := flat_sign_rigidity_of_eventually hφd hφ0 hdet hx hy hz
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · norm_num at hfinal
  · norm_num at hfinal
  · rfl

end Manifold3
