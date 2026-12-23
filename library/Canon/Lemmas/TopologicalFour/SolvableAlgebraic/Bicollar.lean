/-
A bicollar of a regular level surface that is the linear one in the tube of its boundary knot.
-/
import Canon.Lemmas.Knot.TubeAngleNormal
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.AvoidingSpan
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# A bicollar that is linear in a tube

Let `G` be a compact piece of a regular level of a circle-valued map `ψ` that is twice the angle
of a tube near a knot, meeting the unit solid torus in the ray of angle `θ`.  Moving the points of
`G` along the gradient of `ψ`, and near the knot along the straight line in the disc coordinate
orthogonal to the ray, gives a bicollar of `G` with a short piece of the opposite ray added,
which is linear in the disc coordinate near the knot.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_injOn_nhds`: a family of maps that starts as the
  identity and moves transversely to a level set is injective on it for short times.
* `TopologicalFour.SolvableAlgebraic.exists_bicollar`: the bicollar.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter AddCircle Knot

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- A map `f` of `E × ℝ` to `E` with `f (y, 0) = y` whose time derivative at `(x, 0)` is not in
the kernel of the differential of a function `ℓ` is injective, near `(x, 0)`, on the level set
of `ℓ` through `x`. -/
theorem exists_injOn_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E × ℝ → E} {A : E × ℝ →L[ℝ] E} {x : E} {ℓ : E → ℝ}
    {D : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f A (x, 0)) (hA : ∀ h, A (h, 0) = h)
    (hℓ : HasStrictFDerivAt ℓ D x) (hD : D (A (0, 1)) ≠ 0) :
    ∃ u ∈ 𝓝 (x, (0 : ℝ)), InjOn f (u ∩ {q | ℓ q.1 = ℓ x}) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set B : E × ℝ →L[ℝ] E × ℝ := A.prod (D.comp (ContinuousLinearMap.fst ℝ E ℝ)) with hB
  have hA' : ∀ h r, A (h, r) = h + r • A (0, 1) := by
    intro h r
    rw [show ((h, r) : E × ℝ) = (h, 0) + r • ((0 : E), (1 : ℝ)) by simp, map_add, map_smul, hA]
  have hinj : Function.Injective (B : E × ℝ →ₗ[ℝ] E × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, r⟩ h0
    have h1 : A (h, r) = 0 := congrArg Prod.fst h0
    have h2 : D h = 0 := congrArg Prod.snd h0
    rw [hA'] at h1
    have h3 : r * D (A (0, 1)) = 0 := by
      have := congrArg D h1
      rwa [map_add, map_smul, map_zero, h2, zero_add, smul_eq_mul] at this
    have hr : r = 0 := (mul_eq_zero.1 h3).resolve_right hD
    simp only [hr, zero_smul, add_zero] at h1
    simp [h1, hr]
  set e : (E × ℝ) ≃L[ℝ] E × ℝ :=
    (LinearEquiv.ofInjectiveEndo (B : E × ℝ →ₗ[ℝ] E × ℝ) hinj).toContinuousLinearEquiv
  have he : (e : E × ℝ →L[ℝ] E × ℝ) = B := by
    ext q <;> rfl
  have hΦ : HasStrictFDerivAt (fun q : E × ℝ => (f q, ℓ q.1)) (e : E × ℝ →L[ℝ] E × ℝ) (x, 0) := by
    rw [he]
    exact hf.prodMk (hℓ.comp (x, (0 : ℝ)) hasStrictFDerivAt_fst)
  refine ⟨(hΦ.toOpenPartialHomeomorph _).source,
    (hΦ.toOpenPartialHomeomorph _).open_source.mem_nhds hΦ.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq hpq => (hΦ.toOpenPartialHomeomorph _).injOn hp.1 hq.1 ?_⟩
  rw [hΦ.toOpenPartialHomeomorph_coe]
  exact Prod.ext hpq (hp.2.trans hq.2.symm)

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

open Classical in
/-- The point moved by `s • a` in the disc coordinate of a tube, and the point itself outside the
tube. -/
def discShift (T : Tube K) (a : ℂ) (q : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if h : q.1 ∈ range (T 0) then T.setDisc 0 (⟨q.1, h⟩, T.discCoord 0 ⟨q.1, h⟩ + q.2 * a) else q.1

/-- The shift in coordinates. -/
theorem discShift_apply (T : Tube K) (a : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) :
    discShift T a (T 0 (t, w), s) = T 0 (t, w + s * a) := by
  have hr : T 0 (t, w) ∈ range (T 0) := mem_range_self _
  rw [discShift, dif_pos hr]
  show T.setDisc 0 (T.rangeMap 0 (t, w), T.discCoord 0 (T.rangeMap 0 (t, w)) + s * a) = _
  rw [Tube.setDisc_rangeMap, Tube.discCoord_rangeMap]

/-- The shift by time zero is the identity. -/
theorem discShift_zero (T : Tube K) (a : ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    discShift T a (y, 0) = y := by
  rw [discShift]
  split_ifs with h
  · simp [Tube.setDisc_discCoord]
  · rfl

/-- The shift is smooth on the tube. -/
theorem contDiffAt_discShift (T : Tube K) (a : ℂ) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ range (T 0)) (s : ℝ) : ContDiffAt ℝ ∞ (discShift T a) (y, s) := by
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨g, -, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self 0) p) (T.mfderiv_self_bijective 0 p)
  have hg' : ContDiffAt ℝ ∞ g (T 0 p) := contMDiffAt_iff_contDiffAt.1 hg
  have hcast : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := Complex.ofRealCLM.contDiff
  have hgs : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => g q.1) (T 0 p, s) :=
    hg'.comp (T 0 p, s) contDiffAt_fst
  have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      T 0 ((g q.1).1, (g q.1).2 + q.2 * a)) (T 0 p, s) :=
    (T.contDiff_apply 0).contDiffAt.comp (T 0 p, s) (hgs.fst.prodMk
      (hgs.snd.add (((hcast.contDiffAt).comp _ contDiffAt_snd).mul contDiffAt_const)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hfg] with q hq
  conv_lhs => rw [show q = (T 0 (g q.1), q.2) from Prod.ext hq.symm rfl]
  exact discShift_apply T a _ _ _

/-- **A bicollar linear near the knot.**  A compact piece `G` of a regular level of a smooth
circle-valued map that is twice the angle of the tube up to sign, meeting the unit solid torus in
the ray of angle `θ`, has a bicollar on `G` together with the opposite ray up to radius `1/8`,
linear in the disc coordinate up to radius `1/4`. -/
theorem exists_bicollar (T : Tube K) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ (range (K 0))ᶜ)
    (hψT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)))
    {c : AddCircle (4 * Real.pi)} (hc : IsRegularValueOn ψ (range (K 0))ᶜ c) {θ : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : IsCompact G)
    (hGsub : G ⊆ range (K 0) ∪ {x | ψ x = c})
    (hray : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      (T 0 (t, w) ∈ G ↔ ∃ u : ℝ, 0 ≤ u ∧ w = u * Complex.exp (θ * Complex.I))) :
    ∃ (ε : ℝ) (f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)), 0 < ε ∧
      Continuous f ∧ (∀ y, f (y, 0) = y) ∧
      InjOn f ((G ∪ (fun q : ℝ × ℝ => T 0 (q.1, q.2 * Complex.exp (θ * Complex.I))) ''
        (univ ×ˢ Icc (-1 / 8 : ℝ) 0)) ×ˢ Icc (-ε) ε) ∧
      ∀ t u s : ℝ, |u| ≤ 1 / 4 → f (T 0 (t, u * Complex.exp (θ * Complex.I)), s) =
        T 0 (t, (u + s * Complex.I) * Complex.exp (θ * Complex.I)) := by
  classical
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnu : ∀ u : ℝ, ‖(u : ℂ) * e‖ = |u| := fun u => by
    rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set a : ℂ := Complex.I * e with ha
  have hKc : IsClosed (range (K 0)) := by
    rw [← carrier_component K 0]
    exact (K.component 0).isClosed_carrier
  -- the differential of `ψ`
  choose! U hUo hxU ℓ hℓ hℓψ using hψ
  set D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y => fderiv ℝ (ℓ y) y with hD
  have hDsm : ∀ x ∈ (range (K 0))ᶜ, ContDiffAt ℝ ∞ D x := by
    intro x hx
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (ℓ x)) (U x) :=
      (hℓ x hx).fderiv_of_isOpen (hUo x hx) (by simp)
    refine (h1.contDiffAt ((hUo x hx).mem_nhds (hxU x hx))).congr_of_eventuallyEq ?_
    filter_upwards [(hUo x hx).mem_nhds (hxU x hx), hKc.isOpen_compl.mem_nhds hx] with y hy hy'
    exact AddCircle.fderiv_eq_of_lifts (hUo y hy') (hxU y hy') (hℓ y hy') (hℓψ y hy') (hUo x hx)
      hy (hℓ x hx) (hℓψ x hx)
  -- the cut-off and the moving map
  set χ : ℂ → ℝ := fun w => Real.smoothTransition ((1 / 4 - ‖w‖ ^ 2) * (16 / 3)) with hχdef
  have hχsm : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const)
  set ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    if y ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) then χ (T.discCoordE 0 y) else 0 with hρdef
  have hCc : IsClosed (T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))) :=
    (T.isCompact_image_prod 0 (isCompact_closedBall _ _)).isClosed
  have hρT : ∀ t w, ρ (T 0 (t, w)) = χ w := by
    intro t w
    by_cases hw : ‖w‖ ≤ 1 / 2
    · rw [hρdef]
      beta_reduce
      rw [if_pos ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩, T.discCoordE_apply]
    · have hnot : T 0 (t, w) ∉ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) := by
        rintro ⟨⟨t', w'⟩, ⟨-, hw'⟩, h⟩
        rw [(T.injective h).2.1] at hw'
        exact hw (mem_closedBall_zero_iff.1 hw')
      rw [hρdef]
      beta_reduce
      rw [if_neg hnot, hχdef]
      exact (Real.smoothTransition.zero_of_nonpos (by nlinarith [not_le.1 hw])).symm
  have hρsm : ∀ x, ContDiffAt ℝ ∞ ρ x := by
    intro x
    by_cases hx : x ∈ range (T 0)
    · have h1 : ContDiffAt ℝ ∞ (fun y => χ (T.discCoordE 0 y)) x :=
        hχsm.contDiffAt.comp x ((T.contDiffOn_discCoordE 0).contDiffAt
          ((T.isOpen_range 0).mem_nhds hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(T.isOpen_range 0).mem_nhds hx] with y hy
      obtain ⟨⟨t, w⟩, rfl⟩ := hy
      rw [hρT, T.discCoordE_apply]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
      exact if_neg hy
  have hρ1 : ∀ t w, ‖w‖ ≤ 1 / 4 → ρ (T 0 (t, w)) = 1 := fun t w hw => by
    rw [hρT]
    exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
  set grad : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (D y) with hgrad
  set f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    (1 - ρ q.1) • (q.1 + (q.2 * σ) • grad q.1) + ρ q.1 • discShift T a q with hfdef
  have hf0 : ∀ y, f (y, 0) = y := fun y => by
    simp [hfdef, discShift_zero, ← add_smul]
  -- near the knot the map is the shift
  have hfT : ∀ t w, ‖w‖ ≤ 1 / 4 → ∀ s : ℝ, f (T 0 (t, w), s) = T 0 (t, w + s * a) := by
    intro t w hw s
    simp [hfdef, hρ1 t w hw, discShift_apply]
  -- smoothness
  have hfsm : ∀ q, ContDiffAt ℝ ∞ f q := by
    rintro ⟨y, s⟩
    by_cases hy : y ∈ range (K 0)
    · obtain ⟨t, rfl⟩ := hy
      have hr : K 0 t ∈ range (T 0) := ⟨(t, 0), T.core 0 t⟩
      refine (contDiffAt_discShift T a hr s).congr_of_eventuallyEq ?_
      have hn : T 0 '' (univ ×ˢ ball (0 : ℂ) (1 / 4)) ∈ 𝓝 (K 0 t) :=
        (T.isOpen_image_prod 0 isOpen_ball).mem_nhds
          ⟨(t, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, T.core 0 t⟩
      filter_upwards [continuousAt_fst.preimage_mem_nhds hn] with q hq
      obtain ⟨⟨t', w⟩, ⟨-, hw⟩, hq⟩ := hq
      obtain ⟨q₁, q₂⟩ := q
      obtain rfl : T 0 (t', w) = q₁ := hq
      rw [hfT t' w (mem_ball_zero_iff.1 hw).le, discShift_apply]
    · have hρq : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => ρ q.1) (y, s) :=
        (hρsm y).comp (y, s) contDiffAt_fst
      have hG : ContDiffAt ℝ ∞ grad y :=
        (InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
          (hDsm y hy)
      have hGq : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => grad q.1) (y, s) :=
        ContDiffAt.comp (g := grad) (f := Prod.fst) (y, s) hG contDiffAt_fst
      have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
          (1 - ρ q.1) • (q.1 + (q.2 * σ) • grad q.1)) (y, s) :=
        (contDiffAt_const.sub hρq).smul (contDiffAt_fst.add
          ((contDiffAt_snd.mul contDiffAt_const).smul hGq))
      by_cases hy' : y ∈ range (T 0)
      · exact h1.add (hρq.smul (contDiffAt_discShift T a hy' s))
      · refine h1.congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.preimage_mem_nhds
          (hCc.isOpen_compl.mem_nhds fun h => hy' (image_subset_range _ _ h))] with q hq
        have hq0 : ρ q.1 = 0 := if_neg hq
        simp [hfdef, hq0]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q => (hfsm q).continuousAt
  set N := (fun q : ℝ × ℝ => T 0 (q.1, q.2 * e)) '' (univ ×ˢ Icc (-1 / 8 : ℝ) 0) with hN
  have hNc : IsCompact N := by
    have h : IsCompact ((fun u : ℝ => (u : ℂ) * e) '' Icc (-1 / 8 : ℝ) 0) :=
      isCompact_Icc.image (by fun_prop)
    convert T.isCompact_image_prod 0 h using 1
    ext x
    simp [hN, mem_image, and_assoc]
  -- local injectivity
  have hloc : ∀ x ∈ G ∪ N, ∃ u ∈ 𝓝 (x, (0 : ℝ)), InjOn f (u ∩ (G ∪ N) ×ˢ univ) := by
    intro x hx
    by_cases hxT : x ∈ T 0 '' (univ ×ˢ ball (0 : ℂ) (1 / 4))
    · refine ⟨(T 0 '' (univ ×ˢ ball (0 : ℂ) (1 / 4))) ×ˢ Ioo (-1 : ℝ) 1,
        prod_mem_nhds ((T.isOpen_image_prod 0 isOpen_ball).mem_nhds hxT)
          (Ioo_mem_nhds (by norm_num) (by norm_num)), ?_⟩
      have key : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 4 → T 0 (t, w) ∈ G ∪ N → ∃ u : ℝ, w = u * e := by
        rintro t w hw (h | h)
        · obtain ⟨u, -, hu⟩ := (hray t w (by linarith)).1 h
          exact ⟨u, hu⟩
        · obtain ⟨⟨t', u⟩, -, h'⟩ := h
          exact ⟨u, ((T.injective h').2.1).symm⟩
      rintro ⟨_, s⟩ ⟨⟨⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, -⟩, hG₁, -⟩ ⟨_, s'⟩
        ⟨⟨⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩, -⟩, hG₂, -⟩ h
      rw [mem_ball_zero_iff] at hw hw'
      obtain ⟨u, rfl⟩ := key t w hw hG₁
      obtain ⟨u', rfl⟩ := key t' w' hw' hG₂
      rw [hfT t _ hw.le, hfT t' _ hw'.le] at h
      obtain ⟨-, hww, hk⟩ := T.injective h
      have h2 : ((u : ℂ) + s * Complex.I) = u' + s' * Complex.I := by
        refine mul_right_cancel₀ he0 ?_
        rw [ha] at hww
        linear_combination hww
      obtain rfl : u = u' := by simpa using congrArg Complex.re h2
      obtain rfl : s = s' := by simpa using congrArg Complex.im h2
      exact Prod.ext (T.apply_eq_iff.2 ⟨rfl, rfl, hk⟩) rfl
    · have hxN : x ∉ N := by
        rintro ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
        exact hxT ⟨(t, u * e), ⟨mem_univ _, by
          rw [mem_ball_zero_iff, hnu, abs_of_nonpos hu.2]
          linarith [hu.1]⟩, rfl⟩
      have hxG : x ∈ G := hx.resolve_right hxN
      have hxK : x ∉ range (K 0) := by
        rintro ⟨t, rfl⟩
        exact hxT ⟨(t, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, T.core 0 t⟩
      have hψx : ψ x = c := (hGsub hxG).resolve_left hxK
      have hℓ' : HasStrictFDerivAt (ℓ x) (D x) x :=
        ((hℓ x hxK).contDiffAt ((hUo x hxK).mem_nhds (hxU x hxK))).hasStrictFDerivAt (by simp)
      have hD0 : D x ≠ 0 := hc x hxK hψx (U x) (ℓ x) (hUo x hxK) (hxU x hxK) (hℓ x hxK) (hℓψ x hxK)
      have hf' : HasStrictFDerivAt f (fderiv ℝ f (x, 0)) (x, 0) :=
        (hfsm (x, 0)).hasStrictFDerivAt (by simp)
      have hA : ∀ h, fderiv ℝ f (x, 0) (h, 0) = h := by
        intro h
        have h1 : HasFDerivAt (fun y => f (y, 0))
            ((fderiv ℝ f (x, 0)).comp (ContinuousLinearMap.inl ℝ _ ℝ)) x :=
          HasFDerivAt.comp (g := f) (f := fun y => (y, (0 : ℝ))) x hf'.hasFDerivAt
            (hasFDerivAt_prodMk_left x (0 : ℝ))
        have h2 : HasFDerivAt (fun y => f (y, 0)) (ContinuousLinearMap.id ℝ _) x := by
          simp only [hf0]
          exact hasFDerivAt_id x
        exact congrFun (congrArg DFunLike.coe (h1.unique h2)) h
      -- the speed is transverse
      have hgradx : D x (grad x) = ‖D x‖ ^ 2 := by
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := D x)]
        show inner ℝ (grad x) (grad x) = _
        rw [real_inner_self_eq_norm_sq, hgrad, LinearIsometryEquiv.norm_map]
      have hpos : 0 < ‖D x‖ ^ 2 := by positivity
      have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
      have hD1 : D x (fderiv ℝ f (x, 0) (0, 1)) ≠ 0 := by
        have h1 : HasDerivAt (fun s => f (x, s)) (fderiv ℝ f (x, 0) (0, 1)) 0 :=
          hf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))
        by_cases hxC : x ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))
        · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hxC
          rw [mem_closedBall_zero_iff] at hw
          obtain ⟨u, hu0, rfl⟩ := (hray t w (by linarith)).1 hxG
          have hw0 : (u : ℂ) * e ≠ 0 := fun h => hxK ⟨t, by rw [h, T.core]⟩
          have hu : u ≠ 0 := fun h => hw0 (by simp [h])
          set W := fderiv ℝ (T 0) (t, u * e) (0, a)
          have h2 : HasDerivAt (fun s : ℝ => T 0 (t, u * e + s * a)) W 0 := by
            have h3 : HasDerivAt (fun s : ℝ => ((t, u * e + s * a) : ℝ × ℂ)) (0, a) 0 :=
              (hasDerivAt_const 0 t).prodMk (by
                simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a).const_add
                  ((u : ℂ) * e))
            exact (((T.contDiff_apply 0).differentiable (by simp)) _).hasFDerivAt
              |>.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
          set r := ρ (T 0 (t, u * e)) with hr
          set g := grad (T 0 (t, u * e)) with hg
          have h4 : HasDerivAt (fun s => f (T 0 (t, u * e), s))
              ((1 - r) • ((σ : ℝ) • g) + r • W) 0 := by
            have h5 : HasDerivAt (fun s : ℝ => T 0 (t, u * e) + (s * σ) • g) ((σ : ℝ) • g) 0 := by
              simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (σ : ℝ)).smul_const g).const_add
                (T 0 (t, u * e))
            refine ((h5.const_smul (1 - r)).add (h2.const_smul r)).congr_of_eventuallyEq ?_
            exact Eventually.of_forall fun s => by simp [hfdef, discShift_apply, r, g]
          rw [h1.unique h4]
          have hW : D (T 0 (t, u * e)) W = 2 * σ / u := by
            rw [hD, T.fderiv_lift_of_angleMap hψT hw0 (by
              rw [hnu, abs_of_nonneg hu0] at hw ⊢
              linarith)
              (hUo _ hxK) (hxU _ hxK) (hℓ _ hxK) (hℓψ _ hxK), T.fderiv_discCoordE_apply]
            show 2 * (σ : ℝ) * (Complex.I * e / (u * e)).im = _
            rw [mul_div_mul_right _ _ he0, Complex.div_ofReal_im, Complex.I_im]
            ring
          rw [map_add, map_smul, map_smul, map_smul, hgradx, hW, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
          intro h0
          have h6 : (1 - r) * ‖D (T 0 (t, u * e))‖ ^ 2 + r * (2 / u) = 0 := by
            have := congrArg ((σ : ℝ) * ·) h0
            simp only [mul_add, mul_zero] at this
            rw [← this]
            linear_combination (-((1 - r) * ‖D (T 0 (t, u * e))‖ ^ 2) - r * (2 / u)) * hσ2
          have hr01 : 0 ≤ r ∧ r ≤ 1 := by
            rw [hr, hρT]
            exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have hu2 : 0 < 2 / u := div_pos two_pos (lt_of_le_of_ne hu0 (Ne.symm hu))
          nlinarith [mul_nonneg (sub_nonneg.2 hr01.2) hpos.le, mul_nonneg hr01.1 hu2.le]
        · have hρ0 : ρ x = 0 := if_neg hxC
          have h4 : HasDerivAt (fun s => f (x, s)) ((σ : ℝ) • grad x) 0 := by
            have h5 : HasDerivAt (fun s : ℝ => x + (s * σ) • grad x) ((σ : ℝ) • grad x) 0 := by
              simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (σ : ℝ)).smul_const
                (grad x)).const_add x
            exact h5.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [hfdef, hρ0])
          rw [h1.unique h4, map_smul, hgradx, smul_eq_mul]
          exact mul_ne_zero (fun h => by simp [h] at hσ2) hpos.ne'
      obtain ⟨v, hv, hinj⟩ := exists_injOn_nhds hf' hA hℓ' hD1
      -- near `x` the set lies in the level
      have hev : ∀ᶠ y in 𝓝 x, y ∈ G ∪ N → ℓ x y = ℓ x x := by
        filter_upwards [(hUo x hxK).mem_nhds (hxU x hxK), hNc.isClosed.isOpen_compl.mem_nhds hxN,
          hKc.isOpen_compl.mem_nhds hxK,
          ((hℓ x hxK).continuousOn.continuousAt ((hUo x hxK).mem_nhds (hxU x hxK))).eventually
            (ball_mem_nhds (ℓ x x) (abs_pos.2 (show 4 * Real.pi ≠ 0 by positivity)))]
          with y hyU hyN hyK hyd hy
        refine AddCircle.eq_of_coe_eq_of_abs_sub_lt (p := 4 * Real.pi) ?_
          (by rwa [Real.dist_eq] at hyd)
        rw [hℓψ x hxK y hyU, hℓψ x hxK x (hxU x hxK), hψx]
        exact (hGsub (hy.resolve_right hyN)).resolve_left hyK
      refine ⟨v ∩ Prod.fst ⁻¹' {y | y ∈ G ∪ N → ℓ x y = ℓ x x},
        inter_mem hv (continuousAt_fst.preimage_mem_nhds hev), hinj.mono ?_⟩
      exact fun q hq => ⟨hq.1.1, hq.1.2 hq.2.1⟩
  -- a uniform time
  set X := (G ∪ N) ×ˢ (univ : Set ℝ) with hX
  have hinj0 : InjOn (fun q : X => f q.1) {q : X | q.1.2 = 0} := by
    intro p hp q hq h
    refine Subtype.ext (Prod.ext ?_ (hp.trans hq.symm))
    have : f (p.1.1, 0) = f (q.1.1, 0) := by
      convert h using 2 <;> exact Prod.ext rfl (Eq.symm ‹_›)
    rwa [hf0, hf0] at this
  have hsc : IsCompact {q : X | q.1.2 = 0} := by
    rw [Subtype.isCompact_iff]
    convert (hG.union hNc).prod (isCompact_singleton (x := (0 : ℝ))) using 1
    ext ⟨y, s⟩
    simp [hX]
    tauto
  obtain ⟨t, ht, hti⟩ := hinj0.exists_mem_nhdsSet hsc
    (fun q _ => (hfc.comp continuous_subtype_val).continuousAt) (by
      rintro ⟨⟨x, s⟩, hq⟩ (rfl : s = 0)
      obtain ⟨u, hu, hinj⟩ := hloc x hq.1
      exact ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt.preimage_mem_nhds hu,
        fun p hp q' hq' h => Subtype.ext (hinj ⟨hp, p.2⟩ ⟨hq', q'.2⟩ h)⟩)
  obtain ⟨O, hO, hsO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨A, B, hA, hB, hGA, h0B, hAB⟩ := generalized_tube_lemma (hG.union hNc)
    (isCompact_singleton (x := (0 : ℝ))) hO' (fun q hq => by
      obtain ⟨hq1, hq2⟩ := hq
      exact hsO (show (⟨q, hq1, mem_univ _⟩ : X) ∈ {q : X | q.1.2 = 0} from hq2))
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB 0 (h0B rfl)
  refine ⟨ε / 2, f, by positivity, hfc, hf0, fun p hp q hq h => ?_, fun t u s hu => ?_⟩
  · have hmem : ∀ r ∈ (G ∪ N) ×ˢ Icc (-(ε / 2)) (ε / 2), r ∈ O' := fun r hr =>
      hAB ⟨hGA hr.1, hεB (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
                             constructor <;> linarith [hr.2.1, hr.2.2])⟩
    exact congrArg Subtype.val (@hti ⟨p, hp.1, mem_univ _⟩ (hOt (hmem p hp)) ⟨q, hq.1, mem_univ _⟩
      (hOt (hmem q hq)) h)
  · rw [hfT t _ (by rw [hnu]; exact hu) s, ha]
    congr 2
    ring

end TopologicalFour.SolvableAlgebraic
