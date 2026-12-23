import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo
import Canon.Other.Proofs.Lemmas.Topology.SphereHeight

/-!
# A leaf with at most one puncture

In coordinates in which it is linear, resp. a sum of two signed squares, a Morse height on the
unit sphere has the simple sides that two disjoint leaves need; at most two punctures then leave
one of the leaves with at most one.

## Main statements

* `Canon.BridgeSphere.exists_leaf`
* `Canon.BridgeSphere.encard_punctures_le`: a sphere sum has at most two punctures.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Simple sides from coordinates -/

section Model

variable {h : Sphere2 → ℝ} {x : Sphere2} {e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)} {r : ℝ}
  {Q : ℝ × ℝ → ℝ}

/-- Where the height in coordinates keeps its sign along rays from the centre, the sides above
reach the centre, and the level is reached where the model's zeros are. -/
lemma exists_nhds_of_model (hx : x ∈ e.source) (he : e x = 0) (hr : 0 < r)
    (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, h (e.symm p) = h x + Q p)
    (hscale : ∀ p, 0 < Q p → ∀ t ∈ Ioc (0 : ℝ) 1, 0 < Q (t • p))
    (hlevel : ∀ p, Q p = 0 → p ≠ 0 → p ∈ closure {q | 0 < Q q})
    (hxc : x ∈ closure {y | h x < h y}) :
    ∃ N ∈ 𝓝 x, (∀ y ∈ N, h y = h x → y ∈ closure (N ∩ {y | h x < h y})) ∧
      ∀ y ∈ N, h x < h y → x ∈ closure (Sphere2.upper h (h x) y) := by
  have hsub : ball (0 : ℝ × ℝ) r ⊆ e.target := ball_subset_closedBall.trans hball
  have hx0 : e.symm 0 = x := by rw [← he, e.left_inv hx]
  have hN : IsOpen (e.symm '' ball (0 : ℝ × ℝ) r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball hsub
  have hxN : x ∈ e.symm '' ball (0 : ℝ × ℝ) r := ⟨0, mem_ball_self hr, hx0⟩
  have hval : ∀ p ∈ ball (0 : ℝ × ℝ) r, h (e.symm p) = h x + Q p := fun p hp =>
    hQ p (ball_subset_closedBall hp)
  refine ⟨_, hN.mem_nhds hxN, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ hlev
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [hx0]
      exact mem_closure_iff.2 fun o ho hxo => by
        obtain ⟨z, ⟨hzo, hzN⟩, hz⟩ := mem_closure_iff.1 hxc _ (ho.inter hN) ⟨hxo, hxN⟩
        exact ⟨z, hzo, hzN, hz⟩
    have hQp : Q p = 0 := by linarith [hval p hp]
    refine closure_mono ?_ ((e.continuousAt_symm (hsub hp)).continuousWithinAt.mem_closure_image
      (show p ∈ closure (ball (0 : ℝ × ℝ) r ∩ {q | 0 < Q q}) from
        isOpen_ball.inter_closure ⟨hp, hlevel p hQp hp0⟩))
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    show h x < h (e.symm q)
    linarith [hval q hq, show 0 < Q q from hq']
  · rintro _ ⟨p, hp, rfl⟩ hlt
    have hQp : 0 < Q p := by linarith [hval p hp]
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ ball (0 : ℝ × ℝ) r := fun t ht => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans_lt (mem_ball_zero_iff.1 hp)
    have hc : ContinuousOn (fun t : ℝ => e.symm (t • p)) (Icc 0 1) :=
      e.continuousOn_symm.comp (by fun_prop) fun t ht => hsub (hin t ht)
    have hseg : (fun t : ℝ => e.symm (t • p)) '' Ioc 0 1 ⊆ Sphere2.upper h (h x) (e.symm p) := by
      refine (isPreconnected_Ioc.image _ (hc.mono Ioc_subset_Icc_self)).subset_connectedComponentIn
        ⟨1, right_mem_Ioc.2 one_pos, by simp⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      show h x < h (e.symm (t • p))
      linarith [hval _ (hin t (Ioc_subset_Icc_self ht)), hscale p hQp t ht]
    refine closure_mono hseg ?_
    have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by simp [closure_Ioc zero_ne_one]
    simpa [hx0] using ((hc 0 (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self
      ).mem_closure_image h0

/-- Where the model is somewhere positive near the centre, the height exceeds its value at the
centre arbitrarily near it. -/
lemma mem_closure_of_model (hx : x ∈ e.source) (he : e x = 0)
    (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, h (e.symm p) = h x + Q p) (hr : 0 < r)
    (hpos : (0 : ℝ × ℝ) ∈ closure {q | 0 < Q q}) : x ∈ closure {y | h x < h y} := by
  have hx0 : e.symm 0 = x := by rw [← he, e.left_inv hx]
  rw [← hx0]
  refine closure_mono ?_ ((e.continuousAt_symm (hball (mem_closedBall_self hr.le))
    ).continuousWithinAt.mem_closure_image (show (0 : ℝ × ℝ) ∈
      closure (ball (0 : ℝ × ℝ) r ∩ {q | 0 < Q q}) from
        isOpen_ball.inter_closure ⟨mem_ball_self hr, hpos⟩))
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  show h (e.symm 0) < h (e.symm q)
  rw [hx0]
  linarith [hQ q (ball_subset_closedBall hq), show 0 < Q q from hq']

/-- Where the height is linear in coordinates, one side reaches the centre from above. -/
lemma eq_upper_of_linear (hx : x ∈ e.source) (he : e x = 0) (hr : 0 < r)
    (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, h (e.symm p) = h x + L p)
    {y z : Sphere2} (hy : x ∈ closure (Sphere2.upper h (h x) y))
    (hz : x ∈ closure (Sphere2.upper h (h x) z)) :
    Sphere2.upper h (h x) y = Sphere2.upper h (h x) z := by
  have hsub : ball (0 : ℝ × ℝ) r ⊆ e.target := ball_subset_closedBall.trans hball
  have hN : e.symm '' ball (0 : ℝ × ℝ) r ∈ 𝓝 x :=
    (e.isOpen_image_symm_of_subset_target isOpen_ball hsub).mem_nhds
      ⟨0, mem_ball_self hr, by rw [← he, e.left_inv hx]⟩
  have hP : IsPreconnected (e.symm '' (ball (0 : ℝ × ℝ) r ∩ {q | 0 < L q})) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt L.toLinearMap.isLinear 0)).isPreconnected.image _
      (e.continuousOn_symm.mono fun q hq => hsub hq.1)
  have key : ∀ w, x ∈ closure (Sphere2.upper h (h x) w) → ∃ q ∈ ball (0 : ℝ × ℝ) r,
      0 < L q ∧ e.symm q ∈ Sphere2.upper h (h x) w := by
    intro w hw
    obtain ⟨a, ⟨q, hq, rfl⟩, ha⟩ := mem_closure_iff_nhds.1 hw _ hN
    refine ⟨q, hq, ?_, ha⟩
    have : h x < h (e.symm q) := connectedComponentIn_subset {v | h x < h v} _ ha
    linarith [hQ q (ball_subset_closedBall hq)]
  obtain ⟨q, hq, hq0, hqy⟩ := key y hy
  obtain ⟨q', hq', hq0', hqz⟩ := key z hz
  have hsubU : e.symm '' (ball (0 : ℝ × ℝ) r ∩ {q | 0 < L q}) ⊆ {v | h x < h v} := by
    rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    show h x < h (e.symm p)
    linarith [hQ p (ball_subset_closedBall hp), show 0 < L p from hp0]
  have hqq : e.symm q' ∈ Sphere2.upper h (h x) (e.symm q) :=
    hP.subset_connectedComponentIn ⟨q, ⟨hq, hq0⟩, rfl⟩ hsubU ⟨q', ⟨hq', hq0'⟩, rfl⟩
  exact (connectedComponentIn_eq hqy).trans
    ((connectedComponentIn_eq hqq).trans (connectedComponentIn_eq hqz).symm)

/-- Where the height is a difference of squares in coordinates, two sides above the centre reach
it or two below. -/
lemma exists_branch_of_model (hh : Continuous h) (hx : x ∈ e.source) (he : e x = 0) (hr : 0 < r)
    (hball : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, h (e.symm p) = h x + (p.1 ^ 2 - p.2 ^ 2)) :
    (∃ W, Sphere2.IsBranch h x W) ∨ ∃ W, Sphere2.IsBranch (-h) x W := by
  have hx0 : e.symm 0 = x := by rw [← he, e.left_inv hx]
  have hup : ∀ a, a ≠ 0 → |a| ≤ r → h x < h (e.symm (a, 0)) := fun a ha har => by
    rw [hQ _ (mem_closedBall_zero_iff.2 (max_le har (by simpa using hr.le)))]
    simpa using sq_pos_iff.2 ha
  have hdown : ∀ b, b ≠ 0 → |b| ≤ r → h (e.symm (0, b)) < h x := fun b hb hbr => by
    rw [hQ _ (mem_closedBall_zero_iff.2 (max_le (by simpa using hr.le) hbr))]
    simpa using sq_pos_iff.2 hb
  have hadj : ∀ (u : Sphere2 → ℝ) (v : ℝ × ℝ), ‖v‖ ≤ r →
      (∀ t ∈ Ioc (0 : ℝ) 1, u x < u (e.symm (t • v))) →
      x ∈ closure (Sphere2.upper u (u x) (e.symm v)) := by
    intro u v hv hu
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ closedBall (0 : ℝ × ℝ) r := fun t ht => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
    have hc : ContinuousOn (fun t : ℝ => e.symm (t • v)) (Icc 0 1) :=
      e.continuousOn_symm.comp (by fun_prop) fun t ht => hball (hin t ht)
    refine closure_mono ((isPreconnected_Ioc.image _ (hc.mono Ioc_subset_Icc_self)
      ).subset_connectedComponentIn ⟨1, right_mem_Ioc.2 one_pos, by simp⟩ ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact hu t ht
    · have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by simp [closure_Ioc zero_ne_one]
      simpa [hx0] using ((hc 0 (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self
        ).mem_closure_image h0
  have hr' : |r| ≤ r := (abs_of_pos hr).le
  by_cases hA : e.symm (-r, 0) ∈ Sphere2.upper h (h x) (e.symm (r, 0))
  · refine Or.inr ⟨_, ⟨e.symm (0, r), neg_lt_neg (hdown r hr.ne' hr'), rfl⟩, ?_,
      e.symm (0, -r), fun hD => ?_, neg_lt_neg (hdown (-r) (by linarith) (by simpa using hr')), ?_⟩
    · refine hadj (-h) (0, r) (by simp [abs_of_pos hr, hr.le]) fun t ht => ?_
      rw [Prod.smul_mk, smul_zero]
      refine neg_lt_neg (hdown _ (mul_pos ht.1 hr).ne' ?_)
      rw [smul_eq_mul, abs_of_pos (mul_pos ht.1 hr)]
      exact mul_le_of_le_one_left hr.le ht.2
    · refine Sphere2.not_joined_of_cross hh e hx he hr hball hup hdown hA ?_
      simpa [Sphere2.upper] using hD
    · refine hadj (-h) (0, -r) (by simp [abs_of_pos hr, hr.le]) fun t ht => ?_
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_neg]
      refine neg_lt_neg (hdown _ (neg_ne_zero.2 (mul_pos ht.1 hr).ne') ?_)
      rw [abs_neg, abs_of_pos (mul_pos ht.1 hr)]
      exact mul_le_of_le_one_left hr.le ht.2
  · refine Or.inl ⟨_, ⟨e.symm (r, 0), hup r hr.ne' hr', rfl⟩, ?_, e.symm (-r, 0), hA,
      hup (-r) (by linarith) (by simpa using hr'), ?_⟩
    · refine hadj h (r, 0) (by simp [abs_of_pos hr, hr.le]) fun t ht => ?_
      rw [Prod.smul_mk, smul_zero]
      refine hup _ (mul_pos ht.1 hr).ne' ?_
      rw [smul_eq_mul, abs_of_pos (mul_pos ht.1 hr)]
      exact mul_le_of_le_one_left hr.le ht.2
    · refine hadj h (-r, 0) (by simp [abs_of_pos hr, hr.le]) fun t ht => ?_
      rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_neg]
      refine hup _ (neg_ne_zero.2 (mul_pos ht.1 hr).ne') ?_
      rw [abs_neg, abs_of_pos (mul_pos ht.1 hr)]
      exact mul_le_of_le_one_left hr.le ht.2

end Model

/-! ### A Morse height on the sphere -/

/-- A stereographic chart of the sphere as coordinates. -/
def sphereCoord (s : Bool) : OpenPartialHomeomorph Sphere2 (ℝ × ℝ) where
  toFun x := sphereChartInv s x
  invFun y := ⟨sphereChart s y, mem_sphere_zero_iff_norm.2 (norm_sphereChart s y)⟩
  source := {x | 1 + (if s then -1 else 1) * (x : E) 2 ≠ 0}
  target := univ
  map_source' _ _ := trivial
  map_target' y _ := by
    show 1 + (if s then -1 else 1) * sphereChart s y 2 ≠ 0
    rw [sphereChart_den]
    positivity
  left_inv' x hx :=
    Subtype.ext (sphereChart_sphereChartInv s (mem_sphere_zero_iff_norm.1 x.2) hx)
  right_inv' y _ := sphereChartInv_sphereChart s y
  open_source := isOpen_ne_fun (continuous_const.add (continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)))
    continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hp : ∀ j : Fin 3, Continuous fun x : Sphere2 => (x : E) j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    have hd := ((continuous_const (y := (1 : ℝ))).add
      ((continuous_const (y := (if s then (-1 : ℝ) else 1))).mul (hp 2))).continuousOn
      (s := {x : Sphere2 | 1 + (if s then -1 else 1) * (x : E) 2 ≠ 0})
    exact ((hd.inv₀ fun _ hx => hx).mul (hp 0).continuousOn).prodMk
      ((hd.inv₀ fun _ hx => hx).mul (hp 1).continuousOn)
  continuousOn_invFun :=
    ((contDiff_sphereChart s).continuous.subtype_mk _).continuousOn

variable {g : E → ℝ}

/-- A function of the chart in new coordinates gives coordinates of the sphere. -/
lemma exists_model (s : Bool) {x : Sphere2} (hx : x ∈ (sphereCoord s).source)
    (ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (hψ : sphereCoord s x ∈ ψ.source)
    (hψ0 : ψ (sphereCoord s x) = 0) {Q : ℝ × ℝ → ℝ}
    (hQ : ∀ u ∈ ψ.source, g (sphereChart s u) = g x + Q (ψ u)) :
    ∃ (e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)) (r : ℝ), x ∈ e.source ∧ e x = 0 ∧ 0 < r ∧
      closedBall (0 : ℝ × ℝ) r ⊆ e.target ∧
      ∀ p ∈ closedBall (0 : ℝ × ℝ) r, g (e.symm p : Sphere2) = g x + Q p := by
  set e := (sphereCoord s).trans ψ
  have hxe : x ∈ e.source := ⟨hx, hψ⟩
  have he : e x = 0 := hψ0
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (he ▸ e.map_source hxe))
  refine ⟨e, r, hxe, he, hr, hsub, fun p hp => ?_⟩
  have hpt : p ∈ ψ.target := (hsub hp).1
  show g (sphereChart s (ψ.symm p)) = _
  rw [hQ _ (ψ.map_target hpt), ψ.right_inv hpt]

/-- At a regular point the height is linear in coordinates. -/
lemma exists_linear_model (hg : ContDiff ℝ ∞ g) {x : Sphere2} (hx : (x : E) ∉ sphereCritical g) :
    ∃ (e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)) (r : ℝ), x ∈ e.source ∧ e x = 0 ∧ 0 < r ∧
      closedBall (0 : ℝ × ℝ) r ⊆ e.target ∧
      ∀ p ∈ closedBall (0 : ℝ × ℝ) r, g (e.symm p : Sphere2) = g x + p.1 := by
  obtain ⟨s, hs⟩ := exists_sphereChart_den_pos (x : E)
  have hxs : x ∈ (sphereCoord s).source := hs.ne'
  set y₀ := sphereCoord s x
  have hxy : sphereChart s y₀ = x :=
    sphereChart_sphereChartInv s (mem_sphere_zero_iff_norm.1 x.2) hs.ne'
  set f := g ∘ sphereChart s
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_sphereChart s)
  set a := fderiv ℝ f y₀
  obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
    by_contra! h0
    refine hx (hxy ▸
      (fderiv_comp_sphereChart_eq_zero_iff_mem (hg.differentiable (by simp)) s y₀).1 ?_)
    exact ContinuousLinearMap.ext h0
  set b : ℝ × ℝ →L[ℝ] ℝ := u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ - u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hb : ∀ w : ℝ × ℝ, b w = u.2 * w.1 - u.1 * w.2 := fun w => by simp [b]
  have hau : ∀ w : ℝ × ℝ, a w = w.1 * a (1, 0) + w.2 * a (0, 1) := fun w => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← a.map_smul, ← a.map_smul, ← a.map_add]
    congr 1
    ext <;> simp
  have hinj : Injective (a.prod b).toLinearMap := (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨h1, h2⟩ : a w = 0 ∧ b w = 0 := Prod.ext_iff.1 hw
    rw [hau] at h1; rw [hb] at h2
    have hu' := hau u
    have e1 : w.1 * a u = 0 := by linear_combination w.1 * hu' + u.1 * h1 + a (0, 1) * h2
    have e2 : w.2 * a u = 0 := by linear_combination w.2 * hu' + u.2 * h1 - a (1, 0) * h2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hu) ((mul_eq_zero.1 e2).resolve_right hu)
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (a.prod b).toLinearMap hinj).toContinuousLinearEquiv
  set Φ : ℝ × ℝ → ℝ × ℝ := fun y => (f y - f y₀, b y - b y₀)
  have hΦ : ContDiff ℝ ∞ Φ := (hf.sub contDiff_const).prodMk (b.contDiff.sub contDiff_const)
  have hd : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) y₀ :=
    ((((hf.differentiable (by simp) y₀).hasFDerivAt).sub_const _).prodMk
      (b.hasFDerivAt.sub_const _)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  refine exists_model s hxs (hΦ.contDiffAt.toOpenPartialHomeomorph Φ hd (by simp))
    (hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)) (Q := Prod.fst) ?_ fun w _ => ?_
  · show Φ y₀ = 0
    simp [Φ]
  · show g (sphereChart s w) = g x + (f w - f y₀)
    simp [f, hxy]

/-- At a critical point the height is a sum of two signed squares in coordinates. -/
lemma exists_square_model (hg : ContDiff ℝ ∞ g) (hm : IsSphereMorse g) {x : Sphere2}
    (hx : (x : E) ∈ sphereCritical g) :
    ∃ (e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)) (r σ τ : ℝ), x ∈ e.source ∧ e x = 0 ∧ 0 < r ∧
      closedBall (0 : ℝ × ℝ) r ⊆ e.target ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ p ∈ closedBall (0 : ℝ × ℝ) r,
        g (e.symm p : Sphere2) = g x + (σ * p.1 ^ 2 + τ * p.2 ^ 2) := by
  obtain ⟨s, hs⟩ := exists_sphereChart_den_pos (x : E)
  have hxs : x ∈ (sphereCoord s).source := hs.ne'
  set y₀ := sphereCoord s x
  have hxy : sphereChart s y₀ = x :=
    sphereChart_sphereChartInv s (mem_sphere_zero_iff_norm.1 x.2) hs.ne'
  have hcrit : fderiv ℝ (g ∘ sphereChart s) y₀ = 0 :=
    (fderiv_comp_sphereChart_eq_zero_iff_mem (hg.differentiable (by simp)) s y₀).2 (hxy.symm ▸ hx)
  obtain ⟨ψ, σ, τ, hψ, -, hψ0, hσ, hτ, -, -, hQ⟩ := exists_morse_chart_two isOpen_univ
    (hg.comp (contDiff_sphereChart s)).contDiffOn (mem_univ y₀) hcrit
    ((injective_iff_map_eq_zero _).2 fun u hu => hm s y₀ hcrit u fun v => by rw [hu]; rfl)
  obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := exists_model (g := g) s hxs ψ hψ hψ0
    (Q := fun p => σ * p.1 ^ 2 + τ * p.2 ^ 2) fun u hu => by
      have := hQ u hu
      simp only [comp_apply, hxy] at this
      rw [this, add_assoc]
  exact ⟨e, r, σ, τ, h1, h2, h3, h4, hσ, hτ, h5⟩

/-- Zeros other than the centre of a sum of two signed squares are limits of positive values. -/
lemma mem_closure_squares_pos {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {p : ℝ × ℝ}
    (hp : σ * p.1 ^ 2 + τ * p.2 ^ 2 = 0) (hp0 : p ≠ 0) :
    p ∈ closure {q : ℝ × ℝ | 0 < σ * q.1 ^ 2 + τ * q.2 ^ 2} := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have h1 : p.1 ≠ 0 := fun h0 => hp0 (Prod.ext h0 (by simpa [h0, hτ0] using hp))
  have hne : τ * p.2 ^ 2 ≠ 0 := fun h0 => h1 (by simpa [h0, hσ0] using hp)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ t > (0 : ℝ),
      0 < σ * ((1 + a * t) * p.1) ^ 2 + τ * ((1 + b * t) * p.2) ^ 2 := by
    rcases hσ with rfl | rfl
    · refine ⟨1, 0, fun t ht => ?_⟩
      have : 0 < p.1 ^ 2 := pow_two_pos_of_ne_zero h1
      nlinarith [mul_pos (mul_pos ht (by linarith : 0 < 2 + t)) this]
    · refine ⟨0, 1, fun t ht => ?_⟩
      have : 0 < τ * p.2 ^ 2 := by
        linarith [pow_two_pos_of_ne_zero h1]
      nlinarith [mul_pos (mul_pos ht (by linarith : 0 < 2 + t)) this]
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hc : Continuous fun t : ℝ => ((1 + a * t) * p.1, (1 + b * t) * p.2) := by fun_prop
  refine closure_mono ?_
    (by simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).mem_closure_image h0)
  rintro _ ⟨t, ht, rfl⟩
  exact hab t ht

/-- A Morse height with distinct critical values is simple on the sphere. -/
theorem isSimpleHeight (hg : ContDiff ℝ ∞ g) (hm : IsSphereMorse g)
    (hinj : InjOn g (sphereCritical g)) :
    Sphere2.IsSimpleHeight (fun x : Sphere2 => g x) {x : Sphere2 | (x : E) ∈ sphereCritical g} := by
  have hc : Continuous fun x : Sphere2 => g x := hg.continuous.comp continuous_subtype_val
  have hscale : ∀ (σ τ : ℝ) (p : ℝ × ℝ), 0 < σ * p.1 ^ 2 + τ * p.2 ^ 2 → ∀ t ∈ Ioc (0 : ℝ) 1,
      0 < σ * (t • p).1 ^ 2 + τ * (t • p).2 ^ 2 := fun σ τ p hp t ht => by
    have := mul_pos (pow_pos ht.1 2) hp
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have hzero : ∀ c : ℝ, c ≠ 0 → ∀ p : ℝ × ℝ, c * p.1 = 0 →
      p ∈ closure {q : ℝ × ℝ | 0 < c * q.1} := fun c hc p hp => by
    have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have hct : Continuous fun t : ℝ => (p.1 + c * t, p.2) := by fun_prop
    refine closure_mono ?_
      (by simpa using (hct.continuousWithinAt (s := Ioi 0) (x := 0)).mem_closure_image h0)
    rintro _ ⟨t, ht, rfl⟩
    show 0 < c * (p.1 + c * t)
    have : 0 < c ^ 2 * t := mul_pos (pow_two_pos_of_ne_zero hc) ht
    linarith
  have hsides : ∀ c : ℝ, c = 1 ∨ c = -1 → Sphere2.HasSimpleUpperSides
      (fun x : Sphere2 => c * g x) {x : Sphere2 | (x : E) ∈ sphereCritical g} := by
    intro c hc'
    have hc0 : c ≠ 0 := by rcases hc' with rfl | rfl <;> norm_num
    refine ⟨fun x hx => ?_, fun x hx y z _ _ hy hz => ?_, fun x hxc => ?_⟩
    · obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := exists_linear_model hg hx
      exact mem_closure_of_model (h := fun x : Sphere2 => c * g x) h1 h2 h4 (Q := fun p => c * p.1)
        (fun p hp => by simp only [h5 p hp]; ring) h3 (hzero c hc0 0 (by simp))
    · obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := exists_linear_model hg hx
      exact eq_upper_of_linear (h := fun x : Sphere2 => c * g x) h1 h2 h3 h4
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (fun p hp => by simp only [h5 p hp]; simp; ring) hy hz
    · by_cases hx : (x : E) ∈ sphereCritical g
      · obtain ⟨e, r, σ, τ, h1, h2, h3, h4, hσ, hτ, h5⟩ := exists_square_model hg hm hx
        refine exists_nhds_of_model h1 h2 h3 h4 (Q := fun p => c * σ * p.1 ^ 2 + c * τ * p.2 ^ 2)
          (fun p hp => by simp only [h5 p hp]; ring) (hscale _ _)
          (fun p => mem_closure_squares_pos ?_ ?_)
          hxc
        · rcases hσ with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num
        · rcases hτ with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num
      · obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := exists_linear_model hg hx
        refine exists_nhds_of_model h1 h2 h3 h4 (Q := fun p => c * p.1)
          (fun p hp => by simp only [h5 p hp]; ring) (fun p hp t ht => ?_)
          (fun p hp _ => hzero c hc0 p hp)
          hxc
        have := mul_pos ht.1 hp
        simp only [Prod.smul_fst, smul_eq_mul]
        linarith
  refine ⟨hc, (hm.finite_sphereCritical hg).preimage Subtype.val_injective.injOn,
    fun x hx y hy e => Subtype.ext (hinj hx hy e), by simpa using hsides 1 (Or.inl rfl), ?_,
    fun x hx hab hbe => ?_⟩
  · have := hsides (-1) (Or.inr rfl)
    simp only [neg_one_mul] at this
    exact this
  obtain ⟨e, r, σ, τ, h1, h2, h3, h4, hσ, hτ, h5⟩ := exists_square_model hg hm hx
  have hnear : e.symm '' ball (0 : ℝ × ℝ) r ∈ 𝓝 x :=
    (e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans h4)).mem_nhds
      ⟨0, mem_ball_self h3, by rw [← h2, e.left_inv h1]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpu⟩ := mem_closure_iff_nhds.1 hab _ hnear
  obtain ⟨_, ⟨q, hq, rfl⟩, hqd⟩ := mem_closure_iff_nhds.1 hbe _ hnear
  have hpu' : g x < g (e.symm p : Sphere2) := hpu
  have hqd' : g (e.symm q : Sphere2) < g x := hqd
  rw [h5 p (ball_subset_closedBall hp)] at hpu'
  rw [h5 q (ball_subset_closedBall hq)] at hqd'
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  · exact exists_branch_of_model hc h1 h2 h3 h4 fun w hw => by rw [h5 w hw]; ring
  · refine exists_branch_of_model (e := e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) hc ?_ ?_ h3
      ?_ fun w hw => ?_
    · simpa using h1
    · simp [h2]
    · intro w hw
      simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
      exact h4 (by simpa [Prod.norm_def, max_comm] using hw)
    · show g (e.symm w.swap : Sphere2) = g x + _
      rw [h5 w.swap (by simpa [Prod.norm_def, max_comm] using hw)]
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  · nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- The image of a component is the component of the image, under an embedding. -/
lemma image_val_connectedComponentIn {S : Set Sphere2} {x : Sphere2} (hx : x ∈ S) :
    Subtype.val '' connectedComponentIn S x = connectedComponentIn (Subtype.val '' S) (x : E) := by
  refine subset_antisymm (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hx)
    fun y hy => ?_
  obtain ⟨z, -, rfl⟩ := connectedComponentIn_subset _ _ hy
  refine ⟨z, IsPreconnected.subset_connectedComponentIn (s := Subtype.val ⁻¹'
    connectedComponentIn (Subtype.val '' S) (x : E)) ?_ ?_ ?_ hy, rfl⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
    · exact isPreconnected_connectedComponentIn
    · exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
  · exact mem_connectedComponentIn (mem_image_of_mem _ hx)
  · rintro w hw
    obtain ⟨w', hw', e⟩ := connectedComponentIn_subset _ _ hw
    rwa [← Subtype.ext e]

/-- The critical points of a position on the sphere, counted there. -/
lemma ncard_critical_preimage (φ : AmbientIsotopy) :
    {x : Sphere2 | (x : E) ∈ sphereCritical (radialHeight φ)}.ncard =
      (sphereCritical (radialHeight φ)).ncard :=
  ncard_preimage_of_injective_subset_range (s := sphereCritical (radialHeight φ))
    Subtype.val_injective fun y hy =>
      ⟨⟨y, mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical hy)⟩, rfl⟩

/-- A component of a part of the sphere cut out by a condition on a function, seen in space. -/
lemma image_component_setOf (g : E → ℝ) (P : ℝ → Prop) {z : Sphere2} (hz : P (g z)) :
    Subtype.val '' connectedComponentIn {x : Sphere2 | P (g x)} z =
      connectedComponentIn {x : E | ‖x‖ = 1 ∧ P (g x)} z := by
  rw [image_val_connectedComponentIn (show z ∈ {x : Sphere2 | P (g x)} from hz)]
  congr 1
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨mem_sphere_zero_iff_norm.1 y.2, hy⟩,
    fun ⟨hn, hx⟩ => ⟨⟨x, mem_sphere_zero_iff_norm.2 hn⟩, hx, rfl⟩⟩

/-- An end side of the height on the sphere is a leaf in space, punctured only inside. -/
lemma exists_isLeaf_of_isBranch {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ)
    {u : Sphere2 → ℝ} {σ m : Sphere2} {A : Set Sphere2}
    (hu : u = (fun x : Sphere2 => radialHeight φ x) ∨ u = -fun x : Sphere2 => radialHeight φ x)
    (hA : Sphere2.IsBranch u σ A)
    (hm : {x : Sphere2 | (x : E) ∈ sphereCritical (radialHeight φ)} ∩ A = {m}) :
    ∃ down, IsLeaf (directedHeight down φ) (σ : E) (m : E) (Subtype.val '' A) ∧
      range M.curve ∩ closure (Subtype.val '' A) ⊆
        range M.curve ∩ sphere (0 : E) 1 ∩ Subtype.val '' A := by
  have hsimple := isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  set C : Set Sphere2 := {x : Sphere2 | (x : E) ∈ sphereCritical (radialHeight φ)}
  obtain ⟨down, hdown⟩ : ∃ down, ∀ z : Sphere2, u z = directedHeight down φ z := by
    rcases hu with rfl | rfl
    exacts [⟨false, fun z => by simp [directedHeight, sign]⟩,
      ⟨true, fun z => by simp [directedHeight, sign]⟩]
  set gd := directedHeight down φ
  have hgdc : Continuous gd := continuous_const.mul (contDiff_radialHeight φ).continuous
  have hcomp : ∀ {z : Sphere2}, u σ < u z → Subtype.val '' Sphere2.upper u (u σ) z =
      connectedComponentIn {x : E | ‖x‖ = 1 ∧ gd σ < gd x} z := fun {z} hz => by
    simp only [Sphere2.upper, hdown] at hz ⊢
    exact image_component_setOf gd (fun r => gd σ < r) hz
  have hσC : σ ∈ C := (hsimple.of_eq_or_eq_neg hu).mem_of_isBranch hA
  have hmA : m ∈ C ∩ A := hm.ge rfl
  refine ⟨down, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [sphereCritical_directedHeight]; exact hσC
  · obtain ⟨a, ha, rfl⟩ := hA.component
    rw [← hcomp (connectedComponentIn_subset {z | u σ < u z} _ hmA.2), Sphere2.upper,
      connectedComponentIn_eq hmA.2]
  · rw [sphereCritical_directedHeight]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hmA.1, mem_image_of_mem _ hmA.2⟩)
    rintro _ ⟨hz, z, hzA, rfl⟩
    exact congrArg Subtype.val (hm.le ⟨hz, hzA⟩ : z ∈ ({m} : Set Sphere2))
  · exact closure_subtype.1 hA.mem_closure
  · obtain ⟨y, hy, hlt, hyc⟩ := hA.twin
    refine ⟨y, fun ⟨z, hz, e⟩ => hy (Subtype.ext e ▸ hz), mem_sphere_zero_iff_norm.1 y.2,
      by show gd σ < gd y; rw [← hdown, ← hdown]; exact hlt, ?_⟩
    rw [← hcomp hlt]
    exact closure_subtype.1 hyc
  · rintro p ⟨⟨t, rfl⟩, hp⟩
    have hps : M.curve t ∈ sphere (0 : E) 1 :=
      closure_minimal (image_subset_iff.2 fun z _ => z.2) isClosed_sphere hp
    set z : Sphere2 := ⟨M.curve t, hps⟩
    have hzc : z ∈ closure A := closure_subtype.2 hp
    refine ⟨⟨mem_range_self t, hps⟩, z, ?_, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hA.component
    have hcu : Continuous u := by
      rw [funext hdown]
      exact hgdc.comp continuous_subtype_val
    refine Sphere2.mem_upper_of_mem_closure hcu hzc
      ((Sphere2.le_of_mem_closure_upper hcu hzc).lt_of_ne fun e => ?_)
    rw [hdown, hdown] at e
    exact h.regular t (mem_sphere_zero_iff_norm.1 hps) σ hσC
      (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (sign_mul_self down)) e)

/-- A position with more than two critical points on the sphere and at most two punctures has a
leaf with at most one puncture in its closure. -/
theorem exists_leaf {M : Knot} {φ : AmbientIsotopy} (h : IsPosition M φ)
    (hM : (range M.curve ∩ sphere (0 : E) 1).encard ≤ 2)
    (h2 : 2 < (sphereCritical (radialHeight φ)).ncard) :
    ∃ down σ m D, IsLeaf (directedHeight down φ) σ m D ∧
      (range M.curve ∩ closure D).Subsingleton := by
  have hsimple := isSimpleHeight (contDiff_radialHeight φ) h.morse h.injOn
  set C : Set Sphere2 := {x : Sphere2 | (x : E) ∈ sphereCritical (radialHeight φ)}
  have hC : 2 < C.ncard := by rwa [ncard_critical_preimage]
  obtain ⟨u, u', hu, hu', σ, σ', A, A', m, m', hA, hA', hm, hm', hd⟩ :=
    hsimple.exists_two_leaves hC
  obtain ⟨down, hl, hs⟩ := exists_isLeaf_of_isBranch h hu hA hm
  obtain ⟨down', hl', hs'⟩ := exists_isLeaf_of_isBranch h hu' hA' hm'
  by_cases hone : (range M.curve ∩ closure (Subtype.val '' A)).Subsingleton
  · exact ⟨down, σ, m, _, hl, hone⟩
  refine ⟨down', σ', m', _, hl', ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.1 hone
  intro a ha
  exfalso
  have hdd : ∀ {v w : E}, v ∈ Subtype.val '' A → w ∈ Subtype.val '' A' → v ≠ w := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ e
    exact hd.ne_of_mem hv hw (Subtype.ext e)
  have hsub : ({p, q, a} : Set E) ⊆ range M.curve ∩ sphere (0 : E) 1 := by
    rintro v (rfl | rfl | rfl)
    exacts [(hs hp).1, (hs hq).1, (hs' ha).1]
  have h3 : ({p, q, a} : Set E).encard = 3 := by
    rw [encard_insert_of_notMem, encard_insert_of_notMem, encard_singleton]
    · rfl
    · exact hdd (hs hq).2 (hs' ha).2
    · simp [hpq, hdd (hs hp).2 (hs' ha).2]
  exact absurd ((encard_le_encard hsub).trans hM) (by rw [h3]; decide)

/-- A sphere sum has two punctures. -/
theorem encard_punctures_le {M₁ M₂ M : Knot} (h : IsSphereSum M₁ M₂ M) :
    (range M.curve ∩ sphere (0 : E) 1).encard ≤ 2 := by
  obtain ⟨P, hP, hb, hM⟩ := h
  have h2 := (Knot.isPlaneSum_iff.1 hP).1
  refine le_trans (encard_le_encard ?_) ((encard_image_le M.curve _).trans
    (by rw [← (finite_of_ncard_ne_zero (by rw [h2]; norm_num)).cast_ncard_eq, h2]; rfl))
  rintro p ⟨⟨t, rfl⟩, hp⟩
  obtain ⟨s, hs, he⟩ := P.periodic_curve.exists_mem_Ico₀ one_pos t
  refine ⟨s, ⟨hs, ?_⟩, by rw [hM]; simp [comp_apply, he]⟩
  rw [← he, ← norm_eq_one_iff hb hM]
  exact mem_sphere_zero_iff_norm.1 hp

end Canon.BridgeSphere

end
