import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafSeparation
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialJoin
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The two sides of an outer leaf

The side of the pole is the same at the summit and, as the twin lies on it, at the saddle: there
the outward direction of the sphere points along the height. So at every point of the closed leaf
some direction tangent to the levels, added to the unit position, crosses it towards the pole.

## Main definitions

* `Canon.BridgeSphere.IsSideFun`: a function with the placed leaf as zero set and positive
  towards the pole.

## Main results

* `Canon.BridgeSphere.exists_isSideFun`;
* `Canon.BridgeSphere.IsSideFun.exists_crossing`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E} {o : ℝ} {Z : E → ℝ}

/-- `Z` tells the sides of the placed leaf beyond the level of its saddle: it vanishes on the leaf
alone, near it has the sign of `o` times the function of the placed sphere, and is positive on
whatever reaches the pole; and `o` makes the sphere cross upwards at summit and saddle. -/
structure IsSideFun (down : Bool) (φ : AmbientIsotopy) (σ m : E) (D : Set E) (o : ℝ)
    (Z : E → ℝ) : Prop where
  sign_sq : o * o = 1
  continuousOn : ContinuousOn Z (beyondLevel down (directedHeight down φ σ))
  eq_zero_iff : ∀ y ∈ beyondLevel down (directedHeight down φ σ),
    Z y = 0 ↔ y ∈ φ.toFun 1 '' D
  eventually_sign : ∀ y ∈ φ.toFun 1 '' D, ∀ᶠ z in 𝓝 y,
    (0 < Z z ↔ 0 < o * insideFun φ z) ∧ (Z z < 0 ↔ o * insideFun φ z < 0)
  pos_of_reachesPole : ∀ y ∈ beyond down φ σ D,
    ReachesPole down (connectedComponentIn (beyond down φ σ D) y) → 0 < Z y
  saddle_up : 0 < sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 σ) (φ.toFun 1 σ))
  summit_up : 0 < sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 m) (φ.toFun 1 m))

/-- A continuous function without zeros keeps its sign on a preconnected set. -/
lemma pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsPreconnected T) {f : X → ℝ} (hf : ContinuousOn f T) (h0 : ∀ x ∈ T, f x ≠ 0)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) (h : 0 < f x) : 0 < f y := by
  by_contra hn
  obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hy hx hf ⟨not_lt.1 hn, h.le⟩
  exact h0 z hz hz0

/-- What lies beyond a positive level is preconnected, and so is what lies below one, the origin
included. -/
lemma isPreconnected_beyondLevel_of_nonneg {M : ℝ} (hM : 0 ≤ sign down * M) :
    IsPreconnected (beyondLevel down M) := by
  cases down
  · simp only [sign, Bool.false_eq_true, if_false, one_mul] at hM
    have hS : IsPreconnected (Metric.sphere (0 : E) 1) :=
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one).isPreconnected
    convert (hS.prod (isPreconnected_Ioi (a := Real.sqrt M))).image (fun p : E × ℝ => p.2 • p.1)
      (by fun_prop)
    ext y
    simp only [beyondLevel, sign, Bool.false_eq_true, if_false, one_mul, mem_ofPred_eq, mem_image,
      mem_prod, mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
    constructor
    · intro hy
      have hy0 : y ≠ 0 := fun h => by simp [h] at hy; linarith
      refine ⟨‖y‖⁻¹ • y, ‖y‖, ⟨norm_smul_inv_norm (𝕜 := ℝ) hy0, ?_⟩, ?_⟩
      · exact (Real.sqrt_lt' (norm_pos_iff.2 hy0)).2 hy
      · simp [smul_smul, hy0]
    · rintro ⟨u, r, ⟨hu, hr⟩, rfl⟩
      have hr0 : 0 < r := (Real.sqrt_nonneg M).trans_lt hr
      simpa [norm_smul, hu, abs_of_pos hr0] using (Real.sqrt_lt' hr0).1 hr
  · simp only [sign, if_true, neg_one_mul, Left.nonneg_neg_iff] at hM
    have : beyondLevel true M = Metric.ball 0 (Real.sqrt (-M)) := by
      ext y
      simp [beyondLevel, sign, Real.lt_sqrt (norm_nonneg y), lt_neg]
    rw [this]
    exact (convex_ball _ _).isPreconnected

/-- Whatever reaches a pole gets beyond every level. -/
lemma exists_mem_beyondLevel_of_reachesPole {W : Set E} (h : ReachesPole down W) {M : ℝ}
    (hM : sign down * M < 0 → False) (hM0 : down = true → M < 0) :
    ∃ y ∈ W, y ∈ beyondLevel down M := by
  cases down
  · simp only [ReachesPole, Bool.false_eq_true, if_false] at h
    by_contra hn
    simp only [sign, Bool.false_eq_true, if_false, one_mul] at hM
    refine h (Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (0 : E)) (r := Real.sqrt M)) fun y hy => ?_)
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg y) (not_lt.1 hM)]
    by_contra hlt
    exact hn ⟨y, hy, by simpa [beyondLevel, sign] using not_le.1 hlt⟩
  · simp only [ReachesPole, if_true] at h
    have hopen : IsOpen (beyondLevel true M) := isOpen_beyondLevel true M
    obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 h _ hopen (by simpa [beyondLevel] using hM0 rfl)
    exact ⟨y, hyW, hy⟩

/-- At a critical point of the height the radial line crosses the placed sphere. -/
lemma fderiv_insideFun_self_ne_zero {x : E} (hn : ‖x‖ = 1) (hne : φ.toFun 1 x ≠ 0)
    (hc : x ∈ sphereCritical (radialHeight φ)) :
    fderiv ℝ (insideFun φ) (φ.toFun 1 x) (φ.toFun 1 x) ≠ 0 := fun e => by
  have h2 := fderiv_insideFun_apply φ x x
  rw [real_inner_self_eq_norm_sq, hn] at h2
  have h3 := fderiv_insideFun_perp_of_critical hne hc
    (v := ‖φ.toFun 1 x‖ ^ 2 • fderiv ℝ (φ.toFun 1) x x -
      ⟪φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x x⟫ • φ.toFun 1 x)
    (by simp [inner_sub_right, real_inner_smul_right]; ring)
  simp only [map_sub, map_smul, smul_eq_mul, h2, e, mul_zero, sub_zero] at h3
  simp [hne] at h3

/-- Above the summit `Z` has one sign, which is that of everything reaching the pole. -/
lemma exists_pole_sign (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (h : IsLeaf (directedHeight down φ) σ m D)
    (hZc : ContinuousOn Z (beyondLevel down (directedHeight down φ σ)))
    (hZ0 : ∀ y ∈ beyondLevel down (directedHeight down φ σ), Z y = 0 ↔ y ∈ φ.toFun 1 '' D) :
    ∃ o : ℝ, o * o = 1 ∧ (∀ y ∈ beyondLevel down (directedHeight down φ m), 0 < o * Z y) ∧
      ∀ y ∈ beyond down φ σ D,
        ReachesPole down (connectedComponentIn (beyond down φ σ D) y) → 0 < o * Z y := by
  have hg : ContDiff ℝ ∞ (directedHeight down φ) := contDiff_const.mul (contDiff_radialHeight φ)
  set M := directedHeight down φ m with hM
  have hny : 0 < ‖φ.toFun 1 m‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (hne m (h.of_mem h.summit_mem).1)) 2
  have hMs : 0 ≤ sign down * M := by
    rw [hM, directedHeight, ← mul_assoc, sign_mul_self, one_mul]; exact hny.le
  have hM0 : down = true → M < 0 := by
    rintro rfl
    simp only [hM, directedHeight, sign, if_true, neg_one_mul, radialHeight]
    linarith
  have hsub : beyondLevel down M ⊆ beyond down φ σ D := fun y hy =>
    ⟨lt_trans h.lt_summit hy, fun hyA => by
      obtain ⟨x, hx, rfl⟩ := hyA
      exact absurd (h.le_summit hg (subset_closure hx)) (not_le.2 hy)⟩
  have hnz : ∀ y ∈ beyond down φ σ D, Z y ≠ 0 := fun y hy e => hy.2 ((hZ0 y hy.1).1 e)
  obtain ⟨q, -, hq⟩ := exists_mem_beyondLevel_of_reachesPole (down := down)
    (W := univ) (M := M) (by
      cases down
      · simp only [ReachesPole, Bool.false_eq_true, if_false]
        exact NormedSpace.unbounded_univ ℝ E
      · simp [ReachesPole]) (fun hh => by linarith) hM0
  obtain ⟨o, ho, hoq⟩ : ∃ o : ℝ, o * o = 1 ∧ 0 < o * Z q := by
    rcases (hnz q (hsub hq)).lt_or_gt with hl | hl
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  have ho0 : o ≠ 0 := fun e => by simp [e] at ho
  have hnz' : ∀ y ∈ beyond down φ σ D, o * Z y ≠ 0 := fun y hy => mul_ne_zero ho0 (hnz y hy)
  have hZc' : ContinuousOn (fun y => o * Z y) (beyondLevel down (directedHeight down φ σ)) :=
    continuousOn_const.mul hZc
  have habove : ∀ y ∈ beyondLevel down M, 0 < o * Z y := fun y hy =>
    pos_of_isPreconnected (isPreconnected_beyondLevel_of_nonneg hMs)
      (hZc'.mono fun z hz => (hsub hz).1) (fun z hz => hnz' z (hsub hz)) hq hy hoq
  refine ⟨o, ho, habove, fun y hy hr => ?_⟩
  obtain ⟨z, hz, hzM⟩ := exists_mem_beyondLevel_of_reachesPole hr (fun hh => by linarith) hM0
  exact pos_of_isPreconnected isPreconnected_connectedComponentIn
    (hZc'.mono fun w hw => (connectedComponentIn_subset _ _ hw).1)
    (fun w hw => hnz' w (connectedComponentIn_subset _ _ hw))
    hz (mem_connectedComponentIn hy) (habove z hzM)

/-- A function vanishing at `y ≠ 0` whose radial derivative, times `s = ± 1`, is negative there
takes negative values at points arbitrarily near `y` with larger `s ‖·‖ ^ 2`. -/
lemma exists_beyond_neg {f : E → ℝ} {y : E} (hy : y ≠ 0) (h0 : f y = 0)
    (hf : DifferentiableAt ℝ f y) {s : ℝ} (hs : s * s = 1) (hlt : s * fderiv ℝ f y y < 0)
    {N : Set E} (hN : N ∈ 𝓝 y) : ∃ z ∈ N, f z < 0 ∧ s * ‖y‖ ^ 2 < s * ‖z‖ ^ 2 := by
  have h1 : HasDerivAt (fun u : ℝ => (1 + s * u) • y) (s • y) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_add 1).smul_const y)
  have hd : HasDerivAt (fun u : ℝ => f ((1 + s * u) • y)) (s * fderiv ℝ f y y) 0 := by
    have := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    simpa [Function.comp_def] using this
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), f ((1 + s * u) • y) < 0 := by
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
      (nhdsWithin_mono 0 fun u (hu : 0 < u) => hu.ne')
    filter_upwards [ht.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with u hu (hu0 : 0 < u)
    simp only [zero_add, mul_zero, add_zero, one_smul, h0, sub_zero, smul_eq_mul] at hu
    by_contra hh
    nlinarith [mul_nonneg (inv_nonneg.2 hu0.le) (not_lt.1 hh)]
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), (1 + s * u) • y ∈ N ∧ 0 < 2 + s * u := by
    refine (h1.continuousAt.eventually_mem ?_).and
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds (by simp)))
    simpa using hN
  obtain ⟨u, hu, ⟨huN, hu2⟩, hu0⟩ :=
    (hev.and ((hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  refine ⟨_, huN, hu, ?_⟩
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hny := pow_pos (norm_pos_iff.2 hy) 2
  have key : s * ((1 + s * u) ^ 2 - 1) = u * (2 + s * u) := by
    linear_combination (2 * u + s * u ^ 2) * hs
  nlinarith [mul_pos (mul_pos hu0 hu2) hny]

/-- An outer leaf has a side function. -/
theorem exists_isSideFun (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (h : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D) :
    ∃ o Z, IsSideFun down φ σ m D o Z := by
  obtain ⟨Z₀, W, hZc, hZ0, hWo, hAW, hWU, hW⟩ := exists_separation hne h
  obtain ⟨o, ho2, habove, hreach⟩ := exists_pole_sign hne h hZc hZ0
  have ho0 : o ≠ 0 := fun e => by simp [e] at ho2
  set c := directedHeight down φ σ with hc
  set U := beyondLevel down c
  have hsg : sign down ≠ 0 := by cases down <;> simp [sign]
  have hfd : ContDiff ℝ ∞ fun y => o * insideFun φ y :=
    contDiff_const.mul (contDiff_insideFun φ)
  have hfderiv : ∀ y v, fderiv ℝ (fun y => o * insideFun φ y) y v =
      o * fderiv ℝ (insideFun φ) y v := fun y v => by
    rw [fderiv_const_mul ((contDiff_insideFun φ).differentiable (by simp) y)]
    rfl
  have hzero : ∀ x, ‖x‖ = 1 → insideFun φ (φ.toFun 1 x) = 0 := fun x hx =>
    (insideFun_eq_zero_iff φ).2 ⟨x, by simpa using hx, rfl⟩
  have hW' : ∀ y ∈ W, (0 < o * Z₀ y ↔ 0 < o * insideFun φ y) ∧
      (o * Z₀ y < 0 ↔ o * insideFun φ y < 0) := fun y hy => by
    rcases mul_self_eq_one_iff.1 ho2 with rfl | rfl
    · simpa using hW y hy
    · simpa [and_comm] using hW y hy
  refine ⟨o, fun y => o * Z₀ y, ho2, continuousOn_const.mul hZc,
    fun y hy => by simp [ho0, hZ0 y hy], fun y hy => ?_, hreach, ?_, ?_⟩
  · filter_upwards [hWo.mem_nhds (hAW hy)] with z hz
    exact hW' z hz
  · -- at the saddle, through the twin
    have hcrit : σ ∈ sphereCritical (radialHeight φ) := by
      rw [← sphereCritical_directedHeight down]; exact h.saddle
    have hne0 := fderiv_insideFun_self_ne_zero h.norm_saddle (hne σ h.norm_saddle) hcrit
    by_contra hn
    obtain ⟨N, hN, q, hjoin⟩ := exists_radial_join hfd (hne σ h.norm_saddle)
      (by simp [hzero σ h.norm_saddle]) (sign_mul_self down) (by
        rw [hfderiv]
        exact (not_lt.1 hn).lt_of_ne (mul_ne_zero hsg (mul_ne_zero ho0 hne0)))
    obtain ⟨y, hyD, hy1, hyc, hyσ, hyW⟩ := ho
    set Tw := connectedComponentIn
      {x | ‖x‖ = 1 ∧ directedHeight down φ σ < directedHeight down φ x} y
    have hyTw : y ∈ Tw := mem_connectedComponentIn ⟨hy1, hyc⟩
    have htw : ∀ x ∈ Tw, φ.toFun 1 x ∈ U ∧ 0 < o * Z₀ (φ.toFun 1 x) := by
      have hsub : φ.toFun 1 '' Tw ⊆ beyond down φ σ D := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨(connectedComponentIn_subset _ _ hx).2, ?_⟩
        rintro ⟨d, hd, he⟩
        rw [φ.injective_at 1 he] at hd
        exact (h.disjoint_of_notMem hyD).ne_of_mem hx hd rfl
      have hsub' := (isPreconnected_connectedComponentIn.image _
        (φ.smooth_at 1).continuous.continuousOn).subset_connectedComponentIn ⟨y, hyTw, rfl⟩ hsub
      intro x hx
      refine ⟨(hsub ⟨x, hx, rfl⟩).1, hreach _ (hsub ⟨x, hx, rfl⟩) ?_⟩
      rwa [← connectedComponentIn_eq (hsub' ⟨x, hx, rfl⟩)]
    have hget : ∀ {T : Set E}, σ ∈ closure T → (∀ x ∈ T, ‖x‖ = 1 ∧ φ.toFun 1 x ∈ U) →
        ∃ x ∈ T, ∃ S : Set E, IsPreconnected S ∧ q ∈ S ∧ φ.toFun 1 x ∈ closure S ∧
          ∀ z ∈ S, z ∈ U ∧ o * Z₀ z ≠ 0 ∧ o * insideFun φ z < 0 := by
      intro T hT hTU
      obtain ⟨x, hx, hxT⟩ := mem_closure_iff_nhds.1 hT _
        ((φ.smooth_at 1).continuous.continuousAt.preimage_mem_nhds hN)
      obtain ⟨S, hS, hqS, hcl, hSf⟩ := hjoin _ hx (by simp [hzero x (hTU x hxT).1])
      refine ⟨x, hxT, S, hS, hqS, hcl, fun z hz => ?_⟩
      obtain ⟨hfz, hgt⟩ := hSf z hz
      have hzU : z ∈ U := by
        rcases hgt with hgt | hgt
        · exact lt_trans (hTU x hxT).2 hgt
        · exact hgt
      refine ⟨hzU, fun e => ?_, hfz⟩
      obtain ⟨d, hd, rfl⟩ := (hZ0 z hzU).1 ((mul_eq_zero.1 e).resolve_left ho0)
      simp [hzero d (h.of_mem hd).1] at hfz
    obtain ⟨xt, hxt, St, hSt, hqt, hclt, hStf⟩ := hget hyσ fun x hx =>
      ⟨(connectedComponentIn_subset _ _ hx).1, (htw x hx).1⟩
    obtain ⟨xd, hxd, Sd, hSd, hqd, hcld, hSdf⟩ := hget h.mem_closure fun x hx =>
      ⟨(h.of_mem hx).1, (h.of_mem hx).2⟩
    have hZ' : ContinuousOn (fun z => o * Z₀ z) U := continuousOn_const.mul hZc
    obtain ⟨z, hz, hzS⟩ := mem_closure_iff_nhds.1 hclt _
      ((hZ'.continuousAt ((isOpen_beyondLevel down c).mem_nhds (htw xt hxt).1)).eventually
        (lt_mem_nhds (htw xt hxt).2))
    have hq : 0 < o * Z₀ q := pos_of_isPreconnected hSt (hZ'.mono fun v hv => (hStf v hv).1)
      (fun v hv => (hStf v hv).2.1) hzS hqt hz
    obtain ⟨z', hz', hz'S⟩ := mem_closure_iff_nhds.1 hcld _ (hWo.mem_nhds (hAW ⟨xd, hxd, rfl⟩))
    have hneg : o * Z₀ z' < 0 := (hW' z' hz').2.2 (hSdf z' hz'S).2.2
    have : 0 < o * Z₀ z' := pos_of_isPreconnected hSd (hZ'.mono fun v hv => (hSdf v hv).1)
      (fun v hv => (hSdf v hv).2.1) hqd hz'S hq
    linarith
  · -- at the summit, from above
    have hm1 := (h.of_mem h.summit_mem).1
    have hcrit : m ∈ sphereCritical (radialHeight φ) := by
      rw [← sphereCritical_directedHeight down]; exact ((Set.ext_iff.1 h.critical m).2 rfl).1
    have hne0 := fderiv_insideFun_self_ne_zero hm1 (hne m hm1) hcrit
    by_contra hn
    obtain ⟨z, hzW, hzf, hzh⟩ := exists_beyond_neg (hne m hm1) (by simp [hzero m hm1])
      (hfd.differentiable (by simp) _) (sign_mul_self down) (by
        rw [hfderiv]
        exact (not_lt.1 hn).lt_of_ne (mul_ne_zero hsg (mul_ne_zero ho0 hne0)))
      (hWo.mem_nhds (hAW ⟨m, h.summit_mem, rfl⟩))
    exact absurd ((hW' z hzW).1.1 (habove z hzh)) (not_lt.2 hzf.le)

/-- A part beyond the saddle's level on which the side function is negative is on the near
side. -/
lemma IsSideFun.mem_nearSide (hs : IsSideFun down φ σ m D o Z) {y : E}
    (hy : y ∈ beyond down φ σ D) (hneg : Z y < 0) : y ∈ nearSide down φ σ D :=
  ⟨hy, fun hr => absurd (hs.pos_of_reachesPole y hy hr) (not_lt.2 hneg.le)⟩

/-- At each point of the closed leaf some direction tangent to the sphere about the origin, added
to the unit position, crosses the placed sphere upwards towards the pole side. -/
theorem IsSideFun.exists_crossing (hs : IsSideFun down φ σ m D o Z)
    (h : IsLeaf (directedHeight down φ) σ m D) (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (hinj : InjOn (radialHeight φ) (sphereCritical (radialHeight φ))) {x : E}
    (hx : x ∈ closure D) :
    ∃ v, ⟪φ.toFun 1 x, v⟫ = 0 ∧ 0 < sign down * (o * fderiv ℝ (insideFun φ) (φ.toFun 1 x)
      (‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x + v)) := by
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hn : ‖x‖ = 1 := (h.mem_closure_imp hgc hx).1
  have hsg : sign down ≠ 0 := by cases down <;> simp [sign]
  have ho : o ≠ 0 := fun e => by simpa [e] using hs.sign_sq
  by_cases hc : x ∈ sphereCritical (radialHeight φ)
  · refine ⟨0, inner_zero_right _, ?_⟩
    have hinj' : InjOn (directedHeight down φ) (sphereCritical (directedHeight down φ)) := by
      rw [sphereCritical_directedHeight]
      exact fun a ha b hb e => hinj ha hb (mul_left_cancel₀ hsg e)
    rw [add_zero, map_smul, smul_eq_mul, mul_left_comm o, mul_left_comm (sign down)]
    refine mul_pos (inv_pos.2 (norm_pos_iff.2 (hne x hn))) ?_
    rcases h.critical_closure hgc hinj' hx (by rwa [sphereCritical_directedHeight]) with rfl | rfl
    exacts [hs.saddle_up, hs.summit_up]
  · obtain ⟨v, hv, hv'⟩ := exists_fderiv_insideFun_ne_zero hn hc
    set a := fderiv ℝ (insideFun φ) (φ.toFun 1 x) (‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x)
    set b := fderiv ℝ (insideFun φ) (φ.toFun 1 x) v
    set K := sign down * o * b
    have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero hsg ho) hv'
    refine ⟨((1 - sign down * o * a) / K) • v, by simp [real_inner_smul_right, hv], ?_⟩
    rw [map_add, map_smul _ _ v, smul_eq_mul]
    show 0 < sign down * (o * (a + (1 - sign down * o * a) / K * b))
    have : sign down * (o * (a + (1 - sign down * o * a) / K * b)) = 1 := by
      have : (1 - sign down * o * a) / K * K = 1 - sign down * o * a := div_mul_cancel₀ _ hK
      linear_combination this
    rw [this]; exact one_pos

end Canon.BridgeSphere
