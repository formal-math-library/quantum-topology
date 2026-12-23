/-
The smooth model of a plane curve.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Regulator
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GenericExistence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists

/-!
# The smooth model of a plane curve

Two meromorphic functions `x`, `ℓ` on a compact connected Riemann surface satisfy the equation of a
plane curve.  The surface is the smooth model of this curve if it is birational to it: all
meromorphic functions are rational functions of `x` and `ℓ`.  This holds if and only if `x` and `ℓ`
separate all but finitely many points.

If they do, `x` has as many poles as it has points over a general value, and `ℓ` separates these.
So `ℓ` has at least this degree over the field of rational functions of `x`, and no function has a
higher one, as the functions whose poles are bounded are too few.  Conversely, infinitely many pairs
of points that are not separated have a limit, at which some function separates the points.

## Main results

* `EynardOrantin.exists_finite_injOn_iff`: this equivalence.
* `EynardOrantin.nonempty_spectralCurve_iff_rational`: spectral curves as smooth models.
-/

noncomputable section

namespace EynardOrantin

open ComplementaryLemmas Filter Set StableMappingClass.Moduli TopologicalRecursion
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {x ℓ : X → ℂ}

/-- A function with a simple zero is a coordinate next to it: an analytic function carries its
values to those of the chart. -/
theorem exists_analyticAt_comp_eq_chartAt {f : X → ℂ} {p : X}
    (h : RiemannSurface.order f p = ((1 : ℤ) : WithTop ℤ)) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = chartAt ℂ p p ∧
      ∀ᶠ y in 𝓝[≠] p, ψ (f y) = chartAt ℂ p y := by
  set φ := chartAt ℂ p with hφ
  have hm : MeromorphicAt (f ∘ φ.symm) (φ p) := meromorphicAt_of_meromorphicOrderAt_ne_zero (by
    rw [show meromorphicOrderAt (f ∘ φ.symm) (φ p) = _ from h]
    simp)
  obtain ⟨k, hk, hk0, hev⟩ := (meromorphicOrderAt_eq_int_iff hm).1 h
  have hτ : AnalyticAt ℂ (fun z => (z - φ p) * k z) (φ p) :=
    (analyticAt_id.sub analyticAt_const).mul hk
  have hd : HasDerivAt (fun z => (z - φ p) * k z) (1 * k (φ p) + (φ p - φ p) * deriv k (φ p))
      (φ p) := ((hasDerivAt_id _).sub_const _).fun_mul hk.differentiableAt.hasDerivAt
  obtain ⟨ψ, hψ, hψ0, -, hl, -⟩ := exists_localInverse hτ
    (by rw [hd.deriv]; simpa using hk0)
  rw [sub_self, zero_mul] at hψ hψ0
  refine ⟨ψ, hψ, hψ0, ?_⟩
  have h1 := tendsto_chartAt_nhdsNE p
  filter_upwards [h1.eventually hev, h1.eventually (mem_nhdsWithin_of_mem_nhds hl),
    mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with y h2 h3 hys
  have h3' : ψ ((φ y - φ p) * k (φ y)) = φ y := h3
  rw [Function.comp_apply, φ.left_inv hys, zpow_one, smul_eq_mul] at h2
  rw [h2, h3']

/-- A function with a simple zero separates the points next to it. -/
private theorem eventually_eq_of_order_eq_one {f : X → ℂ} {p : X}
    (h : RiemannSurface.order f p = ((1 : ℤ) : WithTop ℤ)) :
    ∀ᶠ y : X × X in 𝓝[≠] p ×ˢ 𝓝[≠] p, f y.1 = f y.2 → y.1 = y.2 := by
  obtain ⟨ψ, -, -, hψ⟩ := exists_analyticAt_comp_eq_chartAt h
  have key := hψ.and (mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_source.mem_nhds
    (mem_chart_source ℂ p)))
  filter_upwards [prod_mem_prod key key] with y hy he
  exact (chartAt ℂ p).injOn hy.1.2 hy.2.2 (by rw [← hy.1.1, ← hy.2.1, he])

/-- Next to a point of order at least zero a function tends to a number, which is zero if and only
if the order is positive. -/
theorem exists_tendsto_of_order_nonneg {f : X → ℂ} {p : X}
    (hf : RiemannSurface.MeromorphicAt f p) (h : 0 ≤ RiemannSurface.order f p) :
    ∃ c, Tendsto f (𝓝[≠] p) (𝓝 c) ∧ (c = 0 ↔ 0 < RiemannSurface.order f p) := by
  set φ := chartAt ℂ p with hφ
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf h
  refine ⟨c, (hc.comp (tendsto_chartAt_nhdsNE p)).congr' ?_, fun h0 => ?_, fun h0 => ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds
      (mem_chart_source ℂ p))] with y hys
    simp [← hφ, φ.left_inv hys]
  · exact (tendsto_zero_iff_meromorphicOrderAt_pos hf).1 (h0 ▸ hc)
  · exact tendsto_nhds_unique hc (tendsto_zero_of_meromorphicOrderAt_pos h0)

variable [CompactSpace X]

/-- A function that vanishes near no point has finitely many zeros. -/
private theorem eventually_ne_zero {f : X → ℂ} (hf : RiemannSurface.MeromorphicOn f univ)
    (h : ∀ p, RiemannSurface.order f p ≠ ⊤) : ∀ᶠ p in cofinite, f p ≠ 0 := by
  refine eventually_cofinite_iff.2 fun p => ?_
  set φ := chartAt ℂ p
  filter_upwards [(tendsto_chartAt_nhdsNE p).eventually
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf p trivial)).1 (h p)),
    mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with q hq hqs
  rwa [Function.comp_apply, φ.left_inv hqs] at hq

/-- **General fibres.**  Over some value off a given finite set, and off a given finite set of
points, a function has as many points as it has poles. -/
theorem exists_fibre_card_eq {u : X → ℂ} (hu : RiemannSurface.MeromorphicOn u univ)
    (hc : ∀ c p, RiemannSurface.order (fun q => u q - c) p ≠ ⊤) {E : Set X} (hE : E.Finite)
    {C : Set ℂ} (hC : C.Finite) :
    ∃ c ∉ C, ∃ t : Finset X, t.card = ∑ᶠ p, (max 0 (-(RiemannSurface.order u p).untop₀)).toNat ∧
      ∀ p ∈ t, p ∉ E ∧ u p = c := by
  classical
  have hu' : ∀ p, RiemannSurface.order u p ≠ ⊤ := fun p => by simpa using hc 0 p
  set θ : atlas ℂ X → ℂ → ℂ := fun e => deriv (u ∘ e.1.symm)
  have hθ : IsMeromorphicFamily θ := isMeromorphicFamily_deriv hu
  have hθ' : ∀ p, formOrder θ p ≠ ⊤ := fun p hp => by
    set φ := chartAt ℂ p
    have h0 : ∀ᶠ w in 𝓝[≠] (φ p), deriv (u ∘ φ.symm) w = 0 := meromorphicOrderAt_eq_top_iff.1 hp
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (((eventually_nhdsNE_eventually_nhds_iff.2 h0).and
      (hu p trivial).eventually_analyticAt).and (mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (mem_chart_target ℂ p)))).exists
    refine hc ((u ∘ φ.symm) z) (φ.symm z) ?_
    rw [order_eq_meromorphicOrderAt _ (φ.map_target h3), φ.right_inv h3,
      meromorphicOrderAt_eq_top_iff]
    have h4 := h2.analyticOrderAt_deriv_add_one
    rw [analyticOrderAt_eq_top.2 h1, top_add] at h4
    exact (analyticOrderAt_eq_top.1 h4.symm).filter_mono nhdsWithin_le_nhds
  -- off these points the function is regular and has no critical point
  set B := {p | formOrder θ p ≠ 0} ∪ {p | ¬IsRegularAt u p} ∪ E with hB
  have hBfin : B.Finite := ((hθ.finite_formOrder_ne_zero hθ').union
    (eventually_isRegularAt hu (eventually_ne_zero hu hu'))).union hE
  have hval : ∀ p c, 0 < RiemannSurface.order (fun q => u q - c) p →
      Tendsto (u ∘ (chartAt ℂ p).symm) (𝓝[≠] (chartAt ℂ p p)) (𝓝 c) := fun p c h => by
    have := (tendsto_zero_of_meromorphicOrderAt_pos h).add_const c
    simpa [Function.comp_def] using this
  have hfin : (C ∪ ⋃ p ∈ B, {c | 0 < RiemannSurface.order (fun q => u q - c) p}).Finite :=
    hC.union (hBfin.biUnion fun p _ => Set.Subsingleton.finite fun c h c' h' =>
      tendsto_nhds_unique (hval p c h) (hval p c' h'))
  obtain ⟨c, hcC⟩ := hfin.infinite_compl.nonempty
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists,
    mem_ofPred_eq] at hcC
  obtain ⟨hcC, hcB⟩ := hcC
  set g : X → ℂ := fun q => u q - c with hg
  have hgm : RiemannSurface.MeromorphicOn g univ := fun p _ =>
    MeromorphicAt.sub (hu p trivial) (MeromorphicAt.const c _)
  have hgfin := finite_setOf_order_ne_zero hgm (hc c)
  have hpole : {p | (max 0 (-(RiemannSurface.order u p).untop₀)).toNat ≠ 0}.Finite :=
    (finite_setOf_order_ne_zero hu hu').subset fun p hp h => hp (by simp [h])
  have key : ∀ p, (RiemannSurface.order g p).untop₀ +
      (max 0 (-(RiemannSurface.order u p).untop₀)).toNat =
        if 0 < RiemannSurface.order g p then 1 else 0 := fun p => by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hu' p)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hc c p)
    have hn' : RiemannSurface.order g p = n := hn.symm
    rw [hn', ← hm, WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hsum : meromorphicOrderAt ((u ∘ (chartAt ℂ p).symm) + fun _ => -c) (chartAt ℂ p p) = n :=
      hn.symm
    have hm' : meromorphicOrderAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = m := hm.symm
    have h0 : 0 ≤ meromorphicOrderAt (fun _ : ℂ => -c) (chartAt ℂ p p) :=
      analyticAt_const.meromorphicOrderAt_nonneg
    have h1 : m < 0 → n = m := fun h => by
      rw [meromorphicOrderAt_add_eq_left_of_lt (.const _ _)
        (lt_of_lt_of_le (by rw [hm']; exact_mod_cast h) h0), hm'] at hsum
      exact_mod_cast hsum.symm
    have h2 : 0 ≤ m → 0 ≤ n := fun h => by
      have := (le_min (by rw [hm']; exact_mod_cast h) h0).trans
        (meromorphicOrderAt_add (hu p trivial) (.const (-c) _))
      rw [hsum] at this
      exact_mod_cast this
    have h3 : 0 < n → n = 1 := fun h => by
      have h4 : p ∉ B := fun hp => hcB p hp (by rw [hn']; exact_mod_cast h)
      simp only [hB, mem_union, mem_ofPred_eq, not_or, not_not] at h4
      have h5 := h4.1.1
      have h6 : deriv (g ∘ (chartAt ℂ p).symm) = deriv (u ∘ (chartAt ℂ p).symm) :=
        funext fun w => deriv_sub_const _
      rw [formOrder, show θ (chartMem p) = _ from h6.symm, meromorphicOrderAt_deriv_eq_sub_one
        (by exact_mod_cast h.ne') hn'] at h5
      have h7 : n - 1 = 0 := by exact_mod_cast h5
      omega
    have h4 : (0 : WithTop ℤ) < n ↔ 0 < n := by exact_mod_cast Iff.rfl
    simp only [h4]
    split_ifs <;> omega
  refine ⟨c, hcC, hgfin.toFinset.filter fun p => 0 < RiemannSurface.order g p, ?_, fun p hp => ?_⟩
  · have h1 := finsum_congr key
    have h2 := finsum_eq_sum_of_support_subset (s := hgfin.toFinset)
      (fun p => if 0 < RiemannSurface.order g p then (1 : ℤ) else 0) fun p hp => by
        have hp' : 0 < RiemannSurface.order g p := by_contra fun h => hp (if_neg h)
        simpa using hp'.ne'
    rw [finsum_add_distrib (hgfin.subset fun p hp h => hp (by simp [h]))
      (hpole.subset fun p hp h => hp (by simp [h])), finsum_order_eq_zero hgm (hc c), zero_add,
      h2, Finset.sum_boole] at h1
    rw [← Nat.cast_inj (R := ℤ), ← h1]
    exact ((Nat.castAddMonoidHom ℤ).map_finsum hpole).symm
  · have hp' : 0 < RiemannSurface.order g p := (Finset.mem_filter.1 hp).2
    have hpB : p ∉ B := fun h => hcB p h hp'
    simp only [hB, mem_union, mem_ofPred_eq, not_or, not_not] at hpB
    refine ⟨hpB.2, ?_⟩
    have h1 : ContinuousAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := hpB.1.2.1.continuousAt
    have h2 := tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) (hval p c hp')
    rwa [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h2

variable [ConnectedSpace X]

/-- **Dependent functions.**  Functions with the poles allowed by an effective divisor are linearly
dependent if there are at least two more of them than its degree. -/
theorem exists_combination_order_eq_top {ι : Type*} [Fintype ι] {F : ι → X → ℂ}
    (hF : ∀ i, RiemannSurface.MeromorphicOn (F i) univ) {D : X → ℕ} (hD : D.support.Finite)
    (h : ∀ i p, ((-(D p : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (F i) p)
    (hc : ∑ᶠ p, D p + 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ p, RiemannSurface.order (fun q => ∑ i, c i * F i q) p = ⊤ := by
  classical
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  set φ := chartAt ℂ p₀ with hφ
  obtain ⟨z, hzφ, hz⟩ : ∃ z ∈ φ.target, ∀ i, AnalyticAt ℂ (F i ∘ φ.symm) z := by
    obtain ⟨z, h1, h2⟩ := ((eventually_all.2 fun i =>
      (hF i p₀ trivial).eventually_analyticAt).and (mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (mem_chart_target ℂ p₀)))).exists
    exact ⟨z, h2, h1⟩
  set q := φ.symm z with hq
  set d := ∑ᶠ p, D p with hd
  let M : Matrix (Fin (d + 1)) ι ℂ := fun m i => iteratedDeriv m (F i ∘ φ.symm) z
  obtain ⟨c, hcM, hc0⟩ := (LinearMap.ker M.mulVecLin).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) (by simpa using hc))
  refine ⟨c, hc0, ?_⟩
  set G : X → ℂ := fun q => ∑ i, c i * F i q with hG
  have hGe : ∀ p, G ∘ (chartAt ℂ p).symm = fun w => ∑ i, c i * (F i ∘ (chartAt ℂ p).symm) w :=
    fun p => rfl
  have hGm : RiemannSurface.MeromorphicOn G univ := fun p _ => by
    rw [RiemannSurface.MeromorphicAt, hGe]
    exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ _).mul (hF i p trivial)
  by_contra! hne
  obtain ⟨p₁, hp₁⟩ := hne
  have hne : ∀ p, RiemannSurface.order G p ≠ ⊤ := fun p hp => hp₁
    (order_eq_top_of_mem_connectedComponent hGm hp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial))
  have h1 : ∀ p, -(D p : ℤ) ≤ (RiemannSurface.order G p).untop₀ := fun p => by
    have h2 : ((-(D p : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G p := by
      rw [RiemannSurface.order, hGe]
      refine le_meromorphicOrderAt_sum _ (fun i _ => ?_) fun i _ => ?_
      · exact (MeromorphicAt.const _ _).mul (hF i p trivial)
      · refine (h i p).trans ?_
        change meromorphicOrderAt (F i ∘ (chartAt ℂ p).symm) _ ≤
          meromorphicOrderAt ((fun _ => c i) * F i ∘ (chartAt ℂ p).symm) _
        rw [meromorphicOrderAt_mul (.const _ _) (hF i p trivial), meromorphicOrderAt_const]
        split_ifs
        · simp
        · rw [zero_add]
    rw [← WithTop.coe_untop₀_of_ne_top (hne p)] at h2
    exact_mod_cast h2
  have h2 : (d + 1 : ℤ) ≤ (RiemannSurface.order G q).untop₀ := by
    have h4 : AnalyticAt ℂ (G ∘ φ.symm) z := by
      rw [hGe p₀]
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hz i)
    have h5 : ((d + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (G ∘ φ.symm) z := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h4]
      intro m hm
      have h6 : ∑ i, M ⟨m, hm⟩ i * c i = 0 := congrFun (LinearMap.mem_ker.1 hcM) ⟨m, hm⟩
      rw [hGe p₀, ← h6]
      refine (iteratedDeriv_fun_sum fun i _ => (analyticAt_const.mul (hz i)).contDiffAt).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [mul_comm (M _ _)]
      exact iteratedDeriv_const_mul_field _ _
    have h6 : ((d + 1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G q := by
      rw [order_eq_meromorphicOrderAt G (φ.map_target hzφ), φ.right_inv hzφ,
        h4.meromorphicOrderAt_eq]
      generalize analyticOrderAt (G ∘ φ.symm) z = k at h5
      cases k with
      | top => exact le_top
      | coe k =>
        rw [ENat.map_natCast]
        exact_mod_cast h5
    rw [← WithTop.coe_untop₀_of_ne_top (hne q)] at h6
    exact_mod_cast h6
  have hs := hD.union (finite_setOf_order_ne_zero hGm hne)
  set s := insert q hs.toFinset with hs'
  have h3 : ∑ p ∈ s, (RiemannSurface.order G p).untop₀ = 0 := by
    rw [← finsum_order_eq_zero hGm hne]
    refine (finsum_eq_sum_of_support_subset _ fun p hp => ?_).symm
    rw [hs', Finset.coe_insert, hs.coe_toFinset]
    exact Or.inr (Or.inr fun h0 => hp (by simp [h0]))
  have h4 : ∑ p ∈ s, D p = d := by
    refine (finsum_eq_sum_of_support_subset _ fun p hp => ?_).symm
    rw [hs', Finset.coe_insert, hs.coe_toFinset]
    exact Or.inr (Or.inl hp)
  have hqs : q ∈ s := Finset.mem_insert_self _ _
  rw [← Finset.add_sum_erase s _ hqs] at h3 h4
  have h5 := Finset.sum_le_sum fun p (_ : p ∈ s.erase q) => h1 p
  rw [Finset.sum_neg_distrib, ← Nat.cast_sum] at h5
  omega

/-- The zeros and poles of a function are finitely many. -/
private theorem finite_setOf_untop₀_order_ne_zero {f : X → ℂ}
    (hf : RiemannSurface.MeromorphicOn f univ) :
    {p | (RiemannSurface.order f p).untop₀ ≠ 0}.Finite := by
  by_cases h : ∀ p, RiemannSurface.order f p ≠ ⊤
  · exact (finite_setOf_order_ne_zero hf h).subset fun p hp h0 => hp (by simp [h0])
  · push Not at h
    obtain ⟨p, hp⟩ := h
    refine finite_empty.subset fun q hq => hq ?_
    rw [order_eq_top_of_mem_connectedComponent hf hp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial), WithTop.untop₀_top]

/-- **Functions that separate points generate all functions.**  If `u` has `n` poles and is not
constant, the functions `1`, `v`, …, `v ^ (n - 1)` and `f` are linearly dependent over the rational
functions of `u`, as linear combinations of high degree have too few poles.  The first `n` of them
are independent: over a general value of `u` there are `n` points, which `v` separates. -/
theorem exists_rational_of_injOn {u v f : X → ℂ} (hu : RiemannSurface.MeromorphicOn u univ)
    (hv : RiemannSurface.MeromorphicOn v univ) (hf : RiemannSurface.MeromorphicOn f univ)
    (hc : ∀ c p, RiemannSurface.order (fun q => u q - c) p ≠ ⊤) {s : Set X} (hs : s.Finite)
    (hi : InjOn (fun p => (u p, v p)) sᶜ) :
    ∃ P Q : MvPolynomial (Fin 2) ℂ, ∀ᶠ p in cofinite, MvPolynomial.eval ![u p, v p] Q ≠ 0 ∧
      f p = MvPolynomial.eval ![u p, v p] P / MvPolynomial.eval ![u p, v p] Q := by
  classical
  set α : X → ℕ := fun p => (max 0 (-(RiemannSurface.order u p).untop₀)).toNat with hα
  set n : ℕ := ∑ᶠ p, α p with hn
  set h : Option (Fin n) → X → ℂ := fun k q => k.elim (f q) fun i => v q ^ (i : ℕ) with hh
  have hhm : ∀ k, RiemannSurface.MeromorphicOn (h k) univ := fun k p _ => by
    cases k with
    | none => exact hf p trivial
    | some i => exact (hv p trivial).pow _
  set β : X → ℕ := fun p => ∑ k, (max 0 (-(RiemannSurface.order (h k) p).untop₀)).toNat with hβ
  set N : ℕ := ∑ᶠ p, β p + 1 with hN
  have hu' : ∀ p, RiemannSurface.order u p ≠ ⊤ := fun p => by simpa using hc 0 p
  have hαs : α.support.Finite := (finite_setOf_untop₀_order_ne_zero hu).subset fun p hp h0 =>
    hp (by simp [hα, h0])
  have hβs : β.support.Finite :=
    (finite_iUnion fun k => finite_setOf_untop₀_order_ne_zero (hhm k)).subset fun p hp => by
      by_contra h0
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at h0
      exact hp (by simp [hβ, h0])
  obtain ⟨c, hc0, hcomb⟩ := exists_combination_order_eq_top
    (F := fun k : Option (Fin n) × Fin (N + 1) => fun q => u q ^ (k.2 : ℕ) * h k.1 q)
    (fun k p _ => ((hu p trivial).pow _).mul (hhm k.1 p trivial))
    (D := fun p => N * α p + β p)
    ((hαs.union hβs).subset fun p hp => by
      by_contra h0
      simp only [mem_union, Function.mem_support, not_or, not_not] at h0
      exact hp (by simp [h0.1, h0.2]))
    (fun k p => by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hu' p)
      have h1 : meromorphicOrderAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = m := hm.symm
      change _ ≤ meromorphicOrderAt ((u ∘ (chartAt ℂ p).symm) ^ (k.2 : ℕ) *
        h k.1 ∘ (chartAt ℂ p).symm) _
      rw [meromorphicOrderAt_mul ((hu p trivial).pow _) (hhm k.1 p trivial),
        meromorphicOrderAt_pow (hu p trivial), h1]
      have h2 : (max 0 (-(RiemannSurface.order (h k.1) p).untop₀)).toNat ≤ β p :=
        Finset.single_le_sum (f := fun k => (max 0 (-(RiemannSurface.order (h k) p).untop₀)).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k.1)
      have h3 : α p = (max 0 (-m)).toNat := by simp only [hα, ← hm, WithTop.untop₀_coe]
      rw [RiemannSurface.order] at h2
      generalize meromorphicOrderAt (h k.1 ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = r at h2
      cases r with
      | top => simp
      | coe r =>
        rw [WithTop.untop₀_coe] at h2
        have h4 : (k.2 : ℤ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.2.2
        have h5 : (-((N * α p + β p : ℕ) : ℤ) : ℤ) ≤ (k.2 : ℕ) * m + r := by
          push_cast
          have h6 : -(N * α p : ℤ) ≤ k.2 * m := by
            rcases le_or_gt 0 m with h7 | h7
            · have : (0 : ℤ) ≤ k.2 * m := by positivity
              have : (0 : ℤ) ≤ N * α p := by positivity
              linarith
            · have h8 : (α p : ℤ) = -m := by omega
              rw [h8]
              nlinarith
          omega
        exact_mod_cast h5)
    (by
      rw [finsum_add_distrib (hαs.subset fun p hp h0 => hp (by simp [h0])) hβs, ← mul_finsum,
        Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      nlinarith)
  set a : Option (Fin n) → Polynomial ℂ := fun k =>
    ∑ j : Fin (N + 1), Polynomial.C (c (k, j)) * Polynomial.X ^ (j : ℕ) with ha
  have hzero : ∀ᶠ q in cofinite, ∑ k, (a k).eval (u q) * h k q = 0 := by
    obtain ⟨p⟩ := (inferInstance : Nonempty X)
    have h1 := (ComplementaryLemmas.finite_setOf_ne_zero_iff (fun p _ => by
      exact MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).mul
        (((hu p trivial).pow _).mul (hhm k.1 p trivial))) p).2 (hcomb p)
    refine eventually_cofinite.2 (h1.subset fun q hq h2 => hq (Eq.trans ?_ h2))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    obtain ⟨⟨k, j⟩, hkj⟩ := Function.ne_iff.1 hc0
    refine ⟨k, fun h0 => hkj ?_⟩
    have h1 := congrArg (Polynomial.coeff · (j : ℕ)) h0
    simpa [ha, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj] using h1
  by_cases h0 : a none = 0
  · exfalso
    obtain ⟨i, rfl⟩ : ∃ i, k = some i := by
      cases k with
      | none => exact absurd h0 hk
      | some i => exact ⟨i, rfl⟩
    obtain ⟨c, hcr, t, ht, hut⟩ := exists_fibre_card_eq hu hc
      (hs.union (eventually_cofinite.1 hzero)) (a (some i)).roots.toFinset.finite_toSet
    have hinj : InjOn v t := fun p hp q hq he => hi (fun h => (hut p hp).1 (Or.inl h))
      (fun h => (hut q hq).1 (Or.inl h)) (Prod.ext ((hut p hp).2.trans (hut q hq).2.symm) he)
    set R : Polynomial ℂ := ∑ i : Fin n, Polynomial.C ((a (some i)).eval c) * Polynomial.X ^ (i : ℕ)
      with hR
    have hR0 : R = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R (t.image v) (fun w hw => ?_)
        ?_
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
        have h1 : ∑ k, (a k).eval (u p) * h k p = 0 := by
          by_contra h1
          exact (hut p hp).1 (Or.inr h1)
        rw [Fintype.sum_option, h0, (hut p hp).2] at h1
        simpa [hR, hh, Polynomial.eval_finsetSum] using h1
      · rw [Finset.card_image_of_injOn hinj, ht]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt j.2)) ?_
        exact Nat.pred_lt_of_lt i.pos
    have h1 := congrArg (Polynomial.coeff · (i : ℕ)) hR0
    simp only [hR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Polynomial.coeff_zero] at h1
    exact hcr (by simpa [hk] using h1)
  · refine ⟨-∑ i, Polynomial.aeval (MvPolynomial.X 0) (a (some i)) * MvPolynomial.X 1 ^ (i : ℕ),
      Polynomial.aeval (MvPolynomial.X 0) (a none), ?_⟩
    have hne : ∀ᶠ q in cofinite, (a none).eval (u q) ≠ 0 := by
      have h1 : ∀ᶠ q in cofinite, ∀ r ∈ (a none).roots.toFinset, u q - r ≠ 0 :=
        (Finset.eventually_all _).2 fun r _ =>
          eventually_ne_zero (fun p _ => MeromorphicAt.sub (hu p trivial) (.const r _)) (hc r)
      filter_upwards [h1] with q hq h2
      exact hq (u q) (by simpa [h0] using h2) (sub_self _)
    filter_upwards [hne, hzero] with q h1 h2
    have h3 : ∀ b : Polynomial ℂ, MvPolynomial.eval ![u q, v q]
        (Polynomial.aeval (MvPolynomial.X 0) b) = b.eval (u q) := fun b => by
      induction b using Polynomial.induction_on' with
      | add b c hb hc => rw [map_add, map_add, hb, hc, Polynomial.eval_add]
      | monomial k r => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    rw [Fintype.sum_option] at h2
    refine ⟨by rwa [h3], ?_⟩
    rw [h3, eq_div_iff h1, map_neg, map_sum]
    simp only [map_mul, map_pow, MvPolynomial.eval_X, h3]
    simp only [hh, Option.elim] at h2
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination h2

/-- For two points there is a function with a simple zero at the first one and, if they are
different, with no zero or pole at the second one. -/
theorem exists_order_eq_one (p q : X) : ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
    (p = q → RiemannSurface.order f p = ((1 : ℤ) : WithTop ℤ)) ∧
    (p ≠ q → 0 < RiemannSurface.order f p ∧ RiemannSurface.order f q = 0) := by
  classical
  obtain ⟨P, hP, hP'⟩ := exists_finset_ncard_component ({p, q} : Finset X) 1
  obtain ⟨r, hr, -⟩ := nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 (hP' p))
  have hrpq : r ≠ p ∧ r ≠ q := by
    have := Finset.disjoint_left.1 hP hr
    simpa using this
  set N : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 2 with hN
  obtain ⟨f, hf, hD, hq⟩ := hasSharpSeries q (Finsupp.single r N - Finsupp.single p 1) (by
    simp only [map_sub, componentDegree, Finsupp.linearCombination_single,
      PreconnectedSpace.connectedComponent_eq_univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    omega)
  refine ⟨f, hf, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · subst h
    rw [hq]
    simp [hrpq.1]
  · refine lt_of_lt_of_le ?_ (hD p)
    simp [hrpq.1]
  · rw [hq]
    simp [hrpq.2, h]

/-- If all functions are rational functions of `x` and `ℓ`, these separate all but finitely many
points. -/
theorem exists_finite_injOn_of_rational (h : ∀ f, RiemannSurface.MeromorphicOn f univ →
      ∃ P Q : MvPolynomial (Fin 2) ℂ, ∀ᶠ p in cofinite, MvPolynomial.eval ![x p, ℓ p] Q ≠ 0 ∧
        f p = MvPolynomial.eval ![x p, ℓ p] P / MvPolynomial.eval ![x p, ℓ p] Q) :
    ∃ s : Set X, s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ := by
  by_contra! hno
  set T : Set (X × X) := {y | y.1 ≠ y.2 ∧ x y.1 = x y.2 ∧ ℓ y.1 = ℓ y.2} with hT
  set F : Filter (X × X) := cofinite ×ˢ cofinite ⊓ 𝓟 T with hF
  have : F.NeBot := inf_principal_neBot_iff.2 fun U hU => by
    obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 hU
    have h1 := hno (sᶜ ∪ tᶜ) (Set.Finite.union hs ht)
    simp only [InjOn, compl_union, compl_compl, mem_inter_iff, Prod.mk.injEq, not_forall] at h1
    obtain ⟨p, hp, q, hq, he, hne⟩ := h1
    exact ⟨(p, q), hst ⟨hp.1, hq.2⟩, hne, he⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := exists_clusterPt_of_compactSpace F
  have hG : (𝓝 (p, q) ⊓ F).NeBot := hpq
  set G := 𝓝 (p, q) ⊓ F with hG'
  have hGF : G ≤ F := inf_le_right
  have hle : G ≤ cofinite ×ˢ cofinite := hGF.trans inf_le_left
  have hfst : Tendsto Prod.fst G (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_fst.tendsto (p, q)).mono_left inf_le_left,
      (tendsto_fst.mono_left hle).eventually (eventually_cofinite_ne p)⟩
  have hsnd : Tendsto Prod.snd G (𝓝[≠] q) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_snd.tendsto (p, q)).mono_left inf_le_left,
      (tendsto_snd.mono_left hle).eventually (eventually_cofinite_ne q)⟩
  have hT' : ∀ᶠ y in G, y ∈ T := hGF (mem_inf_of_right (mem_principal_self T))
  obtain ⟨f, hf, h1, h2⟩ := exists_order_eq_one p q
  obtain ⟨P, Q, hPQ⟩ := h f hf
  have heq : ∀ᶠ y in G, f y.1 = f y.2 := by
    filter_upwards [hT', (tendsto_fst.mono_left hle).eventually hPQ,
      (tendsto_snd.mono_left hle).eventually hPQ] with y hy e1 e2
    rw [e1.2, e2.2, hy.2.1, hy.2.2]
  rcases eq_or_ne p q with rfl | hne
  · have h3 := (hfst.prodMk hsnd).eventually (eventually_eq_of_order_eq_one (h1 rfl))
    obtain ⟨y, hy, hy1, hy2⟩ := (hT'.and (heq.and h3)).exists
    exact hy.1 (hy2 hy1)
  · obtain ⟨h3, h4⟩ := h2 hne
    obtain ⟨c, hc, hc0⟩ := exists_tendsto_of_order_nonneg (hf p trivial) h3.le
    obtain ⟨d, hd, hd0⟩ := exists_tendsto_of_order_nonneg (hf q trivial) h4.ge
    have h5 := tendsto_nhds_unique ((hc.comp hfst).congr' heq) (hd.comp hsnd)
    exact absurd (hd0.1 (h5 ▸ hc0.2 h3)) (by simp [h4])

omit [RiemannSurface X] in
/-- Two points off a given finite set. -/
private theorem exists_ne_notMem {s : Set X} (hs : s.Finite) : ∃ p ∉ s, ∃ q ∉ s, p ≠ q := by
  obtain ⟨P, hP, hP'⟩ := exists_finset_ncard_component hs.toFinset 2
  obtain ⟨r⟩ := (inferInstance : Nonempty X)
  obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_ncard ((Finset.finite_toSet P).inter_of_left _)).1 (hP' r)
  refine ⟨p, fun h => ?_, q, fun h => ?_, hpq⟩
  · exact Finset.disjoint_left.1 hP hp.1 (hs.mem_toFinset.2 h)
  · exact Finset.disjoint_left.1 hP hq.1 (hs.mem_toFinset.2 h)

/-- **The smooth model of a plane curve.**  Two meromorphic functions on a compact connected Riemann
surface separate all but finitely many points if and only if every meromorphic function is a
rational function of them. -/
theorem exists_finite_injOn_iff (hx : RiemannSurface.MeromorphicOn x univ)
    (hℓ : RiemannSurface.MeromorphicOn ℓ univ) :
    (∃ s : Set X, s.Finite ∧ InjOn (fun p => (x p, ℓ p)) sᶜ) ↔
      ∀ f, RiemannSurface.MeromorphicOn f univ → ∃ P Q : MvPolynomial (Fin 2) ℂ,
        ∀ᶠ p in cofinite, MvPolynomial.eval ![x p, ℓ p] Q ≠ 0 ∧
          f p = MvPolynomial.eval ![x p, ℓ p] P / MvPolynomial.eval ![x p, ℓ p] Q := by
  refine ⟨fun ⟨s, hs, hi⟩ f hf => ?_, exists_finite_injOn_of_rational⟩
  by_cases hc : ∀ c p, RiemannSurface.order (fun q => x q - c) p ≠ ⊤
  · exact exists_rational_of_injOn hx hℓ hf hc hs hi
  push Not at hc
  obtain ⟨c, p, hc⟩ := hc
  have h1 := (finite_setOf_ne_zero_iff (f := fun q => x q - c) (fun p _ =>
    MeromorphicAt.sub (hx p trivial) (.const c _)) p).2 hc
  have hd : ∀ d q, RiemannSurface.order (fun q => ℓ q - d) q ≠ ⊤ := fun d q hd => by
    have h2 := (finite_setOf_ne_zero_iff (f := fun q => ℓ q - d) (fun p _ =>
      MeromorphicAt.sub (hℓ p trivial) (.const d _)) q).2 hd
    obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_notMem ((hs.union h1).union h2)
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, sub_eq_zero] at ha hb
    exact hab (hi ha.1.1 hb.1.1 (Prod.ext (ha.1.2.trans hb.1.2.symm) (ha.2.trans hb.2.symm)))
  obtain ⟨P, Q, h⟩ := exists_rational_of_injOn hℓ hx hf hd hs
    fun p hp q hq h => hi hp hq (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  refine ⟨MvPolynomial.rename (Equiv.swap 0 1) P, MvPolynomial.rename (Equiv.swap 0 1) Q, ?_⟩
  have h2 : ∀ p, ![x p, ℓ p] ∘ Equiv.swap (0 : Fin 2) 1 = ![ℓ p, x p] := fun p => by
    ext i
    fin_cases i <;> simp
  simpa only [MvPolynomial.eval_rename, h2] using h

/-- **Spectral curves are smooth models of plane curves.**  For a symplectic basis of cycles `A`,
`B` of the compact connected Riemann surface `X` the functions `x` and `ℓ` define a spectral curve
if and only if they are meromorphic, every meromorphic function on `X` is a rational function of
them, `ℓ` is not the zero function, and the zeros of `du`, where `u = (log x) / d`, are simple, with
`ℓ` finite and not zero and `dℓ` not zero there. -/
theorem nonempty_spectralCurve_iff_rational {g d : ℕ} {A B : Fin g → ℝ → X} (hAB : IsMarking A B) :
    Nonempty (SpectralCurve x ℓ A B d) ↔
      RiemannSurface.MeromorphicOn x univ ∧ RiemannSurface.MeromorphicOn ℓ univ ∧
      (∀ f, RiemannSurface.MeromorphicOn f univ → ∃ P Q : MvPolynomial (Fin 2) ℂ,
        ∀ᶠ p in cofinite, MvPolynomial.eval ![x p, ℓ p] Q ≠ 0 ∧
          f p = MvPolynomial.eval ![x p, ℓ p] P / MvPolynomial.eval ![x p, ℓ p] Q) ∧
      (∃ a, IsRegularAt ℓ a) ∧
      ∀ a, 0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) →
        deriv (chartCoeff (fun p => dlog x p / d) a) (extChartAt 𝓘(ℂ) a a) ≠ 0 ∧
          IsRegularAt ℓ a ∧ dlog ℓ a ≠ 0 := by
  constructor
  · rintro ⟨S⟩
    have hx : RiemannSurface.MeromorphicOn x univ := fun p _ => (S.meromorphic p).1
    have hℓ : RiemannSurface.MeromorphicOn ℓ univ := fun p _ => (S.meromorphic p).2
    refine ⟨hx, hℓ, (exists_finite_injOn_iff hx hℓ).1 S.exists_finite_injOn, S.exists_regular,
      fun a ha => ?_⟩
    have h := (nonempty_spectralCurve_iff hAB S.meromorphic S.exists_finite_injOn
      S.exists_regular).1 ⟨S⟩ a ha
    exact ⟨h.1, ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩
  · rintro ⟨hx, hℓ, hf, h0, h⟩
    exact (nonempty_spectralCurve_iff hAB (fun a => ⟨hx a trivial, hℓ a trivial⟩)
      ((exists_finite_injOn_iff hx hℓ).2 hf) h0).2 fun a ha =>
        ⟨(h a ha).1, (h a ha).2.1.1, (h a ha).2.1.2, (h a ha).2.2⟩

end EynardOrantin

end
