/-
A generic combination of finitely many functions has simple poles and simple critical points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Genericity

/-!
# Generic combinations

Let finitely many functions on a Riemann surface be holomorphic off a finite set `P` and have at
most simple poles there.  If one of them has a pole at each point of `P`, one is unramified at each
point of a finite set `S`, and the first two derivatives of two of them are independent near every
point, then some combination of them has a pole at every point of `P`, is unramified on `S` and
has simple critical points only.
-/

open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- At most simple poles have residues, nonzero exactly at the poles. -/
theorem exists_residue {G : ℂ → ℂ} {c : ℂ} (hG : MeromorphicAt G c)
    (h : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G c) :
    ∃ L, Tendsto (fun w => (w - c) * G w) (𝓝[≠] c) (𝓝 L) ∧
      (meromorphicOrderAt G c = ((-1 : ℤ) : WithTop ℤ) → L ≠ 0) := by
  have hid : MeromorphicAt (fun w : ℂ => w - c) c := by fun_prop
  have hord : meromorphicOrderAt (fun w => (w - c) * G w) c =
      ((1 : ℤ) : WithTop ℤ) + meromorphicOrderAt G c := by
    change meromorphicOrderAt ((fun w => w - c) * G) c = _
    rw [meromorphicOrderAt_mul hid hG]
    congr 1
    exact meromorphicOrderAt_id_sub_const
  have hH : MeromorphicAt (fun w => (w - c) * G w) c := hid.mul hG
  have hnn : 0 ≤ meromorphicOrderAt (fun w => (w - c) * G w) c := by
    rw [hord]
    calc (0 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; simp
      _ ≤ _ := by gcongr
  obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hH hnn
  refine ⟨L, hL, fun hG1 hL0 => ?_⟩
  have := (tendsto_zero_iff_meromorphicOrderAt_pos hH).1 (hL0 ▸ hL)
  rw [hord, hG1, ← WithTop.coe_add] at this
  simp at this

/-- **A generic combination.** -/
theorem exists_generic_combination [CompactSpace X] {ι : Type*} [Fintype ι] (F : ι → X → ℂ)
    (P S : Finset X) (hPS : Disjoint P S)
    (hF : ∀ k, ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F k) x)
    (hFmer : ∀ k x, RiemannSurface.MeromorphicAt (F k) x)
    (hpole : ∀ k, ∀ p ∈ P, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (F k) p)
    (hexact : ∀ p ∈ P, ∃ k, RiemannSurface.order (F k) p = ((-1 : ℤ) : WithTop ℤ))
    (hspecial : ∀ s ∈ S, ∃ k,
      RiemannSurface.order (fun y => F k y - F k s) s = ((1 : ℤ) : WithTop ℤ))
    (hjet : ∀ x, ∃ (x₀ : X) (i j : ι), x ∈ (chartAt ℂ x₀).source ∧ ∀ᶠ y in 𝓝 x, y ∉ P →
      deriv (F i ∘ (chartAt ℂ x₀).symm) (chartAt ℂ x₀ y) *
          deriv (deriv (F j ∘ (chartAt ℂ x₀).symm)) (chartAt ℂ x₀ y) -
        deriv (F j ∘ (chartAt ℂ x₀).symm) (chartAt ℂ x₀ y) *
          deriv (deriv (F i ∘ (chartAt ℂ x₀).symm)) (chartAt ℂ x₀ y) ≠ 0) :
    ∃ a : ι → ℂ,
      (∀ p ∈ P, RiemannSurface.order (fun y => ∑ k, a k * F k y) p = ((-1 : ℤ) : WithTop ℤ)) ∧
      (∀ s ∈ S, RiemannSurface.order (fun y => (∑ k, a k * F k y) - ∑ k, a k * F k s) s =
        ((1 : ℤ) : WithTop ℤ)) ∧
      ∀ x ∉ P, RiemannSurface.order (fun y => (∑ k, a k * F k y) - ∑ k, a k * F k x) x ≤
        ((2 : ℤ) : WithTop ℤ) := by
  classical
  have hPo : IsOpen ((P : Set X)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
  have hnearF : ∀ k, ∀ x ∉ P, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F k) y := fun k x hx =>
    eventually_of_mem (hPo.mem_nhds hx) fun y hy => hF k y hy
  -- the combination, read in a chart
  have hcomb : ∀ (a : ι → ℂ) (x y : X), y ∈ (chartAt ℂ x).source → y ∉ P →
      AnalyticAt ℂ ((fun z => ∑ k, a k * F k z) ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) ∧
      deriv ((fun z => ∑ k, a k * F k z) ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) =
        ∑ k, a k * deriv (F k ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) ∧
      deriv (deriv ((fun z => ∑ k, a k * F k z) ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) =
        ∑ k, a k * deriv (deriv (F k ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) := by
    intro a x y hy hyP
    have hG : ∀ k, AnalyticAt ℂ (F k ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) := fun k =>
      analyticAt_chart hy (hnearF k y hyP)
    have hev : ∀ᶠ w in 𝓝 (chartAt ℂ x y),
        deriv ((fun z => ∑ k, a k * F k z) ∘ (chartAt ℂ x).symm) w =
          ∑ k, a k * deriv (F k ∘ (chartAt ℂ x).symm) w := by
      filter_upwards [eventually_all.2 fun k => (hG k).eventually_analyticAt] with w hw
      change deriv (fun w => ∑ k, a k * (F k ∘ (chartAt ℂ x).symm) w) w = _
      rw [deriv_fun_sum fun k _ => (hw k).differentiableAt.const_mul (a k)]
      exact Finset.sum_congr rfl fun k _ => deriv_const_mul_field _
    refine ⟨?_, hev.self_of_nhds, ?_⟩
    · exact Finset.univ.analyticAt_fun_sum fun k _ => analyticAt_const.mul (hG k)
    · rw [EventuallyEq.deriv_eq hev,
        deriv_fun_sum fun k _ => (hG k).deriv.differentiableAt.const_mul (a k)]
      exact Finset.sum_congr rfl fun k _ => deriv_const_mul_field _
  -- the residues
  have hres := fun (p : X) (k : ι) (hp : p ∈ P) => exists_residue (hFmer k p) (hpole k p hp)
  choose L hL hL0 using hres
  -- finitely many charts
  choose c i j hxc hij using hjet
  have hV : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ (chartAt ℂ (c x)).source ∧ ∀ y ∈ V, y ∉ P →
      deriv (F (i x) ∘ (chartAt ℂ (c x)).symm) (chartAt ℂ (c x) y) *
          deriv (deriv (F (j x) ∘ (chartAt ℂ (c x)).symm)) (chartAt ℂ (c x) y) -
        deriv (F (j x) ∘ (chartAt ℂ (c x)).symm) (chartAt ℂ (c x) y) *
          deriv (deriv (F (i x) ∘ (chartAt ℂ (c x)).symm)) (chartAt ℂ (c x) y) ≠ 0 := by
    intro x
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
      ((hij x).and ((chartAt ℂ (c x)).open_source.mem_nhds (hxc x)))
    exact ⟨V, hVo, hxV, fun y hy => (hV y hy).2, fun y hy => (hV y hy).1⟩
  choose V hVo hxV hVs hVdet using hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  -- the bad coefficients
  set U : X → Set ℂ := fun x => (chartAt ℂ (c x)) '' (V x \ P) with hU
  set bad₁ : Set (ι → ℂ) := ⋃ x ∈ t, {a | ∃ z ∈ U x,
    ∑ k, a k * deriv (F k ∘ (chartAt ℂ (c x)).symm) z = 0 ∧
      ∑ k, a k * deriv (deriv (F k ∘ (chartAt ℂ (c x)).symm)) z = 0} with hbad₁
  set bad₂ : Set (ι → ℂ) := ⋃ p : {p // p ∈ P}, {a | ∑ k, a k * L p.1 k p.2 = 0} with hbad₂
  set bad₃ : Set (ι → ℂ) := ⋃ s ∈ S,
    {a | ∑ k, a k * deriv (F k ∘ (chartAt ℂ s).symm) (chartAt ℂ s s) = 0} with hbad₃
  have h₁ : volume bad₁ = 0 := by
    refine (measure_biUnion_null_iff t.countable_toSet).2 fun x _ => ?_
    have hd : ∀ k, AnalyticOnNhd ℂ (F k ∘ (chartAt ℂ (c x)).symm) (U x) := by
      rintro k _ ⟨y, hy, rfl⟩
      exact analyticAt_chart (hVs x hy.1) (hnearF k y hy.2)
    refine measure_common_zero_eq_zero ((chartAt ℂ (c x)).isOpen_image_of_subset_source
      ((hVo x).inter hPo) (inter_subset_left.trans (hVs x)))
      (fun k => ((hd k).deriv).differentiableOn) (fun k => (hd k).deriv.deriv.differentiableOn)
      (i x) (j x) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hVdet x y hy.1 hy.2
  have h₂ : volume bad₂ = 0 := measure_iUnion_null fun p => by
    obtain ⟨k, hk⟩ := hexact p.1 p.2
    exact measure_sum_mul_eq_zero ⟨k, hL0 p.1 k p.2 hk⟩
  have h₃ : volume bad₃ = 0 := (measure_biUnion_null_iff S.countable_toSet).2 fun s hs => by
    obtain ⟨k, hk⟩ := hspecial s hs
    exact measure_sum_mul_eq_zero ⟨k, deriv_comp_symm_ne_zero
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)
      (analyticAt_chart (mem_chart_source ℂ s) (hnearF k s (Finset.disjoint_right.1 hPS hs))) hk⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ bad₁ ∪ bad₂ ∪ bad₃ := by
    by_contra! h
    have h0 : volume (bad₁ ∪ bad₂ ∪ bad₃) = 0 :=
      measure_union_null (measure_union_null h₁ h₂) h₃
    rw [eq_univ_of_forall h] at h0
    exact NeZero.ne (volume : Measure (ι → ℂ)) (Measure.measure_univ_eq_zero.1 h0)
  simp only [mem_union, not_or] at ha
  refine ⟨a, fun p hp => ?_, fun s hs => ?_, fun x hx => ?_⟩
  · set G : ℂ → ℂ := (fun y => ∑ k, a k * F k y) ∘ (chartAt ℂ p).symm
    set z₀ := chartAt ℂ p p
    have hG : MeromorphicAt G z₀ :=
      MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const (a k) z₀).mul (hFmer k p)
    have hne : ∑ k, a k * L p k hp ≠ 0 := fun h => ha.1.2 (mem_iUnion.2 ⟨⟨p, hp⟩, h⟩)
    have hlim : Tendsto (fun w => (w - z₀) * G w) (𝓝[≠] z₀) (𝓝 (∑ k, a k * L p k hp)) := by
      refine (tendsto_finsetSum _ fun k _ => (hL p k hp).const_mul (a k)).congr fun w => ?_
      simp only [G, Function.comp_apply, Finset.mul_sum, mul_left_comm, z₀]
    have hid : MeromorphicAt (fun w : ℂ => w - z₀) z₀ := by fun_prop
    have h0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (f := fun w => (w - z₀) * G w)
      (hid.mul hG)).1 ⟨_, hne, hlim⟩
    replace h0 : meromorphicOrderAt ((fun w => w - z₀) * G) z₀ = 0 := h0
    rw [meromorphicOrderAt_mul hid hG,
      show meromorphicOrderAt (fun w : ℂ => w - z₀) z₀ = ((1 : ℤ) : WithTop ℤ) from
        meromorphicOrderAt_id_sub_const] at h0
    change meromorphicOrderAt G z₀ = _
    cases hm : meromorphicOrderAt G z₀ with
    | top => simp [hm] at h0
    | coe m =>
      rw [hm, ← WithTop.coe_add] at h0
      have : 1 + m = 0 := by exact_mod_cast h0
      exact congrArg _ (by omega)
  · have hsP : s ∉ P := Finset.disjoint_right.1 hPS hs
    obtain ⟨hA, hd, -⟩ := hcomb a s s (mem_chart_source ℂ s) hsP
    refine order_sub_eq_one (f := fun y => ∑ k, a k * F k y) (mem_chart_source ℂ s) hA ?_
    rw [hd]
    exact fun h => ha.2 (mem_biUnion hs h)
  · obtain ⟨x₀, hx₀, hxx₀⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨hA, hd, hdd⟩ := hcomb a (c x₀) x (hVs x₀ hxx₀) hx
    refine order_sub_le_two (f := fun y => ∑ k, a k * F k y) (hVs x₀ hxx₀) hA ?_
    rw [hd, hdd]
    exact fun h => ha.1.1 (mem_biUnion hx₀ ⟨_, ⟨x, ⟨hxx₀, hx⟩, rfl⟩, h⟩)

end StableMappingClass.Moduli
