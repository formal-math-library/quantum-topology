/-
Coordinates at corresponding points of two families in which two functions agree.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.CoverCharts
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredIso
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders

/-!
# Matched coordinates

Two functions on two families which agree along an isomorphism of two fibres agree in suitable
coordinates round corresponding points: where they are coordinates after the same injective change
of values, and where they are a square plus the same function of the parameter.

## Main results

* `StableMappingClass.Moduli.order_comp_biholomorph`
* `StableMappingClass.Moduli.exists_inv_of_simplePole`
* `StableMappingClass.Moduli.exists_matched_coordinate`,
  `StableMappingClass.Moduli.exists_matched_critical`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Surfaces

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- Orders do not change under a biholomorphism. -/
theorem order_comp_biholomorph (e : RiemannSurface.Biholomorph X Y) (f : Y → ℂ) (x : X) :
    RiemannSurface.order (fun y => f (e.toEquiv y)) x = RiemannSurface.order f (e.toEquiv x) :=
  order_comp_isLocalDiffeomorphAt
    (show IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e.toEquiv x from
      ⟨{ toPartialEquiv := e.toEquiv.toPartialEquiv
         open_source := isOpen_univ
         open_target := isOpen_univ
         contMDiffOn_toFun := contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
           e.mdifferentiable_toFun.mdifferentiableOn
         contMDiffOn_invFun := contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
           e.mdifferentiable_invFun.mdifferentiableOn },
        mem_univ x, fun _ _ => rfl⟩) f

/-- At a simple pole with value `0` the inverse of a function is holomorphic, of order one. -/
theorem exists_inv_of_simplePole {f : X → ℂ} {p : X}
    (hord : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) (hp : f p = 0) :
    RiemannSurface.order (fun y => (f y)⁻¹ - (f p)⁻¹) p = ((1 : ℤ) : WithTop ℤ) ∧
      ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => (f y)⁻¹) y := by
  set φ := chartAt ℂ p
  set u : ℂ → ℂ := f ∘ φ.symm
  have hu : meromorphicOrderAt u (φ p) = ((-1 : ℤ) : WithTop ℤ) := hord
  have hmer : MeromorphicAt u (φ p) := by
    by_contra h
    rw [meromorphicOrderAt_of_not_meromorphicAt h] at hu
    norm_cast at hu
  refine ⟨?_, ?_⟩
  · simp only [hp, inv_zero, sub_zero]
    change meromorphicOrderAt u⁻¹ (φ p) = _
    rw [meromorphicOrderAt_inv, hu]
    rfl
  obtain ⟨G, hG, hG0, heq⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 hu
  have hpφ : p ∈ φ.source := mem_chart_source ℂ p
  set v : ℂ → ℂ := fun z => (z - φ p) * (G z)⁻¹
  have hv : AnalyticAt ℂ v (φ p) := (analyticAt_id.sub analyticAt_const).mul (hG.inv hG0)
  have hev : ∀ᶠ z in 𝓝 (φ p), (u z)⁻¹ = v z := by
    rw [eventually_nhdsWithin_iff] at heq
    filter_upwards [heq] with z hz
    rcases eq_or_ne z (φ p) with rfl | hne
    · simp [u, v, φ.left_inv hpφ, hp]
    · rw [hz hne]
      simp [v, mul_comm]
  have hgood : ∀ᶠ z in 𝓝 (φ p), AnalyticAt ℂ v z ∧ ∀ᶠ z' in 𝓝 z, (u z')⁻¹ = v z' :=
    hv.eventually_analyticAt.and hev.eventually_nhds
  filter_upwards [φ.open_source.mem_nhds hpφ, (φ.continuousAt hpφ).eventually hgood]
    with y hy hy'
  refine ((mdifferentiableAt_iff_differentiableAt.2 hy'.1.differentiableAt).comp y
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hy)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hy, (φ.continuousAt hy).eventually hy'.2] with y' h h'
  change (f y')⁻¹ = v (φ y')
  rw [← h', show u (φ y') = f y' by simp [u, φ.left_inv h]]

end Surfaces

variable {V V' P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup P] [NormedSpace ℂ P]
  {E E' : Type} [TopologicalSpace E] [ChartedSpace V E] [TopologicalSpace E'] [ChartedSpace V' E']
  {π : E → P} {π' : E' → P} {b₀ : P} {F : E → ℂ} {F' : E' → ℂ}
  {Φ : OpenPartialHomeomorph E (ℂ × P)} {Φ' : OpenPartialHomeomorph E' (ℂ × P)}

/-- A fibred chart on a smaller open set. -/
theorem IsFibredChart.restrOpen (hΦ : IsFibredChart V π b₀ Φ) {O : Set E} (hO : IsOpen O) :
    IsFibredChart V π b₀ (Φ.restrOpen O hO) :=
  ⟨fun y hy => hΦ.snd y hy.1, hΦ.mdifferentiableOn.mono inter_subset_left,
    hΦ.mdifferentiableOn_symm.mono fun _ hp => hp.1⟩

/-- A fibred chart with the first coordinate negated. -/
theorem IsFibredChart.exists_neg (hΦ : IsFibredChart V π b₀ Φ) :
    ∃ Ψ : OpenPartialHomeomorph E (ℂ × P), IsFibredChart V π b₀ Ψ ∧ Ψ.source = Φ.source ∧
      ∀ y, Ψ y = (-(Φ y).1, (Φ y).2) := by
  set N : OpenPartialHomeomorph (ℂ × P) (ℂ × P) :=
    ((Homeomorph.neg ℂ).prodCongr (Homeomorph.refl P)).toOpenPartialHomeomorph
  have hd : MDifferentiable 𝓘(ℂ, ℂ × P) 𝓘(ℂ, ℂ × P) fun p : ℂ × P => (-p.1, p.2) :=
    mdifferentiable_iff_differentiable.2 (by fun_prop)
  have hN : ⇑N = fun p : ℂ × P => (-p.1, p.2) := funext fun p => rfl
  have hN' : ⇑N.symm = fun p : ℂ × P => (-p.1, p.2) := funext fun p => rfl
  refine ⟨Φ.trans N, ⟨fun y hy => hΦ.snd y hy.1, ?_, ?_⟩,
    by simp [N], fun y => rfl⟩
  · rw [OpenPartialHomeomorph.coe_trans, hN]
    exact hd.comp_mdifferentiableOn (hΦ.mdifferentiableOn.mono fun y hy => hy.1)
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans, hN']
    exact hΦ.mdifferentiableOn_symm.comp hd.mdifferentiableOn fun p hp => hN' ▸ hp.2

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X'] {i : X → E} {i' : X' → E'}
  {e₀ : RiemannSurface.Biholomorph X' X} {x : X'}

/-- **Where both functions are coordinates, after the same change of values, they are matched.** -/
theorem exists_matched_coordinate {T : ℂ → ℂ} (hT : Injective T) (hΦ : IsFibredChart V π b₀ Φ)
    (hΦ' : IsFibredChart V' π' b₀ Φ') (h : ∀ y ∈ Φ.source, (Φ y).1 = T (F y))
    (h' : ∀ y ∈ Φ'.source, (Φ' y).1 = T (F' y)) (hi : ∀ y, π (i y) = b₀)
    (hi' : ∀ y, π' (i' y) = b₀) (hic : Continuous i) (hic' : Continuous i')
    (hFe : ∀ y, F (i (e₀.toEquiv y)) = F' (i' y)) (hx : i (e₀.toEquiv x) ∈ Φ.source)
    (hx' : i' x ∈ Φ'.source) :
    IsMatched V V' π π' b₀ F F' Φ' Φ ∧
      (∀ᶠ y in 𝓝 x, Φ (i (e₀.toEquiv y)) = Φ' (i' y)) ∧
      InjOn (fun y => (F y, π y)) Φ.source ∧ InjOn (fun y => (F' y, π' y)) Φ'.source := by
  refine ⟨⟨hΦ.snd, hΦ'.snd, hΦ.mdifferentiableOn, hΦ'.mdifferentiableOn,
    hΦ.mdifferentiableOn_symm, hΦ'.mdifferentiableOn_symm, fun p hp hp' => hT ?_⟩, ?_,
    fun y hy z hz he => ?_, fun y hy z hz he => ?_⟩
  · rw [← h _ (Φ.map_target hp), ← h' _ (Φ'.map_target hp'), Φ.right_inv hp, Φ'.right_inv hp']
  · filter_upwards [(hic.comp e₀.mdifferentiable_toFun.continuous).continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hx), hic'.continuousAt.preimage_mem_nhds
      (Φ'.open_source.mem_nhds hx')] with y hy hy'
    have hy : i (e₀.toEquiv y) ∈ Φ.source := hy
    exact Prod.ext (by rw [h _ hy, h' _ hy', hFe])
      (by rw [hΦ.snd _ hy, hΦ'.snd _ hy', hi, hi'])
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Φ.injOn hy hz (Prod.ext (by rw [h _ hy, h _ hz, h1])
      (by rw [hΦ.snd _ hy, hΦ.snd _ hz, h2]))
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact Φ'.injOn hy hz
      (Prod.ext (by rw [h' _ hy, h' _ hz, h1]) (by rw [hΦ'.snd _ hy, hΦ'.snd _ hz, h2]))

/-- **Where both functions are squares plus the same function of the parameter they are
matched**, the sign of the second coordinate chosen by the isomorphism. -/
theorem exists_matched_critical (hπ : Continuous π) (hΦ : IsFibredChart V π b₀ Φ)
    (hΦ' : IsFibredChart V' π' b₀ Φ') {v v' : P → ℂ}
    (h : ∀ y ∈ Φ.source, F y = v (π y) + (Φ y).1 ^ 2)
    (h' : ∀ y ∈ Φ'.source, F' y = v' (π' y) + (Φ' y).1 ^ 2) (hv : v =ᶠ[𝓝 b₀] v')
    (hi : ∀ y, π (i y) = b₀) (hi' : ∀ y, π' (i' y) = b₀)
    (hid : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i) (hid' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V') i')
    (hFe : ∀ y, F (i (e₀.toEquiv y)) = F' (i' y)) (hx : i (e₀.toEquiv x) ∈ Φ.source)
    (hx' : i' x ∈ Φ'.source) :
    ∃ (Ψ' : OpenPartialHomeomorph E' (ℂ × P)) (Ψ : OpenPartialHomeomorph E (ℂ × P)),
      IsMatched V V' π π' b₀ F F' Ψ' Ψ ∧ i' x ∈ Ψ'.source ∧ i (e₀.toEquiv x) ∈ Ψ.source ∧
      ∀ᶠ y in 𝓝 x, Ψ (i (e₀.toEquiv y)) = Ψ' (i' y) := by
  obtain ⟨O, hO, hOo, hbO⟩ := _root_.eventually_nhds_iff.1 hv
  have hxO : π (i (e₀.toEquiv x)) ∈ O := by rwa [hi]
  set g : X' → E := fun y => i (e₀.toEquiv y)
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) g := hid.comp e₀.mdifferentiable_toFun
  have hnear : ∀ᶠ y in 𝓝 x, g y ∈ Φ.source ∧ i' y ∈ Φ'.source :=
    Eventually.and (hg.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx))
      (hid'.continuous.continuousAt.preimage_mem_nhds (Φ'.open_source.mem_nhds hx'))
  have hu : AnalyticAt ℂ ((fun y => (Φ (g y)).1) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    analyticAt_chart (mem_chart_source ℂ x) (hnear.mono fun y hy =>
      (ContinuousLinearMap.fst ℂ ℂ P).mdifferentiableAt.comp y
        (((hΦ.mdifferentiableOn _ hy.1).mdifferentiableAt (Φ.open_source.mem_nhds hy.1)).comp y
          (hg y)))
  have hu' : AnalyticAt ℂ ((fun y => (Φ' (i' y)).1) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    analyticAt_chart (mem_chart_source ℂ x) (hnear.mono fun y hy =>
      (ContinuousLinearMap.fst ℂ ℂ P).mdifferentiableAt.comp y
        (((hΦ'.mdifferentiableOn _ hy.2).mdifferentiableAt (Φ'.open_source.mem_nhds hy.2)).comp y
          (hid' y)))
  have hsq : ∀ᶠ y in 𝓝 x, (Φ (g y)).1 ^ 2 = (Φ' (i' y)).1 ^ 2 := hnear.mono fun y hy => by
    have h1 := h _ hy.1
    have h2 := h' _ hy.2
    rw [hi] at h1
    rw [hi', ← hFe, h1, ← hO b₀ hbO] at h2
    exact add_left_cancel h2
  -- one sign holds near `x`
  have hsign : (∀ᶠ y in 𝓝 x, (Φ (g y)).1 = (Φ' (i' y)).1) ∨
      ∀ᶠ y in 𝓝 x, (Φ (g y)).1 = -(Φ' (i' y)).1 := by
    set z₀ := chartAt ℂ x x
    have hxs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
    have hsymm : Tendsto (chartAt ℂ x).symm (𝓝 z₀) (𝓝 x) := by
      have := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxs)
      rwa [ContinuousAt, (chartAt ℂ x).left_inv hxs] at this
    have hback : ∀ {p : ℂ → Prop}, (∀ᶠ z in 𝓝 z₀, p z) → ∀ᶠ y in 𝓝 x, p (chartAt ℂ x y) :=
      fun hp => ((chartAt ℂ x).continuousAt hxs).eventually hp
    rcases (hu.sub hu').eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · left
      filter_upwards [hback h0, (chartAt ℂ x).open_source.mem_nhds hxs] with y hy hys
      simpa [(chartAt ℂ x).left_inv hys, sub_eq_zero] using hy
    · right
      rcases (hu.add hu').eventually_eq_zero_or_eventually_ne_zero with h1 | h1
      · filter_upwards [hback h1, (chartAt ℂ x).open_source.mem_nhds hxs] with y hy hys
        simpa [(chartAt ℂ x).left_inv hys, add_eq_zero_iff_eq_neg] using hy
      · obtain ⟨z, hz0, hz1, hz2⟩ :=
          (h0.and (h1.and ((hsymm.eventually hsq).filter_mono nhdsWithin_le_nhds))).exists
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz2 with he | he
        · exact absurd (sub_eq_zero.2 he) hz0
        · exact absurd (add_eq_zero_iff_eq_neg.2 he) hz1
  obtain ⟨Φ'', hΦ'', hsrc, h'', heq⟩ : ∃ Φ'' : OpenPartialHomeomorph E' (ℂ × P),
      IsFibredChart V' π' b₀ Φ'' ∧ Φ''.source = Φ'.source ∧
      (∀ y ∈ Φ'.source, F' y = v' (π' y) + (Φ'' y).1 ^ 2) ∧
      ∀ᶠ y in 𝓝 x, (Φ (g y)).1 = (Φ'' (i' y)).1 := by
    rcases hsign with hs | hs
    · exact ⟨Φ', hΦ', rfl, h', hs⟩
    · obtain ⟨Φ'', hΦ'', hsrc, he⟩ := hΦ'.exists_neg
      refine ⟨Φ'', hΦ'', hsrc, fun y hy => ?_, hs.mono fun y hy => by rw [hy, he]⟩
      rw [h' y hy, he]
      ring
  have hOE : IsOpen (π ⁻¹' O) := hOo.preimage hπ
  have hΨ := hΦ.restrOpen hOE
  refine ⟨Φ'', Φ.restrOpen _ hOE, ⟨hΨ.snd, hΦ''.snd, hΨ.mdifferentiableOn,
    hΦ''.mdifferentiableOn, hΨ.mdifferentiableOn_symm, hΦ''.mdifferentiableOn_symm,
    fun p hp hp' => ?_⟩, hsrc ▸ hx', ⟨hx, hxO⟩, ?_⟩
  · have hy := (Φ.restrOpen _ hOE).map_target hp
    have hy' : Φ''.symm p ∈ Φ'.source := hsrc ▸ Φ''.map_target hp'
    have e1 := hΨ.snd _ hy
    have e2 := hΦ''.snd _ (Φ''.map_target hp')
    rw [(Φ.restrOpen _ hOE).right_inv hp] at e1
    rw [Φ''.right_inv hp'] at e2
    have hπeq : π' (Φ''.symm p) = π ((Φ.restrOpen _ hOE).symm p) :=
      sub_left_inj.1 (e2.symm.trans e1)
    rw [h _ hy.1, h'' _ hy', hπeq, hO _ hy.2, Φ''.right_inv hp',
      show Φ ((Φ.restrOpen _ hOE).symm p) = p from (Φ.restrOpen _ hOE).right_inv hp]
  · filter_upwards [heq, hnear] with y hy hn
    exact Prod.ext hy (by
      change (Φ (g y)).2 = _
      rw [hΦ.snd _ hn.1, hΦ''.snd _ (hsrc ▸ hn.2), hi, hi'])

end StableMappingClass.Moduli
