/-
Isotopy extension from local flat charts, with a set of fixed points.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Main

/-!
# Isotopy extension from local flat charts

The isotopy extension theorem for bands (`Skein.isotopyCarries_family`) is proved chart by chart:
near a time `u₀` the moving set is covered by finitely many charts in which the set of the time
`u₀` is a plane, and the set is moved inside one chart at a time.  This file runs the same
argument for an arbitrary moving parametrised set: the parameters form a compact set `A` of a
topological space, the flat charts are a hypothesis, asked only at the parameters of a compact
part `A₁ ⊆ A` outside of which nothing moves, and the charts avoid a given set `Z`, every point
of which is then fixed by the isotopy at all times.  So surfaces with boundary, such as the
rectangles of a relative framed link, can be moved where they have flat charts, and the region
they live in, its boundary and a coordinate ball can be kept fixed.

## Main definitions

* `Skein.IsotopyCarriesFixing I Z A f f'`: some compactly supported diffeotopy of `M` fixes the
  points of `Z` at all times and ends at a diffeomorphism which sends `f a` to `f' a` for every
  `a ∈ A`.

## Main results

* `Skein.isotopyCarriesFixing_of_isCompactIsotopy`: a compactly supported isotopy of `ℝ³`
  implanted through a chart whose image misses `Z`.
* `Skein.isotopyCarriesFixing_step`: the change of the times inside one flat chart.
* `Skein.isotopyCarriesFixing_of_charts`: isotopy extension from local flat charts.
-/

open scoped Manifold ContDiff Topology

open Set Metric

noncomputable section

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {α : Type*}

variable (I) in
/-- The map `f` is carried to the map `f'` on the set `A` by an ambient isotopy which fixes the
set `Z`: there is a diffeomorphism `Φ` of `ℝ × M` which preserves the first coordinate (the
time), is the identity at time `0`, fixes at every time every point outside one compact subset
of `M` and every point of `Z`, and at time `1` sends `f a` to `f' a` for every `a ∈ A`. -/
def IsotopyCarriesFixing (Z : Set M) (A : Set α) (f f' : α → M) : Prop :=
  ∃ Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M),
    (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) ∧
    (∀ t, ∀ x ∈ Z, Φ (t, x) = (t, x)) ∧ ∀ a ∈ A, Φ (1, f a) = (1, f' a)

/-- An isotopy which fixes a set and carries `f` to `f'` carries `f` to `f'`. -/
theorem IsotopyCarriesFixing.isotopyCarries {Z : Set M} {A : Set α} {f f' : α → M}
    (h : IsotopyCarriesFixing I Z A f f') : IsotopyCarries I A f f' := by
  obtain ⟨Φ, h1, h0, hK, -, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, hA⟩

/-- Every map is carried to itself, by the constant isotopy. -/
theorem IsotopyCarriesFixing.refl (Z : Set M) (A : Set α) (f : α → M) :
    IsotopyCarriesFixing I Z A f f :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A map which agrees on `A` with one that `f` is carried to is one that `f` is carried to. -/
theorem IsotopyCarriesFixing.congr_right {Z : Set M} {A : Set α} {f f' f'' : α → M}
    (h : IsotopyCarriesFixing I Z A f f') (heq : ∀ a ∈ A, f' a = f'' a) :
    IsotopyCarriesFixing I Z A f f'' := by
  obtain ⟨Φ, h1, h0, hK, hZ, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, hZ, fun a ha => by rw [hA a ha, heq a ha]⟩

/-- A map which agrees on `A` with one that is carried to `f'` is carried to `f'`. -/
theorem IsotopyCarriesFixing.congr_left {Z : Set M} {A : Set α} {f f' f'' : α → M}
    (h : IsotopyCarriesFixing I Z A f f') (heq : ∀ a ∈ A, f a = f'' a) :
    IsotopyCarriesFixing I Z A f'' f' := by
  obtain ⟨Φ, h1, h0, hK, hZ, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, hZ, fun a ha => by rw [← heq a ha, hA a ha]⟩

/-- Carrying with a fixed set is symmetric: run the inverse diffeomorphisms. -/
theorem IsotopyCarriesFixing.symm {Z : Set M} {A : Set α} {f f' : α → M}
    (h : IsotopyCarriesFixing I Z A f f') : IsotopyCarriesFixing I Z A f' f := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hZ, hA⟩ := h
  refine ⟨Φ.symm, fun p => ?_, fun x => ?_, ⟨K, hK, fun t x hx => ?_⟩, fun t x hx => ?_,
    fun a ha => ?_⟩
  · have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  · rw [← h0 x, Φ.symm_apply_apply, h0]
  · rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  · rw [← hZ t x hx, Φ.symm_apply_apply, hZ t x hx]
  · rw [← hA a ha, Φ.symm_apply_apply]

/-- Carrying with a fixed set is transitive: compose the two isotopies time by time. -/
theorem IsotopyCarriesFixing.trans {Z : Set M} {A : Set α} {f f' f'' : α → M}
    (h : IsotopyCarriesFixing I Z A f f') (h' : IsotopyCarriesFixing I Z A f' f'') :
    IsotopyCarriesFixing I Z A f f'' := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hZ, hA⟩ := h
  obtain ⟨Ψ, k1, k0, ⟨K', hK', hKΨ⟩, hZ', hA'⟩ := h'
  refine ⟨Φ.trans Ψ, fun p => ?_, fun x => ?_, ⟨K ∪ K', hK.union hK', fun t x hx => ?_⟩,
    fun t x hx => ?_, fun a ha => ?_⟩
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [k1, h1]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [h0, k0]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hKΦ t x fun h => hx (Or.inl h), hKΨ t x fun h => hx (Or.inr h)]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hZ t x hx, hZ' t x hx]
  · simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [hA a ha, hA' a ha]

/-- **Implanting an isotopy of `ℝ³` through a chart which misses the fixed set.**  Let `χ` be an
injective local diffeomorphism of `ℝ³` into the Hausdorff manifold `M` whose image misses `Z`,
and `D` a compactly supported isotopy of `ℝ³` with support in `K`.  If for every `a ∈ A` either
`f a = χ y` and `f' a = χ (D 1 y)` for some `y`, or `f a` lies outside `χ '' K` and
`f' a = f a`, then `f` is carried to `f'` on `A` by an isotopy which fixes `Z`. -/
theorem isotopyCarriesFixing_of_isCompactIsotopy [T2Space M] {χ : E3 → M}
    (hinj : Function.Injective χ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ)
    {D : ℝ → E3 → E3} {K : Set E3} (hD : IsCompactIsotopy D K) {Z : Set M}
    (hZ : Disjoint (range χ) Z) {A : Set α} {f f' : α → M}
    (h : ∀ a ∈ A, (∃ y, f a = χ y ∧ f' a = χ (D 1 y)) ∨ (f a ∉ χ '' K ∧ f' a = f a)) :
    IsotopyCarriesFixing I Z A f f' := by
  obtain ⟨Ξ, hΞ, hΞ0, hΞχ, hΞK⟩ := exists_diffeomorph_family_of_isCompactIsotopy hinj hloc hD
  obtain ⟨Ξ', hΞ', -, hΞ'χ, hΞ'K⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy (I := I) hinj hloc hD.symm
  have hl : ∀ s y, Function.invFun (D s) (D s y) = y := fun s =>
    Function.leftInverse_invFun (hD.2.2.1 s).1
  have hr : ∀ s y, D s (Function.invFun (D s) y) = y := fun s =>
    Function.rightInverse_invFun (hD.2.2.1 s).2
  have hnot : ∀ x, x ∉ range χ → x ∉ χ '' K := fun x hx ⟨y, _, hy⟩ => hx ⟨y, hy⟩
  have hleft : ∀ s x, Ξ' s (Ξ s x) = x := by
    intro s x
    by_cases hx : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hx
      rw [hΞχ, hΞ'χ, hl]
    · rw [hΞK s x (hnot x hx), hΞ'K s x (hnot x hx)]
  have hright : ∀ s x, Ξ s (Ξ' s x) = x := by
    intro s x
    by_cases hx : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hx
      rw [hΞ'χ, hΞχ, hr]
    · rw [hΞ'K s x (hnot x hx), hΞK s x (hnot x hx)]
  refine ⟨
    { toFun := fun p => (p.1, Ξ p.1 p.2)
      invFun := fun p => (p.1, Ξ' p.1 p.2)
      left_inv := fun p => by simp only [hleft]
      right_inv := fun p => by simp only [hright]
      contMDiff_toFun := contMDiff_fst.prodMk hΞ
      contMDiff_invFun := contMDiff_fst.prodMk hΞ' },
    fun _ => rfl, fun x => ?_,
    ⟨χ '' K, hD.2.2.2.2.1.image hloc.contMDiff.continuous, fun t x hx => ?_⟩, fun t x hx => ?_,
    fun a ha => ?_⟩
  · change ((0 : ℝ), Ξ 0 x) = (0, x)
    rw [hΞ0]
  · change (t, Ξ t x) = (t, x)
    rw [hΞK t x hx]
  · change (t, Ξ t x) = (t, x)
    rw [hΞK t x (hnot x fun hxr => Set.disjoint_left.1 hZ hxr hx)]
  · change ((1 : ℝ), Ξ 1 (f a)) = (1, f' a)
    rcases h a ha with ⟨y, hy, hy'⟩ | ⟨hfa, hfa'⟩
    · rw [hy, hΞχ, hy']
    · rw [hΞK 1 _ hfa, hfa']

/-- **One chart step.**  Let `G u`, `u ∈ ℝ`, be a family of maps of a compact set `A` of
parameters into `M`, continuous in both variables, `u₀ ∈ [0, 1]` a base time and `χ` an injective
local diffeomorphism of `ℝ³` into `M` whose image misses `Z`, in which the set of the time `u₀`
is the plane `z = 0` and moves as a smooth family `g₀` of maps of the plane prescribes:
`χ (a, 0) = g₀ (0, a)`, and every parameter `x ∈ A` which `G u₀` maps into the image of `χ`
names a point `χ (a, 0)` of the plane, with `G u x = g₀ (u - u₀, a)` at all times of `[0, 1]`.
Let `T₁`, `T₂` be smooth functions on `M` with values in `[0, 1]` which agree outside the image
of the ball of radius `2`.  For all small `v` with `u₀ + v ∈ [0, 1]`, the map
`x ↦ G (u₀ + v * T₁ (G u₀ x)) x` is carried to `x ↦ G (u₀ + v * T₂ (G u₀ x)) x` by an ambient
isotopy which fixes `Z`. -/
theorem isotopyCarriesFixing_step [T2Space M] [IsManifold I ∞ M] [TopologicalSpace α]
    {A : Set α} (hA : IsCompact A) {G : ℝ → α → M}
    (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {χ : E3 → M} {g₀ : ℝ × ℝ × ℝ → M}
    (hχinj : Function.Injective χ) (hχloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ) {Z : Set M}
    (hZ : Disjoint (range χ) Z) (hg₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g₀)
    (hflat : ∀ a : ℝ × ℝ, χ (planeIncl a) = g₀ (0, a))
    (hsep : ∀ x ∈ A, G u₀ x ∈ range χ →
      ∃ a : ℝ × ℝ, G u₀ x = χ (planeIncl a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G u x = g₀ (u - u₀, a))
    {T₁ T₂ : M → ℝ} (hT₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ T₁) (hT₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ T₂)
    (hT₁01 : ∀ x, T₁ x ∈ Icc (0 : ℝ) 1) (hT₂01 : ∀ x, T₂ x ∈ Icc (0 : ℝ) 1)
    (hT : ∀ x, x ∉ χ '' closedBall 0 2 → T₂ x = T₁ x) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      IsotopyCarriesFixing I Z A (fun x => G (u₀ + v * T₁ (G u₀ x)) x)
        (fun x => G (u₀ + v * T₂ (G u₀ x)) x) := by
  -- a smooth left inverse of the chart on the ball of radius `5`
  let ζ : ContDiffBump (0 : E3) := ⟨5, 6, by norm_num, by norm_num⟩
  obtain ⟨κ', hκ's, hκ'χ, -⟩ := exists_contMDiff_extend (I := I) hχinj hχloc
    (F := fun y => ζ y • y) (ζ.contDiff.smul contDiff_id) (isCompact_closedBall 0 6)
    (fun y hy => by
      have h6 : ζ y = 0 := ζ.zero_of_le_dist (by
        rw [mem_closedBall, not_le] at hy
        exact hy.le)
      rw [h6, zero_smul])
  have hκ'5 : ∀ y : E3, ‖y‖ ≤ 5 → κ' (χ y) = y := fun y hy => by
    rw [hκ'χ, ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), one_smul]
  -- the moving plane read in the chart
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × ℝ × ℝ → E3, g = fun z => κ' (g₀ z) := ⟨_, rfl⟩
  have hgapp : ∀ w a, g (w, a) = κ' (g₀ (w, a)) := fun w a => by rw [hgdef]
  have hg : ContDiff ℝ ∞ g := by
    rw [hgdef]
    exact contMDiff_iff_contDiff.1 (hκ's.comp hg₀)
  have hg0 : ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 5 → g (0, a) = planeIncl a := by
    intro a ha
    rw [hgapp, ← hflat a, hκ'5 _ ha]
  -- the time functions read in the chart
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ₁ : ℝ × ℝ → ℝ, τ₁ = fun a => T₁ (χ (planeIncl a)) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ₂ : ℝ × ℝ → ℝ, τ₂ = fun a => T₂ (χ (planeIncl a)) := ⟨_, rfl⟩
  have hχι : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun a : ℝ × ℝ => χ (planeIncl a) :=
    hχloc.contMDiff.comp planeIncl.contDiff.contMDiff
  have hτ₁ : ContDiff ℝ ∞ τ₁ := by
    rw [hτ₁def]
    exact contMDiff_iff_contDiff.1 (hT₁.comp hχι)
  have hτ₂ : ContDiff ℝ ∞ τ₂ := by
    rw [hτ₂def]
    exact contMDiff_iff_contDiff.1 (hT₂.comp hχι)
  have hτ₁app : ∀ a, τ₁ a = T₁ (χ (planeIncl a)) := fun a => by rw [hτ₁def]
  have hτ₂app : ∀ a, τ₂ a = T₂ (χ (planeIncl a)) := fun a => by rw [hτ₂def]
  have hτ : ∀ a : ℝ × ℝ, 2 < ‖planeIncl a‖ → τ₂ a = τ₁ a := by
    intro a ha
    rw [hτ₁app, hτ₂app]
    refine hT _ ?_
    rintro ⟨y, hy, hyx⟩
    rw [hχinj hyx] at hy
    exact absurd (mem_closedBall_zero_iff.1 hy) (not_le.2 ha)
  have hpush := exists_flatten_push hg hg0 hτ₁ hτ₂ hτ
  -- the compact space of the parameters
  have hAc : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hGA : Continuous fun z : ℝ × A => G z.1 z.2 :=
    hGc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => ⟨mem_univ _, z.2.2⟩
  -- the points of the window stay in the chart
  have hK4 : IsCompact {a : ℝ × ℝ | ‖planeIncl a‖ ≤ 4} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le planeIncl.continuous.norm continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 4)).subset fun a ha => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have h0 : ‖planeIncl a 0‖ ≤ ‖planeIncl a‖ := PiLp.norm_apply_le (planeIncl a) 0
    have h1 : ‖planeIncl a 1‖ ≤ ‖planeIncl a‖ := PiLp.norm_apply_le (planeIncl a) 1
    rw [planeIncl_apply_zero] at h0
    rw [planeIncl_apply_one] at h1
    exact ⟨h0.trans ha, h1.trans ha⟩
  have hopen5 : IsOpen (χ '' ball 0 5) := hχloc.isOpenMap _ isOpen_ball
  have hc1 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ {a : ℝ × ℝ | ‖planeIncl a‖ ≤ 4} ×ˢ Icc (0 : ℝ) 1,
      g₀ (v * p.2, p.1) ∈ χ '' ball 0 5 := by
    refine IsCompact.eventually_forall_of_forall_eventually (hK4.prod isCompact_Icc) ?_
    rintro ⟨a, l⟩ ⟨ha, -⟩
    have hcont : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ => g₀ (z.1 * z.2.2, z.2.1) :=
      hg₀.continuous.comp ((continuous_fst.mul continuous_snd.snd).prodMk continuous_snd.fst)
    have hmem : g₀ (0 * l, a) ∈ χ '' ball 0 5 := by
      rw [zero_mul, ← hflat]
      exact ⟨_, mem_ball_zero_iff.2 (lt_of_le_of_lt ha (by norm_num)), rfl⟩
    exact hcont.continuousAt.eventually (hopen5.mem_nhds hmem)
  -- the points outside the window stay outside the support
  obtain ⟨Cfar, hCfardef⟩ : ∃ Cfar : Set A, Cfar = {x : A | G u₀ (x : α) ∉ χ '' ball 0 4} :=
    ⟨_, rfl⟩
  have hopen4 : IsOpen (χ '' ball 0 4) := hχloc.isOpenMap _ isOpen_ball
  have hG0c : Continuous fun x : A => G u₀ x :=
    hGA.comp (continuous_const.prodMk continuous_id)
  have hCfar : IsCompact Cfar := by
    rw [hCfardef]
    exact (hopen4.isClosed_compl.preimage hG0c).isCompact
  have hclosed72 : IsClosed (χ '' closedBall 0 (7 / 2)) :=
    ((isCompact_closedBall 0 (7 / 2)).image hχloc.contMDiff.continuous).isClosed
  have hc2 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ Cfar ×ˢ Icc (0 : ℝ) 1,
      G (u₀ + v * p.2) p.1 ∉ χ '' closedBall 0 (7 / 2) := by
    refine IsCompact.eventually_forall_of_forall_eventually (hCfar.prod isCompact_Icc) ?_
    rintro ⟨x, l⟩ ⟨hx, -⟩
    have hcont : Continuous fun z : ℝ × A × ℝ => G (u₀ + z.1 * z.2.2) z.2.1 :=
      hGA.comp ((continuous_const.add (continuous_fst.mul continuous_snd.snd)).prodMk
        continuous_snd.fst)
    have hmem : G (u₀ + 0 * l) x ∈ (χ '' closedBall 0 (7 / 2))ᶜ := by
      rw [zero_mul, add_zero]
      rw [hCfardef] at hx
      rintro ⟨y, hy, hyx⟩
      exact hx ⟨y, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (by norm_num)), hyx⟩
    exact hcont.continuousAt.eventually (hclosed72.isOpen_compl.mem_nhds hmem)
  filter_upwards [hpush, hc1, hc2] with v hv h1 h2 huv
  obtain ⟨P, D, hPs, hPbij, hPder, hD, hPbd, hPflat, hPpush⟩ := hv
  have hχP_inj : Function.Injective (χ ∘ P) := hχinj.comp hPbij.1
  have hχP_loc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ (χ ∘ P) := fun y =>
    IsLocalDiffeomorphAt.comp I M (isLocalDiffeomorph_of_hasFDerivAt_equiv hPs hPder y)
      (hχloc (P y))
  have hχP_Z : Disjoint (range (χ ∘ P)) Z :=
    hZ.mono_left (range_comp_subset_range P χ)
  -- convexity of the interval of times
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, u₀ + v * t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have e : u₀ + v * t = (1 - t) * u₀ + t * (u₀ + v) := by ring
    rw [e]
    constructor
    · have h3 : 0 ≤ (1 - t) * u₀ := mul_nonneg (by linarith [ht.2]) hu₀.1
      have h4 : 0 ≤ t * (u₀ + v) := mul_nonneg ht.1 huv.1
      linarith
    · have h3 : (1 - t) * u₀ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hu₀.2 (by linarith [ht.2])
      have h4 : t * (u₀ + v) ≤ t * 1 := mul_le_mul_of_nonneg_left huv.2 ht.1
      linarith
  refine isotopyCarriesFixing_of_isCompactIsotopy hχP_inj hχP_loc hD hχP_Z ?_
  intro x hxA
  by_cases hx : G u₀ x ∈ χ '' ball 0 4
  · obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨a, ha, hau⟩ := hsep x hxA ⟨y, hyx⟩
    have hya : y = planeIncl a := hχinj (hyx.trans ha)
    have ha4 : ‖planeIncl a‖ ≤ 4 := by
      rw [← hya]
      exact (mem_ball_zero_iff.1 hy).le
    -- a point of the moving set inside the chart is the chart of its reading
    have key : ∀ t ∈ Icc (0 : ℝ) 1, G (u₀ + v * t) x = χ (g (v * t, a)) := by
      intro t ht
      obtain ⟨y', hy', hy'x⟩ := h1 (a, t) ⟨ha4, ht⟩
      have hy'x' : χ y' = g₀ (v * t, a) := hy'x
      have e : u₀ + v * t - u₀ = v * t := by ring
      rw [hau _ (hmem t ht), e, hgapp, ← hy'x', hκ'5 _ (mem_ball_zero_iff.1 hy').le]
    refine Or.inl ⟨planeIncl a, ?_, ?_⟩
    · have ht : T₁ (G u₀ x) = τ₁ a := by rw [hτ₁app, ha]
      change G (u₀ + v * T₁ (G u₀ x)) x = χ (P (planeIncl a))
      rw [hPflat a ha4, ← ht]
      exact key _ (hT₁01 _)
    · have ht : T₂ (G u₀ x) = τ₂ a := by rw [hτ₂app, ha]
      change G (u₀ + v * T₂ (G u₀ x)) x = χ (P (D 1 (planeIncl a)))
      rw [hPpush a ha4, ← ht]
      exact key _ (hT₂01 _)
  · have hT' : T₂ (G u₀ x) = T₁ (G u₀ x) := by
      refine hT _ ?_
      rintro ⟨y, hy, hyx⟩
      exact hx ⟨y, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (by norm_num)), hyx⟩
    refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : χ (P y) = G (u₀ + v * T₁ (G u₀ x)) x := hyx
      have hfar : (⟨x, hxA⟩ : A) ∈ Cfar := by
        rw [hCfardef]
        exact hx
      refine h2 (⟨x, hxA⟩, T₁ (G u₀ x)) ⟨hfar, hT₁01 _⟩ ?_
      change G (u₀ + v * T₁ (G u₀ x)) x ∈ χ '' closedBall 0 (7 / 2)
      rw [← hyx']
      exact ⟨P y, mem_closedBall_zero_iff.2 (hPbd y (mem_closedBall_zero_iff.1 hy)), rfl⟩
    · rw [hT']

/-- **Isotopy extension near one time, from local flat charts.**  Under the hypotheses of
`Skein.isotopyCarriesFixing_of_charts`, the map of a time `u₀ ∈ [0, 1]` is carried to the map
of every nearby time of `[0, 1]`. -/
theorem eventually_isotopyCarriesFixing [T2Space M] [IsManifold I ∞ M] [TopologicalSpace α]
    {A A₁ : Set α} (hA : IsCompact A) (hA₁ : IsCompact A₁) (hA₁A : A₁ ⊆ A) {G : ℝ → α → M}
    (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A)) {Z : Set M}
    (hstat : ∀ x ∈ A, x ∉ A₁ → ∀ u ∈ Icc (0 : ℝ) 1, G u x = G 0 x) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hchart : ∀ x₀ ∈ A₁, ∃ (χ : E3 → M) (g : ℝ × ℝ × ℝ → M),
      Function.Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ Disjoint (range χ) Z ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g ∧ (∀ a : ℝ × ℝ, χ (planeIncl a) = g (0, a)) ∧
      (∀ x ∈ A, G u₀ x ∈ range χ → ∃ a : ℝ × ℝ, G u₀ x = χ (planeIncl a) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G u x = g (u - u₀, a)) ∧ χ 0 = G u₀ x₀) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      IsotopyCarriesFixing I Z A (G u₀) (G (u₀ + v)) := by
  classical
  have hG0c : ContinuousOn (G u₀) A := by
    have h1 : ContinuousOn (fun x : α => ((u₀, x) : ℝ × α)) A :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hGc.comp h1 fun x hx => ⟨mem_univ _, hx⟩
  -- a chart and a bump function at every point of the moving part
  have key : ∀ c : A₁, ∃ (χ : E3 → M) (g : ℝ × ℝ × ℝ → M) (ρ : M → ℝ),
      Function.Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ Disjoint (range χ) Z ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g ∧ (∀ a : ℝ × ℝ, χ (planeIncl a) = g (0, a)) ∧
      (∀ x ∈ A, G u₀ x ∈ range χ → ∃ a : ℝ × ℝ, G u₀ x = χ (planeIncl a) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G u x = g (u - u₀, a)) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ χ '' closedBall 0 2 → ρ x = 0) ∧ (∀ y : E3, ‖y‖ ≤ 1 → ρ (χ y) = 1) ∧
      χ 0 = G u₀ c := by
    rintro ⟨c, hc⟩
    obtain ⟨χ, g, h1, h2, h3, h4, h5, h6, h7⟩ := hchart c hc
    obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := exists_contMDiff_chartBump (I := I) h1 h2
    exact ⟨χ, g, ρ, h1, h2, h3, h4, h5, h6, hρ1, hρ2, hρ4, hρ3, h7⟩
  choose χ g ρ hχinj hχloc hχZ hg hflat hsep hρs hρ01 hρ0 hρ1 hχ0 using key
  -- a finite subcover of the moving part
  obtain ⟨t, ht⟩ := hA₁.elim_nhdsWithin_subcover'
    (fun c hc => G u₀ ⁻¹' (χ ⟨c, hc⟩ '' ball 0 1))
    (fun c hc => (hG0c.mono hA₁A c hc).preimage_mem_nhdsWithin
      (((hχloc ⟨c, hc⟩).isOpenMap _ isOpen_ball).mem_nhds
        ⟨0, mem_ball_self one_pos, hχ0 ⟨c, hc⟩⟩))
  -- the maps with the time functions of the finite sets of charts
  have step : ∀ s : Finset A₁,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c ∈ s, (1 - ρ c x)) ∧
      (∀ x, (1 - ∏ c ∈ s, (1 - ρ c x)) ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
        IsotopyCarriesFixing I Z A (G u₀)
          (fun x => G (u₀ + v * (1 - ∏ c ∈ s, (1 - ρ c (G u₀ x)))) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun x => ?_, Filter.Eventually.of_forall fun v _ => ?_⟩
      · simp only [Finset.prod_empty, sub_self]
        exact contMDiff_const
      · simp only [Finset.prod_empty, sub_self]
        exact ⟨le_refl 0, zero_le_one⟩
      · simp only [Finset.prod_empty, sub_self, mul_zero, add_zero]
        exact IsotopyCarriesFixing.refl _ _ _
    | insert c s hcs ih =>
      obtain ⟨ihs, ih01, ihev⟩ := ih
      have hprod : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) =
          (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) := by
        intro x
        rw [Finset.prod_insert hcs]
        ring
      have hs' : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) := by
        have e : (fun x => 1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) = fun x =>
            (1 - ∏ c' ∈ s, (1 - ρ c' x)) + ρ c x * (1 - (1 - ∏ c' ∈ s, (1 - ρ c' x))) :=
          funext hprod
        rw [e]
        exact ihs.add ((hρs c).mul (contMDiff_const.sub ihs))
      have h01' : ∀ x, (1 - ∏ c' ∈ insert c s, (1 - ρ c' x)) ∈ Icc (0 : ℝ) 1 := by
        intro x
        rw [hprod]
        obtain ⟨a0, a1⟩ := ih01 x
        obtain ⟨b0, b1⟩ := hρ01 c x
        constructor
        · nlinarith
        · nlinarith
      refine ⟨hs', h01', ?_⟩
      have hstep := isotopyCarriesFixing_step hA hGc hu₀ (hχinj c) (hχloc c) (hχZ c) (hg c)
        (hflat c) (hsep c) ihs hs' ih01 h01' (fun x hx => by rw [hprod, hρ0 c x hx]; ring)
      filter_upwards [ihev, hstep] with v h1 h2 huv
      exact (h1 huv).trans (h2 huv)
  obtain ⟨-, h01, hev⟩ := step t
  filter_upwards [hev] with v hv huv
  refine (hv huv).congr_right fun x hxA => ?_
  by_cases hx₁ : x ∈ A₁
  · obtain ⟨c, hct, hc⟩ := mem_iUnion₂.1 (ht hx₁)
    obtain ⟨y, hy, hyx⟩ := hc
    have hyx' : χ c y = G u₀ x := hyx
    have h1 : ρ c (G u₀ x) = 1 := by
      rw [← hyx']
      exact hρ1 c y (mem_ball_zero_iff.1 hy).le
    have h2 : ∏ c' ∈ t, (1 - ρ c' (G u₀ x)) = 0 :=
      Finset.prod_eq_zero hct (by rw [h1, sub_self])
    change G (u₀ + v * (1 - ∏ c' ∈ t, (1 - ρ c' (G u₀ x)))) x = G (u₀ + v) x
    rw [h2, sub_zero, mul_one]
  · obtain ⟨l0, l1⟩ := h01 (G u₀ x)
    have hmem : u₀ + v * (1 - ∏ c' ∈ t, (1 - ρ c' (G u₀ x))) ∈ Icc (0 : ℝ) 1 := by
      set l := 1 - ∏ c' ∈ t, (1 - ρ c' (G u₀ x)) with hl
      have e : u₀ + v * l = (1 - l) * u₀ + l * (u₀ + v) := by ring
      rw [e]
      constructor
      · have h3 : 0 ≤ (1 - l) * u₀ := mul_nonneg (by linarith) hu₀.1
        have h4 : 0 ≤ l * (u₀ + v) := mul_nonneg l0 huv.1
        linarith
      · have h3 : (1 - l) * u₀ ≤ (1 - l) * 1 := mul_le_mul_of_nonneg_left hu₀.2 (by linarith)
        have h4 : l * (u₀ + v) ≤ l * 1 := mul_le_mul_of_nonneg_left huv.2 l0
        linarith
    change G (u₀ + v * (1 - ∏ c' ∈ t, (1 - ρ c' (G u₀ x)))) x = G (u₀ + v) x
    rw [hstat x hxA hx₁ _ hmem, hstat x hxA hx₁ _ huv]

/-- **Isotopy extension from local flat charts.**  Let `G u`, `u ∈ ℝ`, be a family of maps of a
compact set `A` of parameters into a Hausdorff manifold `M`, continuous in both variables, which
does not move the parameters outside a compact part `A₁` of `A` during the times of `[0, 1]`.
Suppose that around every point `G u₀ x₀`, `u₀ ∈ [0, 1]`, `x₀ ∈ A₁`, there is an injective local
diffeomorphism `χ : ℝ³ → M`, with image disjoint from a set `Z`, in which the set of the time
`u₀` is the plane `z = 0` and moves as a smooth family `g` of maps of the plane prescribes:
`χ (a, 0) = g (0, a)`, and every parameter `x ∈ A` which `G u₀` maps into the image of `χ` names
a point `χ (a, 0)`, with `G u x = g (u - u₀, a)` at all times `u ∈ [0, 1]`.  Then `G 0` is
carried to `G 1` on `A` by an ambient isotopy which fixes every point of `Z` at all times. -/
theorem isotopyCarriesFixing_of_charts [T2Space M] [IsManifold I ∞ M] [TopologicalSpace α]
    {A A₁ : Set α} (hA : IsCompact A) (hA₁ : IsCompact A₁) (hA₁A : A₁ ⊆ A) {G : ℝ → α → M}
    (hGc : ContinuousOn (fun z : ℝ × α => G z.1 z.2) (univ ×ˢ A)) {Z : Set M}
    (hstat : ∀ x ∈ A, x ∉ A₁ → ∀ u ∈ Icc (0 : ℝ) 1, G u x = G 0 x)
    (hchart : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ x₀ ∈ A₁, ∃ (χ : E3 → M) (g : ℝ × ℝ × ℝ → M),
      Function.Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧ Disjoint (range χ) Z ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g ∧ (∀ a : ℝ × ℝ, χ (planeIncl a) = g (0, a)) ∧
      (∀ x ∈ A, G u₀ x ∈ range χ → ∃ a : ℝ × ℝ, G u₀ x = χ (planeIncl a) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G u x = g (u - u₀, a)) ∧ χ 0 = G u₀ x₀) :
    IsotopyCarriesFixing I Z A (G 0) (G 1) := by
  -- around every time the map is carried to the maps of the nearby times
  have hloc : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 →
      IsotopyCarriesFixing I Z A (G u₀) (G u) := by
    intro u₀ hu₀
    have h := eventually_isotopyCarriesFixing hA hA₁ hA₁A hGc hstat hu₀ (hchart u₀ hu₀)
    have ht : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) :=
        (continuous_id.sub continuous_const : Continuous fun u : ℝ => u - u₀).tendsto u₀
      rwa [sub_self] at h1
    filter_upwards [ht.eventually h] with u hu huI
    have e : u₀ + (u - u₀) = u := by ring
    rw [e] at hu
    exact hu huI
  have hsub : Icc (0 : ℝ) 1 ⊆ {u | IsotopyCarriesFixing I Z A (G 0) (G u)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (IsotopyCarriesFixing.refl _ _ _) ?_
    · refine closure_subset_iff_isClosed.1 fun u hu => ?_
      have huI : u ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc hu
      obtain ⟨u', hu'1, hu'2⟩ := (mem_closure_iff_nhds.1 hu) _ (hloc u huI)
      exact ⟨IsotopyCarriesFixing.trans hu'2.1 (hu'1 hu'2.2).symm, huI⟩
    · rintro x ⟨hxS, hxI⟩ y hy
      have hxI' : x ∈ Icc (0 : ℝ) 1 := ⟨hxI.1, hxI.2.le⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hloc x hxI')
      have h1 : x < min (x + ε / 2) (min y 1) := lt_min (by linarith) (lt_min hy hxI.2)
      have h2 : min (x + ε / 2) (min y 1) ≤ y := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min (x + ε / 2) (min y 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have h4 : dist (min (x + ε / 2) (min y 1)) x < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]
        have := min_le_left (x + ε / 2) (min y 1)
        linarith
      exact ⟨_, IsotopyCarriesFixing.trans hxS (hball h4 ⟨by linarith [hxI.1], h3⟩), h1, h2⟩
  exact hsub ⟨zero_le_one, le_refl 1⟩

end Skein
