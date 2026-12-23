/-
The half-twist number of a regular band germ is local: it is not changed when the germ is
replaced, away from a region without vertical points, by a germ with the same cores and the
same tangent planes.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.HalfTwistLocal

/-!
# Locality of the half-twist number

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, and let `g`, `g'`
be regular band germs in `M` which have no vertical points over a subset `U` of the surface.
Suppose that away from `U` the two germs are the same up to the parameters: near every
parameter of a core of `g'` whose shadow is not in `U` the germ `g'` is a germ of `g` run
through lengthwise by a function with nonzero derivative, and every point of a core of `g`
whose shadow is not in `U` is a point of a core of `g'`.  Then the vertical points of `g'`
correspond, through their core points, to the vertical points of `g`, corresponding vertical
points have the same sign, and so the two germs have the same half-twist number.

This is the form in which the half-twist number is compared for framed links which differ only
inside a ball over which their bands are flat: the three links of a skein triple, or a link and
its union with a trivial component.

## Main results

* `Skein.Fibred.range_mfderiv_eq_of_eventuallyEq_comp`,
  `Skein.Fibred.eventually_sameFraming_of_eventually_eq_comp`: a band which near a point of its
  core is another band with the parameters changed has, near the parameter, the same core up to
  the change of the parameter and the same tangent planes.
* `Skein.Fibred.IsHalfTwistNumber.eq_of_eventually_sameFraming`: locality, when the germs agree
  to first order along the cores away from `U`.
* `Skein.Fibred.IsHalfTwistNumber.eq_of_eventually_eq_comp`: locality, when away from `U` the germ
  `g'` is `g` with the parameters changed by `q ↦ (θ q.1, ε * q.2)`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

omit [IsManifold I ∞ M] in
/-- If a map of the strip to `M` agrees near a point with another one composed with a map of
the strip whose derivative at the point is surjective, the two maps have the same tangent plane
at corresponding points. -/
theorem range_mfderiv_eq_of_eventuallyEq_comp {b b' : ℝ × ℝ → M} {Φ : ℝ × ℝ → ℝ × ℝ}
    {x y : ℝ × ℝ} (hy : Φ x = y) (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I b y)
    (hΦ : DifferentiableAt ℝ Φ x) (hsurj : Surjective (fderiv ℝ Φ x))
    (h : b' =ᶠ[𝓝 x] fun q => b (Φ q)) :
    LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I b' x).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I b y).toLinearMap := by
  subst hy
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I b' x = mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => b (Φ q)) x :=
    h.mfderiv_eq
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => b (Φ q)) x =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (Φ x)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ x) :=
    mfderiv_comp x hb hΦ.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h2
  have key : ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I b' x w : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I b (Φ x) (fderiv ℝ Φ x w) :=
    fun w => DFunLike.congr_fun (h1.trans h2) w
  refine SetLike.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fderiv ℝ Φ x w, (key w).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨w, key w⟩

section Comp

variable {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
/-- If near a point of its core the band `g' j` is the band `g i` run through by
`q ↦ (θ q.1, ε * q.2)`, where `θ` is smooth with nonzero derivative and `ε ≠ 0`, then near the
parameter of this point the two bands have the same core, up to the change `θ` of the parameter,
and the same tangent planes along it. -/
theorem eventually_sameFraming_of_eventually_eq_comp
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) {i : Fin n} {j : Fin n'} {θ : ℝ → ℝ}
    {ε s : ℝ} (hθ : ContDiffAt ℝ ∞ θ s) (hθ' : deriv θ s ≠ 0) (hε : ε ≠ 0)
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), g' j q = g i (θ q.1, ε * q.2)) :
    (∀ᶠ r in 𝓝 s, DifferentiableAt ℝ θ r) ∧ (∀ᶠ r in 𝓝 s, deriv θ r ≠ 0) ∧
      (∀ᶠ r in 𝓝 s, g i (θ r, 0) = g' j (r, 0)) ∧
      ∀ᶠ r in 𝓝 s, LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (θ r, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' j) (r, 0)).toLinearMap := by
  have hθ2 : ContDiffAt ℝ 2 θ s := hθ.of_le (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ᶠ r in 𝓝 s, DifferentiableAt ℝ θ r := by
    filter_upwards [hθ2.eventually (by simp)] with r hr
    exact hr.differentiableAt (by norm_num)
  have hcd : ContinuousAt (deriv θ) s := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ θ) s := hθ2.fderiv_right (by norm_num)
    have h2 : ContinuousAt (fun r => fderiv ℝ θ r 1) s :=
      h1.continuousAt.clm_apply continuousAt_const
    have h3 : (fun r => fderiv ℝ θ r 1) = deriv θ := funext fun r => fderiv_apply_one_eq_deriv
    rwa [h3] at h2
  have hd' : ∀ᶠ r in 𝓝 s, deriv θ r ≠ 0 := hcd.eventually_ne hθ'
  have hc : ContinuousAt (fun r : ℝ => ((r, 0) : ℝ × ℝ)) s := by fun_prop
  have hcore : ∀ᶠ r in 𝓝 s, g i (θ r, 0) = g' j (r, 0) := by
    filter_upwards [hc.eventually h] with r hr
    rw [hr, mul_zero]
  have hev : ∀ᶠ r in 𝓝 s, ∀ᶠ q in 𝓝 ((r, 0) : ℝ × ℝ), g' j q = g i (θ q.1, ε * q.2) :=
    hc.eventually h.eventually_nhds
  refine ⟨hd, hd', hcore, ?_⟩
  filter_upwards [hd, hd', hev] with r hr hr' hevr
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => θ q.1) (deriv θ r • ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((r, 0) : ℝ × ℝ) :=
    hr.hasDerivAt.comp_hasFDerivAt ((r, 0) : ℝ × ℝ) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ε * q.2) (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((r, 0) : ℝ × ℝ) :=
    (hasFDerivAt_snd (p := ((r, 0) : ℝ × ℝ))).const_mul ε
  have hΦd := h1.prodMk h2
  have hsurj : Surjective (fderiv ℝ (fun q : ℝ × ℝ => (θ q.1, ε * q.2)) (r, 0)) := by
    rw [hΦd.fderiv]
    intro v
    refine ⟨(v.1 / deriv θ r, v.2 / ε), ?_⟩
    ext <;> simp <;> field_simp
  exact (range_mfderiv_eq_of_eventuallyEq_comp (I := I) (b := g i) (b' := g' j)
    (Φ := fun q : ℝ × ℝ => (θ q.1, ε * q.2)) (x := (r, 0)) (y := (θ r, 0)) (by simp)
    ((hg i).mdifferentiableAt (by simp)) hΦd.differentiableAt hsurj hevr).symm

end Comp


/-! ### The half-twist number -/

/-- **The half-twist number is local (first-order form).**  Let `g`, `g'` be regular band germs
without vertical points over the subset `U` of the surface, such that near every parameter of a
core of `g'` whose shadow is not in `U` the germ `g'` has the same core as a germ of `g`, up to
a change of the parameter with nonzero derivative, and the same tangent planes along it, and
such that every point of a core of `g` whose shadow is not in `U` is a point of a core of `g'`.
Then `g` and `g'` have the same half-twist number. -/
theorem IsHalfTwistNumber.eq_of_eventually_sameFraming {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M}
    {g' : Fin n' → ℝ × ℝ → M} (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g')
    {U : Set F} (hU : ∀ i s, p (g i (s, 0)) ∈ U → ¬ IsVerticalAt o p g i s)
    (hU' : ∀ i s, p (g' i (s, 0)) ∈ U → ¬ IsVerticalAt o p g' i s)
    (hloc : ∀ i s, p (g' i (s, 0)) ∉ U → ∃ (i₀ : Fin n) (θ : ℝ → ℝ),
      (∀ᶠ r in 𝓝 s, DifferentiableAt ℝ θ r) ∧ (∀ᶠ r in 𝓝 s, deriv θ r ≠ 0) ∧
      (∀ᶠ r in 𝓝 s, g i₀ (θ r, 0) = g' i (r, 0)) ∧
      ∀ᶠ r in 𝓝 s, LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i₀) (θ r, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' i) (r, 0)).toLinearMap)
    (hsurj : ∀ i s, p (g i (s, 0)) ∉ U → ∃ i' s', g' i' (s', 0) = g i (s, 0))
    {k k' : ℤ} (hk : IsHalfTwistNumber o p g k) (hk' : IsHalfTwistNumber o p g' k') :
    k = k' := by
  obtain ⟨V, τ, hV, hτ, rfl⟩ := hk
  obtain ⟨V', τ', hV', hτ', rfl⟩ := hk'
  have hsm := hg.1.1
  have hsm' := hg'.1.1
  have hper := hg.1.2.1
  have hper' := hg'.1.2.1
  have hinjg := hg.1.2.2.1
  have hinjg' := hg'.1.2.2.1
  have hsep := hg.1.2.2.2.1
  have hsep' := hg'.1.2.2.2.1
  have hint' := hg'.1.2.2.2.2
  choose i₀ θ hθd hθ' hcore hplane using hloc
  have hfract : ∀ u : ℝ, Int.fract u = u + ((-⌊u⌋ : ℤ) : ℝ) := fun u => by
    rw [Int.fract]
    push_cast
    ring
  have hout : ∀ i s, IsVerticalAt o p g i s → p (g i (s, 0)) ∉ U :=
    fun i s hv hin => hU i s hin hv
  have hout' : ∀ i s, IsVerticalAt o p g' i s → p (g' i (s, 0)) ∉ U :=
    fun i s hv hin => hU' i s hin hv
  -- the local correspondence of the vertical points
  have hvert : ∀ i s (h : p (g' i (s, 0)) ∉ U),
      IsVerticalAt o p g (i₀ i s h) (θ i s h s) ↔ IsVerticalAt o p g' i s := fun i s h =>
    isVerticalAt_reparam_iff hsm' hsm i (i₀ i s h) (hθd i s h) (hθ' i s h) (hcore i s h)
      (hint' i s) (hplane i s h) (hinjg' i s) (Eventually.of_forall fun r => hinjg _ _)
  have hvertf : ∀ i s (h : p (g' i (s, 0)) ∉ U),
      IsVerticalAt o p g (i₀ i s h) (Int.fract (θ i s h s)) ↔ IsVerticalAt o p g' i s := by
    intro i s h
    rw [hfract, isVerticalAt_add_intCast _ (hper _)]
    exact hvert i s h
  have hpt : ∀ i s (h : p (g' i (s, 0)) ∉ U), g (i₀ i s h) (θ i s h s, 0) = g' i (s, 0) :=
    fun i s h => (hcore i s h).self_of_nhds
  have hptf : ∀ i s (h : p (g' i (s, 0)) ∉ U),
      g (i₀ i s h) (Int.fract (θ i s h s), 0) = g' i (s, 0) := by
    intro i s h
    rw [hfract, apply_add_int_of_periodic (hper _)]
    exact hpt i s h
  symm
  refine Finset.sum_bij (fun x hx => (i₀ x.1 x.2 (hout' x.1 x.2 ((hV' x).1 hx).2),
    Int.fract (θ x.1 x.2 (hout' x.1 x.2 ((hV' x).1 hx).2) x.2))) ?_ ?_ ?_ ?_
  · -- the map goes into the vertical points of `g`
    intro x hx
    exact (hV _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (hvertf _ _ _).2 ((hV' x).1 hx).2⟩
  · -- it is injective
    rintro ⟨i₁, s₁⟩ hx₁ ⟨i₂, s₂⟩ hx₂ heq
    have ha := hout' i₁ s₁ ((hV' _).1 hx₁).2
    have hb := hout' i₂ s₂ ((hV' _).1 hx₂).2
    have hi : i₀ i₁ s₁ ha = i₀ i₂ s₂ hb := congrArg Prod.fst heq
    have hf : Int.fract (θ i₁ s₁ ha s₁) = Int.fract (θ i₂ s₂ hb s₂) := congrArg Prod.snd heq
    have h3 : g (i₀ i₁ s₁ ha) (Int.fract (θ i₁ s₁ ha s₁), 0) =
        g (i₀ i₂ s₂ hb) (Int.fract (θ i₂ s₂ hb s₂), 0) := by rw [hi, hf]
    have h4 : g' i₁ (s₁, 0) = g' i₂ (s₂, 0) :=
      ((hptf i₁ s₁ ha).symm.trans h3).trans (hptf i₂ s₂ hb)
    obtain ⟨h12, m, hm⟩ := hsep' i₁ i₂ s₁ s₂ h4
    subst h12
    have hs₁ := ((hV' _).1 hx₁).1
    have hs₂ := ((hV' _).1 hx₂).1
    have hm0 : m = 0 := by
      have h5 : (m : ℝ) < 1 := by linarith [hs₁.1, hs₂.2]
      have h6 : (-1 : ℝ) < m := by linarith [hs₁.2, hs₂.1]
      have h7 : m < 1 := by exact_mod_cast h5
      have h8 : -1 < m := by exact_mod_cast h6
      omega
    rw [hm0] at hm
    simp only [Int.cast_zero, add_zero] at hm
    rw [hm]
  · -- it is surjective
    rintro ⟨j, u⟩ hy
    have hy' := (hV _).1 hy
    have hju := hout j u hy'.2
    obtain ⟨i', s', hs'⟩ := hsurj j u hju
    have hs'' : g' i' (Int.fract s', 0) = g j (u, 0) := by
      rw [hfract, apply_add_int_of_periodic (hper' i')]
      exact hs'
    have hnot : p (g' i' (Int.fract s', 0)) ∉ U := by
      rw [hs'']
      exact hju
    obtain ⟨hij, z, hz⟩ := hsep _ _ _ _ ((hpt i' (Int.fract s') hnot).trans hs'')
    have hv' : IsVerticalAt o p g' i' (Int.fract s') := by
      rw [← hvert i' (Int.fract s') hnot, hij]
      have h1 : IsVerticalAt o p g j (θ i' (Int.fract s') hnot (Int.fract s') + z) := by
        rw [← hz]
        exact hy'.2
      rwa [isVerticalAt_add_intCast _ (hper _)] at h1
    refine ⟨(i', Int.fract s'),
      (hV' _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hv'⟩, ?_⟩
    have h2 : θ i' (Int.fract s') hnot (Int.fract s') = u - z := by linarith
    have h3 : Int.fract (θ i' (Int.fract s') hnot (Int.fract s')) = u := by
      rw [h2, Int.fract_sub_intCast, Int.fract_eq_self.2 hy'.1]
    exact Prod.ext hij h3
  · -- corresponding vertical points have the same sign
    rintro ⟨i, s⟩ hx
    have hx' := (hV' _).1 hx
    have hnot := hout' i s hx'.2
    obtain ⟨e, ψ, hch, hsrc⟩ := hp (g' i (s, 0)) (hint' i s)
    have hr := hch.mem_range _ (hint' i s) hsrc
    obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hx'.2
    have h0 : twistDet p e g' i s = 0 :=
      h₁.twistDet_eq_zero_of_twistDet_eq_zero hch hsm' i (h₁.mem_range _ (hint' i s) hsrc₁)
        hr h0₁
    have hne : deriv (fun s => e (p (g' i (s, 0)))) s ≠ 0 :=
      hg'.2.1.1 e ψ hch i s (Set.mem_univ _) hsrc
    have hmem : (i₀ i s hnot, Int.fract (θ i s hnot s)) ∈ V :=
      (hV _).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hvertf i s hnot).2 hx'.2⟩
    have hsrc' : p (g (i₀ i s hnot) (Int.fract (θ i s hnot s), 0)) ∈ e.source := by
      rw [hptf i s hnot]
      exact hsrc
    rw [hτ' (i, s) hx e ψ hch hsrc, hτ _ hmem e ψ hch hsrc']
    simp only
    rw [hfract, twistSign_add_intCast _ (hper _)]
    exact (hch.twistSign_reparam hsm' hsm i (i₀ i s hnot) (hθd i s hnot) (hθ' i s hnot)
      (hcore i s hnot) hr (hplane i s hnot) (hinjg' i s)
      (Eventually.of_forall fun r => hinjg _ _) h0 hne).symm

/-- **The half-twist number is local.**  Let `g`, `g'` be regular band germs without vertical
points over the subset `U` of the surface, which away from `U` are the same germs up to the
parameters: near every parameter of a core of `g'` whose shadow is not in `U` the germ `g'` is
a germ of `g` run through lengthwise by a function with nonzero derivative, with the transverse
parameter kept or reversed, and every point of a core of `g` whose shadow is not in `U` is a
point of a core of `g'`.  Then `g` and `g'` have the same half-twist number. -/
theorem IsHalfTwistNumber.eq_of_eventually_eq_comp {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n n' : ℕ} {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M}
    (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g') {U : Set F}
    (hU : ∀ i s, p (g i (s, 0)) ∈ U → ¬ IsVerticalAt o p g i s)
    (hU' : ∀ i s, p (g' i (s, 0)) ∈ U → ¬ IsVerticalAt o p g' i s)
    (hloc : ∀ i s, p (g' i (s, 0)) ∉ U → ∃ (i₀ : Fin n) (θ : ℝ → ℝ) (ε : ℝ), |ε| = 1 ∧
      ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
      ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), g' i q = g i₀ (θ q.1, ε * q.2))
    (hsurj : ∀ i s, p (g i (s, 0)) ∉ U → ∃ i' s', g' i' (s', 0) = g i (s, 0))
    {k k' : ℤ} (hk : IsHalfTwistNumber o p g k) (hk' : IsHalfTwistNumber o p g' k') :
    k = k' := by
  refine hk.eq_of_eventually_sameFraming hp hg hg' hU hU' (fun i s h => ?_) hsurj hk'
  obtain ⟨i₀, θ, ε, hε, hθ, hθ', hev⟩ := hloc i s h
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  exact ⟨i₀, θ, eventually_sameFraming_of_eventually_eq_comp hg.1.1 hθ hθ' hε0 hev⟩

end Skein.Fibred
