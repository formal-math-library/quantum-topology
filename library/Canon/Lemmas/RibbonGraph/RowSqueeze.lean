/-
Maps of space that squeeze a row of vertical lines into a small box.
-/
import Canon.Lemmas.RibbonGraph.Surface.SquareTube
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Squeezing a row of vertical lines

A compactly supported diffeomorphism of space is the homothety of small ratio `e` about the centre
of the cube on the part of the cube away from the sides, and bends the vertical lines over the
middle line of the square towards each other.  A second diffeomorphism, fixed outside a thin box
about the segment that the lines cross, bends the lines into the same curves.

## Main definitions

* `RibbonGraphB.cubeScale`: the homothety about the centre of the cube.
* `RibbonGraphB.BendsLines`: a map carries vertical lines to given curves, keeping their framing.

## Main results

* `RibbonGraphB.exists_diffeomorph_of_det3_pos`, `RibbonGraphB.exists_rowSqueeze`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The homothety of ratio `e` about the centre of the cube. -/
def cubeScale (e : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + e • (p - (1 / 2, 1 / 2, 1 / 2))

theorem contDiff_cubeScale (e : ℝ) : ContDiff ℝ ∞ (cubeScale e) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul e)

theorem fderiv_cubeScale (e : ℝ) (p v : ℝ × ℝ × ℝ) : fderiv ℝ (cubeScale e) p v = e • v := by
  show fderiv ℝ (fun p => ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) +
    e • (p - (1 / 2, 1 / 2, 1 / 2))) p v = _
  rw [fderiv_const_add, fderiv_fun_const_smul (by fun_prop), fderiv_sub_const]
  simp

/-- The map carries the vertical line over `a` to the curve `u ↦ (1 / 2, γ a u, u)` at the
height `τ t`, increasingly, and the first coordinate direction to itself. -/
def BendsLines (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ) (γ : ℝ → ℝ → ℝ) (L : Set ℝ) : Prop :=
  ∀ a ∈ L, ∀ t, f (1 / 2, a, t) = (1 / 2, γ a (τ t), τ t) ∧
    (∃ d > (0 : ℝ), fderiv ℝ f (1 / 2, a, t) (0, 0, 1) =
      d • ((0, deriv (γ a) (τ t), 1) : ℝ × ℝ × ℝ)) ∧
    ∃ μ > (0 : ℝ), fderiv ℝ f (1 / 2, a, t) (1, 0, 0) = μ • ((1, 0, 0) : ℝ × ℝ × ℝ)

/-- A map bends lines that near them moves the first coordinate along itself and the second as
the curves say. -/
theorem bendsLines_of_eventually {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    {τ : ℝ → ℝ} (hτ : Differentiable ℝ τ) (hτd : ∀ t, 0 < deriv τ t) {γ : ℝ → ℝ → ℝ}
    (hγ : ∀ a, Differentiable ℝ (γ a)) {X : ℝ → ℝ → ℝ} {L : Set ℝ}
    (hX : ∀ t, X t (1 / 2) = 1 / 2) (hXd : ∀ t, 0 < deriv (X t) (1 / 2))
    (h : ∀ a ∈ L, ∀ t, ∀ᶠ x in 𝓝 (1 / 2 : ℝ), f (x, a, t) = (X t x, γ a (τ t), τ t)) :
    BendsLines f τ γ L := by
  intro a ha t
  have hval : ∀ u, f (1 / 2, a, u) = (1 / 2, γ a (τ u), τ u) := fun u => by
    rw [(h a ha u).self_of_nhds, hX]
  refine ⟨hval t, ⟨deriv τ t, hτd t, ?_⟩, deriv (X t) (1 / 2), hXd t, ?_⟩
  · have h1 : HasDerivAt (fun u => f (1 / 2, a, u))
        (fderiv ℝ f (1 / 2, a, t) (0, 0, 1)) t :=
      (hf _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hasDerivAt_const t a).prodMk (hasDerivAt_id t)))
    have h2 : HasDerivAt (fun u => ((1 / 2 : ℝ), γ a (τ u), τ u))
        (0, deriv (γ a) (τ t) * deriv τ t, deriv τ t) t :=
      (hasDerivAt_const t _).prodMk
        (((hγ a _).hasDerivAt.comp t (hτ t).hasDerivAt).prodMk (hτ t).hasDerivAt)
    rw [← funext hval] at h2
    rw [h1.unique h2]
    simp [mul_comm]
  · have h1 : HasDerivAt (fun x => f (x, a, t)) (fderiv ℝ f (1 / 2, a, t) (1, 0, 0)) (1 / 2) :=
      (hf _).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
        ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ a).prodMk (hasDerivAt_const _ t)))
    have hd : DifferentiableAt ℝ (X t) (1 / 2) :=
      differentiableAt_of_deriv_ne_zero (hXd t).ne'
    have h2 : HasDerivAt (fun x => f (x, a, t)) (deriv (X t) (1 / 2), 0, 0) (1 / 2) :=
      (hd.hasDerivAt.prodMk ((hasDerivAt_const _ _).prodMk
        (hasDerivAt_const _ _))).congr_of_eventuallyEq (h a ha t)
    rw [h1.unique h2]
    simp

/-- An injective map of space with positive determinant that is the identity outside a compact
set is a diffeomorphism. -/
theorem exists_diffeomorph_of_det3_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hinj : Function.Injective f)
    (hd : ∀ x, 0 < det3 (fderiv ℝ f x (1, 0, 0)) (fderiv ℝ f x (0, 1, 0))
      (fderiv ℝ f x (0, 0, 1)))
    {C : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C) (hfix : ∀ x ∉ C, f x = x) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ), ⇑φ = f := by
  have hopen : IsOpenMap f := isOpenMap_iff_nhds_le.2 fun x => by
    set e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
      (injective_of_det3_pos _ (hd x))).toContinuousLinearEquiv
    have hs := hf.contDiffAt.hasStrictFDerivAt (x := x) (by simp)
    have he : (e : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ f x :=
      ContinuousLinearMap.ext fun v => rfl
    rw [← he] at hs
    exact (hs.map_nhds_eq_of_equiv).ge
  have hcl : ∀ x ∈ closure Cᶜ, f x = x :=
    fun x hx => (isClosed_eq hf.continuous continuous_id).closure_subset_iff.2 hfix hx
  have hr : range f = f '' C ∪ closure Cᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ C
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (subset_closure (by rwa [hfix x hx]))
    · rintro (⟨x, -, rfl⟩ | hy)
      · exact mem_range_self x
      · exact ⟨y, hcl y hy⟩
  have hsurj : Function.Surjective f := range_eq_univ.1 <| IsClopen.eq_univ
    ⟨hr ▸ (hC.image hf.continuous).isClosed.union isClosed_closure, hopen.isOpen_range⟩
    (range_nonempty f)
  refine Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf.contMDiff ⟨hinj, hsurj⟩
    fun x => ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨injective_of_det3_pos _ (hd x),
    LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap)
      (injective_of_det3_pos _ (hd x))⟩

section Stages

variable {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ico (0 : ℝ) 1) {a b c : ℝ × ℝ × ℝ}

omit hr hs in
/-- The weight of a stage of a squeeze is smooth. -/
theorem contDiff_squeezeWeight (r s u v u' v' : ℝ) {f g : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => s * plateau r u v (f x) * plateau r u' v' (g x) :=
  (contDiff_const.mul ((contDiff_plateau r u v).comp hf)).mul
    ((contDiff_plateau r u' v').comp hg)

omit hr hs in
/-- The squeeze of the height is smooth. -/
theorem contDiff_squeezeHeight : ContDiff ℝ ∞ (squeezeHeight r a b c s) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_squeezeLine r _ _ _).comp
    ((contDiff_squeezeWeight r s _ _ _ _ contDiff_fst contDiff_snd.fst).prodMk contDiff_snd.snd)))

omit hr hs in
/-- The squeeze of the first coordinate is smooth. -/
theorem contDiff_squeezeFirst : ContDiff ℝ ∞ (squeezeFirst r a b c s) :=
  ((contDiff_squeezeLine r _ _ _).comp
    ((contDiff_squeezeWeight r s _ _ _ _ contDiff_snd.fst contDiff_snd.snd).prodMk
      contDiff_fst)).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)

omit hr hs in
/-- The squeeze of the second coordinate is smooth. -/
theorem contDiff_squeezeSecond : ContDiff ℝ ∞ (squeezeSecond r a b c s) :=
  contDiff_fst.prodMk (((contDiff_squeezeLine r _ _ _).comp
    ((contDiff_squeezeWeight r s _ _ _ _ contDiff_fst contDiff_snd.snd).prodMk
      contDiff_snd.fst)).prodMk contDiff_snd.snd)

/-- A squeeze of the line whose weight does not depend on the moved point increases along it. -/
theorem fderiv_squeeze_pos (hr : 0 < r) {u v e : ℝ} (hu : u ≤ e)
    (hv : e ≤ v) {g : ℝ × ℝ × ℝ → ℝ}
    (hg : Differentiable ℝ g) {x : ℝ × ℝ × ℝ} {line : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ}
    {d : ℝ × ℝ × ℝ} (hline : line t₀ = x) (hd : HasDerivAt line d t₀) {w : ℝ}
    (hw : 0 ≤ w ∧ w < 1) (he : ∀ t, g (line t) = squeezeLine r u v e w t) :
    0 < fderiv ℝ g x d := by
  have h1 : HasDerivAt (fun t => g (line t)) (fderiv ℝ g x d) t₀ :=
    hline ▸ (hg _).hasFDerivAt.comp_hasDerivAt t₀ hd
  rw [funext he] at h1
  rw [← h1.deriv]
  exact deriv_squeezeLine_pos hr hu hv hw.1 hw.2

include hr hs

theorem squeezeHeight_injective (h : a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) :
    Function.Injective (squeezeHeight r a b c s) := by
  intro x y e
  simp only [squeezeHeight, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  rw [h1, h2] at h3
  obtain ⟨w0, w1⟩ := weight_mem hs (r := r) a.1 b.1 a.2.1 b.2.1 y.1 y.2.1
  exact Prod.ext h1 (Prod.ext h2 ((strictMono_squeezeLine hr h.1 h.2 w0 w1).injective h3))

theorem squeezeFirst_injective (h : a.1 ≤ c.1 ∧ c.1 ≤ b.1) :
    Function.Injective (squeezeFirst r a b c s) := by
  intro x y e
  simp only [squeezeFirst, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  rw [h2, h3] at h1
  obtain ⟨w0, w1⟩ := weight_mem hs (r := r) a.2.1 b.2.1 a.2.2 b.2.2 y.2.1 y.2.2
  exact Prod.ext ((strictMono_squeezeLine hr h.1 h.2 w0 w1).injective h1) (Prod.ext h2 h3)

theorem squeezeSecond_injective (h : a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) :
    Function.Injective (squeezeSecond r a b c s) := by
  intro x y e
  simp only [squeezeSecond, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  rw [h1, h3] at h2
  obtain ⟨w0, w1⟩ := weight_mem hs (r := r) a.1 b.1 a.2.2 b.2.2 y.1 y.2.2
  exact Prod.ext h1 (Prod.ext ((strictMono_squeezeLine hr h.1 h.2 w0 w1).injective h2) h3)

theorem det3_squeezeHeight_pos (h : a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (squeezeHeight r a b c s) x (1, 0, 0))
      (fderiv ℝ (squeezeHeight r a b c s) x (0, 1, 0))
      (fderiv ℝ (squeezeHeight r a b c s) x (0, 0, 1)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun x => (squeezeHeight r a b c s x).2.2 with hg
  have hgd : Differentiable ℝ g :=
    (contDiff_squeezeHeight.differentiable (by simp)).snd.snd
  have hF : HasFDerivAt (squeezeHeight r a b c s)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod (fderiv ℝ g x))) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk (hgd x).hasFDerivAt)
  rw [hF.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have := fderiv_squeeze_pos hr h.1 h.2 hgd (x := x) (line := fun t => (x.1, x.2.1, t)) rfl
    ((hasDerivAt_const x.2.2 x.1).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))
    (weight_mem hs (r := r) a.1 b.1 a.2.1 b.2.1 x.1 x.2.1) fun t => rfl
  linarith

theorem det3_squeezeFirst_pos (h : a.1 ≤ c.1 ∧ c.1 ≤ b.1) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (squeezeFirst r a b c s) x (1, 0, 0))
      (fderiv ℝ (squeezeFirst r a b c s) x (0, 1, 0))
      (fderiv ℝ (squeezeFirst r a b c s) x (0, 0, 1)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun x => (squeezeFirst r a b c s x).1 with hg
  have hgd : Differentiable ℝ g := (contDiff_squeezeFirst.differentiable (by simp)).fst
  have hF : HasFDerivAt (squeezeFirst r a b c s)
      ((fderiv ℝ g x).prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    (hgd x).hasFDerivAt.prodMk (hasFDerivAt_snd.fst.prodMk hasFDerivAt_snd.snd)
  rw [hF.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have := fderiv_squeeze_pos hr h.1 h.2 hgd (x := x) (line := fun t => (t, x.2.1, x.2.2)) rfl
    ((hasDerivAt_id x.1).prodMk ((hasDerivAt_const _ x.2.1).prodMk (hasDerivAt_const _ _)))
    (weight_mem hs (r := r) a.2.1 b.2.1 a.2.2 b.2.2 x.2.1 x.2.2) fun t => rfl
  linarith

theorem det3_squeezeSecond_pos (h : a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (squeezeSecond r a b c s) x (1, 0, 0))
      (fderiv ℝ (squeezeSecond r a b c s) x (0, 1, 0))
      (fderiv ℝ (squeezeSecond r a b c s) x (0, 0, 1)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun x => (squeezeSecond r a b c s x).2.1 with hg
  have hgd : Differentiable ℝ g := (contDiff_squeezeSecond.differentiable (by simp)).snd.fst
  have hF : HasFDerivAt (squeezeSecond r a b c s)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((fderiv ℝ g x).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    hasFDerivAt_fst.prodMk ((hgd x).hasFDerivAt.prodMk hasFDerivAt_snd.snd)
  rw [hF.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have := fderiv_squeeze_pos hr h.1 h.2 hgd (x := x) (line := fun t => (x.1, t, x.2.2)) rfl
    ((hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
    (weight_mem hs (r := r) a.1 b.1 a.2.2 b.2.2 x.1 x.2.2) fun t => rfl
  linarith

end Stages

/-- The thin box about the segment crossed by the lines. -/
def rowBox (l δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 2 - δ) (1 / 2 + δ) ×ˢ Icc (1 / 2 - l - δ) (1 / 2 + l + δ) ×ˢ
    Icc (1 / 2 - δ) (1 / 2 + δ)

theorem isCompact_rowBox (l δ : ℝ) : IsCompact (rowBox l δ) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- **The squeeze of a row.** -/
theorem exists_rowSqueeze {η l δ e : ℝ} (hη : 0 < η) (hl : 0 ≤ l) (hηl : η < 1 / 2 - l)
    (hδ' : δ < 1 / 2) (he : 0 < e) (he' : 4 * e < δ) :
    ∃ (A A' : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)) (τ : ℝ → ℝ) (γ : ℝ → ℝ → ℝ),
      (IsCompact K ∧ K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 ∧
        (∀ x ∉ K, A x = x) ∧ ∀ x ∉ rowBox l δ, A' x = x) ∧
      ((∀ x, 0 < det3 (fderiv ℝ A x (1, 0, 0)) (fderiv ℝ A x (0, 1, 0)) (fderiv ℝ A x (0, 0, 1))) ∧
        ∀ x, 0 < det3 (fderiv ℝ A' x (1, 0, 0)) (fderiv ℝ A' x (0, 1, 0))
          (fderiv ℝ A' x (0, 0, 1))) ∧
      (∀ p : ℝ × ℝ × ℝ, p.1 ∈ Ioo η (1 - η) → p.2.1 ∈ Ioo η (1 - η) →
        p.2.2 ∈ Icc (0 : ℝ) 1 → ⇑A =ᶠ[𝓝 p] cubeScale e) ∧
      (BendsLines A τ γ (Icc (1 / 2 - l) (1 / 2 + l)) ∧
        BendsLines A' id γ (Icc (1 / 2 - l) (1 / 2 + l))) ∧
      (StrictMono τ ∧ Continuous τ ∧ τ (-1) = -1 ∧ τ 2 = 2 ∧
        τ 0 = 1 / 2 - e / 2 ∧ τ 1 = 1 / 2 + e / 2) ∧
      ∀ a, ∀ u ∈ Ioo (1 / 2 - 2 * e) (1 / 2 + 2 * e),
        γ a u = 1 / 2 + e * (a - 1 / 2) ∧ deriv (γ a) u = 0 := by
  set r := min (η / 2) (δ / 8) with hrdef
  have hr : 0 < r := lt_min (by linarith) (by linarith [he, he'])
  have hrη : r ≤ η / 2 := min_le_left _ _
  have hrδ : r ≤ δ / 8 := min_le_right _ _
  set s := 1 - e with hsdef
  have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set c₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc₀
  set a₁ : ℝ × ℝ × ℝ := (η, η, -(1 / 4)) with ha₁
  set b₁ : ℝ × ℝ × ℝ := (1 - η, 1 - η, 5 / 4) with hb₁
  set a₂ : ℝ × ℝ × ℝ := (η, η, 1 / 2 - 2 * e) with ha₂
  set b₂ : ℝ × ℝ × ℝ := (1 - η, 1 - η, 1 / 2 + 2 * e) with hb₂
  set a₃ : ℝ × ℝ × ℝ := (1 / 2 - r, 1 / 2 - l, 1 / 2 - 2 * e) with ha₃
  set b₃ : ℝ × ℝ × ℝ := (1 / 2 + r, 1 / 2 + l, 1 / 2 + 2 * e) with hb₃
  have i₁ : a₁.2.2 ≤ c₀.2.2 ∧ c₀.2.2 ≤ b₁.2.2 := by norm_num [ha₁, hb₁, hc₀]
  have i₂ : a₂.1 ≤ c₀.1 ∧ c₀.1 ≤ b₂.1 := by
    simp only [ha₂, hb₂, hc₀]; constructor <;> linarith
  have i₃ : a₂.2.1 ≤ c₀.2.1 ∧ c₀.2.1 ≤ b₂.2.1 := by
    simp only [ha₂, hb₂, hc₀]; constructor <;> linarith
  have i₄ : a₃.2.1 ≤ c₀.2.1 ∧ c₀.2.1 ≤ b₃.2.1 := by
    simp only [ha₃, hb₃, hc₀]; constructor <;> linarith
  set H₁ := squeezeHeight r a₁ b₁ c₀ s with hH₁
  set H₂ := squeezeFirst r a₂ b₂ c₀ s with hH₂
  set H₃ := squeezeSecond r a₂ b₂ c₀ s with hH₃
  set G := squeezeSecond r a₃ b₃ c₀ s with hG
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => H₃ (H₂ (H₁ x)) with hFdef
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_squeezeSecond.comp (contDiff_squeezeFirst.comp contDiff_squeezeHeight)
  have hFi : Function.Injective F := (squeezeSecond_injective hr hs i₃).comp
    ((squeezeFirst_injective hr hs i₂).comp (squeezeHeight_injective hr hs i₁))
  have hFd : ∀ x, 0 < det3 (fderiv ℝ F x (1, 0, 0)) (fderiv ℝ F x (0, 1, 0))
      (fderiv ℝ F x (0, 0, 1)) := fun x => by
    rw [hFdef, fderiv_fun_comp (g := H₃) (f := fun x => H₂ (H₁ x)) x
        (contDiff_squeezeSecond.differentiable (by simp) _)
        ((contDiff_squeezeFirst.differentiable (by simp)).comp
          (contDiff_squeezeHeight.differentiable (by simp)) x),
      fderiv_fun_comp (g := H₂) (f := H₁) x (contDiff_squeezeFirst.differentiable (by simp) _)
        (contDiff_squeezeHeight.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map, det3_map (fderiv ℝ H₂ (H₁ x))]
    exact mul_pos (det3_squeezeSecond_pos hr hs i₃ _)
      (mul_pos (det3_squeezeFirst_pos hr hs i₂ _) (det3_squeezeHeight_pos hr hs i₁ x))
  set K : Set (ℝ × ℝ × ℝ) :=
    Icc (η - r) (1 - η + r) ×ˢ Icc (η - r) (1 - η + r) ×ˢ Icc (-(1 / 2)) (3 / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hFfix : ∀ x ∉ K, F x = x := by
    intro x hx
    simp only [hK, mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with (h | h) | (h | h) | (h | h)
    all_goals
      simp only [hFdef, hH₁, hH₂, hH₃, squeezeSecond, squeezeFirst, squeezeHeight, squeezeLine,
        ha₁, hb₁, ha₂, hb₂]
    · simp [plateau_eq_zero hr (a := η) (b := 1 - η) (t := x.1) (Or.inl (by linarith))]
    · simp [plateau_eq_zero hr (a := η) (b := 1 - η) (t := x.1) (Or.inr (by linarith))]
    · simp [plateau_eq_zero hr (a := η) (b := 1 - η) (t := x.2.1) (Or.inl (by linarith))]
    · simp [plateau_eq_zero hr (a := η) (b := 1 - η) (t := x.2.1) (Or.inr (by linarith))]
    · rw [plateau_eq_zero hr (a := -(1 / 4)) (b := 5 / 4) (t := x.2.2) (Or.inl (by linarith))]
      simp only [mul_zero, zero_mul, sub_zero]
      rw [plateau_eq_zero hr (a := 1 / 2 - 2 * e) (b := 1 / 2 + 2 * e) (t := x.2.2)
        (Or.inl (by linarith))]
      simp
    · rw [plateau_eq_zero hr (a := -(1 / 4)) (b := 5 / 4) (t := x.2.2) (Or.inr (by linarith))]
      simp only [mul_zero, zero_mul, sub_zero]
      rw [plateau_eq_zero hr (a := 1 / 2 - 2 * e) (b := 1 / 2 + 2 * e) (t := x.2.2)
        (Or.inr (by linarith))]
      simp
  have hGfix : ∀ x ∉ rowBox l δ, G x = x := by
    intro x hx
    simp only [rowBox, mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with (h | h) | (h | h) | (h | h)
    all_goals simp only [hG, squeezeSecond, squeezeLine, ha₃, hb₃]
    · rw [plateau_eq_zero hr (a := 1 / 2 - r) (b := 1 / 2 + r) (t := x.1)
        (Or.inl (by linarith))]; simp
    · rw [plateau_eq_zero hr (a := 1 / 2 - r) (b := 1 / 2 + r) (t := x.1)
        (Or.inr (by linarith))]; simp
    · rw [plateau_eq_zero hr (a := 1 / 2 - l) (b := 1 / 2 + l) (t := x.2.1)
        (Or.inl (by linarith))]; simp
    · rw [plateau_eq_zero hr (a := 1 / 2 - l) (b := 1 / 2 + l) (t := x.2.1)
        (Or.inr (by linarith))]; simp
    · rw [plateau_eq_zero hr (a := 1 / 2 - 2 * e) (b := 1 / 2 + 2 * e) (t := x.2.2)
        (Or.inl (by linarith))]; simp
    · rw [plateau_eq_zero hr (a := 1 / 2 - 2 * e) (b := 1 / 2 + 2 * e) (t := x.2.2)
        (Or.inr (by linarith))]; simp
  have hGs : ContDiff ℝ ∞ G := contDiff_squeezeSecond
  obtain ⟨A, hA⟩ := exists_diffeomorph_of_det3_pos hFs hFi hFd hKc hFfix
  obtain ⟨A', hA'⟩ := exists_diffeomorph_of_det3_pos hGs (squeezeSecond_injective hr hs i₄)
    (det3_squeezeSecond_pos hr hs i₄) (isCompact_rowBox l δ) hGfix
  set ζ : ℝ → ℝ := plateau r (1 / 2 - 2 * e) (1 / 2 + 2 * e) with hζ
  set τ : ℝ → ℝ := squeezeLine r (-(1 / 4)) (5 / 4) (1 / 2) s with hτ
  set γ : ℝ → ℝ → ℝ := fun a u => a - s * ζ u * (a - 1 / 2) with hγ
  have hτd : Differentiable ℝ τ := fun t =>
    differentiableAt_of_deriv_ne_zero
      (deriv_squeezeLine_pos hr (by norm_num) (by norm_num) hs.1 hs.2).ne'
  have hγd : ∀ a, Differentiable ℝ (γ a) := fun a =>
    (differentiable_const a).sub (((differentiable_const s).mul
      ((contDiff_plateau r _ _).differentiable (by simp))).mul (differentiable_const _))
  have hζ1 : ∀ u, s * ζ u < 1 ∧ 0 ≤ s * ζ u := fun u =>
    ⟨lt_of_le_of_lt (mul_le_of_le_one_right hs.1 (plateau_le_one _ _ _ _)) hs.2,
      mul_nonneg hs.1 (plateau_nonneg _ _ _ _)⟩
  have hmid : ∀ {u v : ℝ} (w : ℝ), squeezeLine r u v (1 / 2) w (1 / 2) = 1 / 2 := fun w => by
    simp [squeezeLine]
  have hnear : ∀ {ρ : ℝ}, 0 < ρ → ∀ᶠ x in 𝓝 (1 / 2 : ℝ), x ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) :=
    fun hρ => Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨A, A', K, τ, γ, ⟨hKc, ?_, hA ▸ hFfix, hA' ▸ hGfix⟩,
    ⟨hA ▸ hFd, hA' ▸ det3_squeezeSecond_pos hr hs i₄⟩, fun p h1 h2 h3 => ?_, ⟨?_, ?_⟩,
    ⟨strictMono_squeezeLine hr (by norm_num) (by norm_num) hs.1 hs.2,
      hτd.continuous, ?_, ?_, ?_, ?_⟩, fun a u hu => ?_⟩
  · refine prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) (prod_mono
      (Icc_subset_Ioo (by linarith) (by linarith)) (Icc_subset_Ioo (by norm_num) (by norm_num)))
  · rw [hA]
    have hz : p.2.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := ⟨by linarith [h3.1], by linarith [h3.2]⟩
    filter_upwards [((isOpen_Ioo (a := η) (b := 1 - η)).prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
      (⟨h1, h2, hz⟩ : p ∈ Ioo η (1 - η) ×ˢ Ioo η (1 - η) ×ˢ Ioo (-(1 / 4) : ℝ) (5 / 4))]
      with x hx
    obtain ⟨⟨x1, x1'⟩, ⟨x2, x2'⟩, x3, x3'⟩ := hx
    have e1 : H₁ x = (x.1, x.2.1, 1 / 2 + e * (x.2.2 - 1 / 2)) := by
      simp only [hH₁, squeezeHeight, ha₁, hb₁, hc₀]
      rw [plateau_eq_one hr x1.le x1'.le, plateau_eq_one hr x2.le x2'.le,
        squeezeLine_eq hr x3.le x3'.le]
      simp [hsdef]
    have hw : plateau r (1 / 2 - 2 * e) (1 / 2 + 2 * e) (1 / 2 + e * (x.2.2 - 1 / 2)) = 1 :=
      plateau_eq_one hr (by nlinarith) (by nlinarith)
    show H₃ (H₂ (H₁ x)) = _
    rw [e1]
    simp only [hH₂, hH₃, squeezeFirst, squeezeSecond, ha₂, hb₂, hc₀]
    rw [hw, plateau_eq_one hr x2.le x2'.le, squeezeLine_eq hr x1.le x1'.le,
      plateau_eq_one hr (by nlinarith : η ≤ _) (by nlinarith : _ ≤ 1 - η),
      squeezeLine_eq hr x2.le x2'.le]
    ext <;> simp [cubeScale, hsdef]
  · rw [hA]
    refine bendsLines_of_eventually (hFs.differentiable (by simp)) hτd
      (fun t => deriv_squeezeLine_pos hr (by norm_num) (by norm_num) hs.1 hs.2) hγd
      (X := fun t => squeezeLine r η (1 - η) (1 / 2) (s * ζ (τ t))) (fun t => hmid _)
      (fun t => deriv_squeezeLine_pos hr (by linarith) (by linarith) (hζ1 _).2 (hζ1 _).1)
      fun a ha t => ?_
    have ha' : η ≤ a ∧ a ≤ 1 - η := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hx' : ∀ᶠ x in 𝓝 (1 / 2 : ℝ),
        squeezeLine r η (1 - η) (1 / 2) (s * ζ (τ t)) x ∈ Icc η (1 - η) := by
      refine ((contDiff_squeezeLine r η (1 - η) (1 / 2)).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds ?_
      have e0 := hmid (u := η) (v := 1 - η) (s * ζ (τ t))
      exact Icc_mem_nhds (by simp only [Function.comp_apply, id_eq]; rw [e0]; linarith)
        (by simp only [Function.comp_apply, id_eq]; rw [e0]; linarith)
    filter_upwards [hx', hnear (sub_pos.2 (show η < 1 / 2 by linarith [hr]) : 0 < 1 / 2 - η)]
      with x hxm hxn
    show H₃ (H₂ (H₁ (x, a, t))) = _
    simp only [hH₁, hH₂, hH₃, squeezeHeight, squeezeFirst, squeezeSecond, ha₁, hb₁, ha₂, hb₂, hc₀]
    rw [plateau_eq_one hr (by linarith [hxn.1] : η ≤ x) (by linarith [hxn.2] : x ≤ 1 - η),
      plateau_eq_one hr ha'.1 ha'.2, mul_one, mul_one]
    rw [show squeezeLine r (-(1 / 4)) (5 / 4) (1 / 2) s t = τ t from rfl,
      plateau_eq_one hr hxm.1 hxm.2]
    simp only [squeezeLine, plateau_eq_one hr ha'.1 ha'.2, hγ, hζ, mul_one]
  · rw [hA']
    refine bendsLines_of_eventually (hGs.differentiable (by simp)) differentiable_id
      (fun t => by simp) hγd (X := fun _ x => x) (fun _ => rfl) (fun _ => by simp)
      fun a ha t => ?_
    filter_upwards [hnear hr] with x hx
    simp only [hG, squeezeSecond, squeezeLine, ha₃, hb₃, hc₀, id_eq]
    rw [plateau_eq_one hr hx.1 hx.2, plateau_eq_one hr ha.1 ha.2]
    simp [hγ, hζ]
  · exact squeezeLine_eq_self hr (Or.inl (by linarith))
  · exact squeezeLine_eq_self hr (Or.inr (by linarith))
  · rw [hτ, squeezeLine_eq hr (by norm_num) (by norm_num), hsdef]; ring
  · rw [hτ, squeezeLine_eq hr (by norm_num) (by norm_num), hsdef]; ring
  · have hev : γ a =ᶠ[𝓝 u] fun _ => 1 / 2 + e * (a - 1 / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      simp only [hγ, hζ]
      rw [plateau_eq_one hr hv.1.le hv.2.le, hsdef]
      ring
    exact ⟨hev.self_of_nhds, hev.deriv_eq.trans (deriv_const _ _)⟩

end RibbonGraphB

end
