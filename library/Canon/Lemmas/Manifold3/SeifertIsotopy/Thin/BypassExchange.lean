/-
A bypassed pair of neighbouring segments makes the knot thinner.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Basic

/-!
# A bypass makes the knot thinner

When a low segment of an edge of the band and a high one after it are bypassed by curves of the
band which are monotone in the height, and the edge does not fall all the way from the high segment
to the next copy of the low one, the stretch of the knot under both is replaced by a monotone one.
A minimum and a maximum of the knot disappear and the width drops.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_of_isBypassed`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}

/-- **A bypass makes the knot thinner.** -/
theorem exists_pairWidth_lt_of_isBypassed (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hfin : HasFiniteExtrema (h ∘ γ)) (hsmooth : ContDiff ℝ ∞ (h ∘ a)) {t₀ t₁ e A₁ B₁ A₂ B₂ : ℝ}
    (ht : t₀ ≤ t₁) {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e A₁ B₁ w)
    (hhigh : IsSideArc (fun z => -h (a z)) (-t₁) e A₂ B₂ w')
    (hby : IsBypassed (h ∘ a) (α : ℝ)⁻¹ e A₁ B₁ A₂ B₂)
    (hspan : ¬StrictAntiOn (fun θ => h (a (e, θ))) (Icc B₂ (A₁ + (α : ℝ)⁻¹)))
    (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ range (h ∘ γ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ)) ∧
        ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  set lam := (α : ℝ)⁻¹
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hlam : 0 < lam := inv_pos.2 hα
  obtain ⟨μ, hμ₀⟩ := B.exists_edgeLine hlow.edge_eq
  have hμ : ∀ u, a (e, lam * u + μ) = γ u := hμ₀
  have hper : ∀ θ, h (a (e, θ + lam)) = h (a (e, θ)) := fun θ => by
    have h1 : θ = lam * ((θ - μ) * α) + μ := by
      simp only [lam]
      field_simp
      ring
    conv_rhs => rw [h1, hμ]
    rw [show θ + lam = lam * ((θ - μ) * α + 1) + μ by linear_combination h1, hμ, B.knot_period]
  obtain ⟨αl, βr, hαA, hBβ, hle, hanti₁, hanti₂, hval, -, hcurve⟩ := hby.bypass
  have hlt : βr < αl + lam := by
    refine hle.lt_of_ne fun heq => hspan ?_
    have h1 : StrictAntiOn (fun θ => h (a (e, θ))) (Icc βr (A₁ + lam)) := fun x hx y hy hxy => by
      have h2 := hanti₁ (a := x - lam) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (b := y - lam)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
      simp only [comp_apply] at h2
      show h (a (e, y)) < h (a (e, x))
      rw [← sub_add_cancel x lam, ← sub_add_cancel y lam, hper, hper]
      exact h2
    rw [← Icc_union_Icc_eq_Icc hBβ.le (show βr ≤ A₁ + lam by linarith)]
    exact hanti₂.union h1 (isGreatest_Icc hBβ.le) (isLeast_Icc (by linarith))
  set ρ := (αl + lam - βr) / 5 with hρdef
  have hρ : 0 < ρ := by linarith
  obtain ⟨γ₀, v₁, v₂, η₀, hv₁, hv₂, hvA, hvB, -, hη₀, hγ₀, hfix₀, hin₀, hd₀, hinj₀, -, hneg₀⟩ :=
    hcurve ρ hρ
  set η := min η₀ ρ
  have hη : 0 < η := lt_min hη₀ hρ
  have hη1 : η ≤ η₀ := min_le_left _ _
  have hη2 : η ≤ ρ := min_le_right _ _
  set L : ℝ → ℝ × ℝ := fun u => (e, lam * u + μ)
  set c : ℝ → ℝ × ℝ := fun u => γ₀ (lam * u + μ)
  set par : ℝ → ℝ := fun θ => (θ - μ) * α
  have hpar : ∀ θ, lam * par θ + μ = θ := fun θ => by
    simp only [par, lam]
    field_simp
    ring
  have hmem : ∀ x y u, u ∈ Ioo (par x) (par y) ↔ lam * u + μ ∈ Ioo x y := fun x y u => by
    have h1 := hpar x
    have h2 := hpar y
    constructor <;> intro hu
    · exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hmemI : ∀ x y u, u ∈ Icc (par x) (par y) ↔ lam * u + μ ∈ Icc x y := fun x y u => by
    have h1 := hpar x
    have h2 := hpar y
    constructor <;> intro hu
    · exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  set u₀ := par (v₁ - η)
  have hwin : par (v₂ + η) < u₀ + 1 := by
    have h1 : (v₂ - v₁ + 2 * η) * α < 1 := by
      calc (v₂ - v₁ + 2 * η) * α < lam * α := by
            refine mul_lt_mul_of_pos_right ?_ hα
            linarith [(abs_lt.1 hv₁).1, (abs_lt.1 hv₂).2]
        _ = 1 := inv_mul_cancel₀ hα.ne'
    simp only [u₀, par]
    linarith
  set O := Ioo (par (v₁ - η)) (par (v₂ + η))
  set K := Icc (par v₁) (par v₂)
  have hKO : K ⊆ O := fun u hu => (hmem _ _ u).2
    ⟨by linarith [((hmemI _ _ u).1 hu).1], by linarith [((hmemI _ _ u).1 hu).2]⟩
  have hOw : O ⊆ Ioo u₀ (u₀ + 1) := fun u hu => ⟨hu.1, hu.2.trans hwin⟩
  have hcl : closure (Ioo (par v₁) (par v₂)) ⊆ K :=
    closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hO0 : ∀ u ∈ O, lam * u + μ ∈ Ioo (v₁ - η₀) (v₂ + η₀) := fun u hu =>
    ⟨by linarith [((hmem _ _ u).1 hu).1], by linarith [((hmem _ _ u).1 hu).2]⟩
  have hline : ∀ u : ℝ, HasDerivAt (fun r => lam * r + μ) lam u := fun u => by
    simpa using ((hasDerivAt_id u).const_mul lam).add_const μ
  have hcd : ∀ u, HasDerivAt c (lam • deriv γ₀ (lam * u + μ)) u := fun u =>
    ((hγ₀.differentiable (by simp) _).hasDerivAt.scomp u (hline u))
  have hfix : ∀ u ∈ O, u ∉ Ioo (par v₁) (par v₂) → c u = L u := fun u hu hu' =>
    hfix₀ _ (hO0 u hu) fun hm => hu' ((hmem _ _ u).2 hm)
  obtain ⟨f, hf, hfO, hfout⟩ := B.exists_isotopic_replace o (N := Ioo (par v₁) (par v₂)) isOpen_Ioo
    (isCompact_Icc.of_isClosed_subset isClosed_closure hcl) (hcl.trans hKO) hOw (L := L) (c := c)
    (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
    (hγ₀.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
    (fun u _ => hlow.edge_eq) (fun u _ => hμ u) hfix
    (fun u hu => hin₀ _ ((hmem _ _ u).1 hu))
    (fun u hu r hr k he => by
      have := hinj₀ _ ((hmem _ _ u).1 hu) _ ((hmem _ _ r).1 hr) k he
      exact mul_left_cancel₀ hlam.ne' (add_right_cancel this))
    (fun u hu => by
      rw [(hcd u).deriv]
      exact smul_ne_zero hlam.ne' (hd₀ _ (hO0 u hu)))
  refine ⟨f, hf, ?_⟩
  have hgp : Periodic (h ∘ γ) 1 := B.knot_period.comp h
  have hg'p : Periodic (h ∘ f ∘ γ) 1 := (B.knot_period.comp f).comp h
  have hfall : ∀ u ∈ K, deriv (h ∘ f ∘ γ) u < 0 := fun u hu => by
    have he : (h ∘ f ∘ γ) =ᶠ[𝓝 u] fun r => (h ∘ a) (γ₀ (lam * r + μ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hKO hu)] with r hr
      show h (f (γ r)) = h (a (c r))
      rw [hfO r hr]
    have hd : HasDerivAt (fun r => (h ∘ a) (γ₀ (lam * r + μ)))
        (deriv (fun x => (h ∘ a) (γ₀ x)) (lam * u + μ) * lam) u :=
      ((hsmooth.comp hγ₀).differentiable (by simp) _).hasDerivAt.comp u (hline u)
    rw [he.deriv_eq, hd.deriv]
    exact mul_neg_of_neg_of_pos (hneg₀ _ ((hmemI _ _ u).1 hu)) hlam
  obtain ⟨x, hx, hxt, hxmin⟩ := hlow.exists_minimum hsmooth hlam (hpar A₁) (hpar B₁)
  obtain ⟨y, hy, hyt, hymax⟩ := hhigh.exists_minimum hsmooth.neg hlam (hpar A₂) (hpar B₂)
  change h (a (e, lam * x + μ)) < t₀ at hxt
  change IsLocalMin (fun u => h (a (e, lam * u + μ))) x at hxmin
  simp only [hμ] at hxt hxmin
  simp only [hμ] at hyt hymax
  have hymax' : IsLocalMax (h ∘ γ) y := by
    have h1 := hymax.neg
    simp only [neg_neg] at h1
    exact h1
  have hgap := hby.gap
  have hxK : x ∈ K := (hmemI _ _ x).2
    ⟨by linarith [((hmem _ _ x).1 hx).1], by linarith [((hmem _ _ x).1 hx).2, hhigh.lt]⟩
  have hyK : y ∈ K := (hmemI _ _ y).2
    ⟨by linarith [((hmem _ _ y).1 hy).1, hlow.lt], by linarith [((hmem _ _ y).1 hy).2]⟩
  refine ⟨?_, fun r => ?_⟩
  swap
  · -- the knot stays at its heights on the band
    set u := inWindow u₀ r with hu
    have huI : u ∈ Ico u₀ (u₀ + 1) := inWindow_mem u₀ r
    rw [← apply_inWindow B.knot_period u₀ r, ← hu]
    have hedge : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ v) ≠ 0 := fun v => by
      rw [← hμ v]
      exact hcrit _ ((abs_eq zero_le_one).2 hlow.edge_eq).le ⟨v, (congrArg h (hμ v)).symm⟩
    have hconn : OrdConnected (range (h ∘ γ)) :=
      (isPreconnected_range ((hsmooth.continuous.comp ((continuous_const (y := e)).prodMk
        ((continuous_const.mul continuous_id).add (continuous_const (y := μ))))).congr
          fun v => congrArg h (hμ v))).ordConnected
    by_cases huO : u ∈ O
    swap
    · rw [hfout u huI huO]
      exact hedge u
    rw [hfO u huO]
    by_cases hK : u ∈ K
    swap
    · rw [hfix u huO fun hm => hK (Ioo_subset_Icc_self hm)]
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a (e, lam * u + μ)) ≠ 0
      rw [hμ]
      exact hedge u
    have hstrip : |(c u).1| ≤ 1 := by
      by_cases hm : u ∈ Ioo (par v₁) (par v₂)
      · exact (hin₀ _ ((hmem _ _ u).1 hm)).le
      · rw [hfix u huO hm]
        exact ((abs_eq zero_le_one).2 hlow.edge_eq).le
    have hcont : Continuous fun v => h (a (c v)) :=
      hsmooth.continuous.comp (hγ₀.continuous.comp ((continuous_const.mul continuous_id).add
        continuous_const))
    have hanti : StrictAntiOn (fun v => h (a (c v))) K := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun v hv => ?_
      have he : (fun v => h (a (c v))) =ᶠ[𝓝 v] h ∘ f ∘ γ := by
        filter_upwards [isOpen_Ioo.mem_nhds (hKO (interior_subset hv))] with w hw
        show h (a (c w)) = h (f (γ w))
        rw [hfO w hw]
      rw [he.deriv_eq]
      exact hfall v (interior_subset hv)
    have hend : ∀ v ∈ K, v ∉ Ioo (par v₁) (par v₂) → h (a (c v)) ∈ range (h ∘ γ) :=
      fun v hv hv' => by
        rw [hfix v (hKO hv) hv']
        exact ⟨v, (congrArg h (hμ v)).symm⟩
    have hle : par v₁ ≤ par v₂ := hK.1.trans hK.2
    exact hcrit _ hstrip (hconn.out (hend _ (right_mem_Icc.2 hle) fun hm => lt_irrefl _ hm.2)
      (hend _ (left_mem_Icc.2 hle) fun hm => lt_irrefl _ hm.1)
      ⟨hanti.antitoneOn hK (right_mem_Icc.2 hle) hK.2,
        hanti.antitoneOn (left_mem_Icc.2 hle) hK hK.1⟩)
  refine pairWidth_lt_of_eq_off hfin hgp hg'p isCompact_Icc
    ((hKO.trans hOw).trans Ioo_subset_Ico_self) (fun u hu huK => ?_) hxK hyK hxmin hymax'
    (show h (γ x) ≤ h (γ y) by linarith) (m := x) (n := y)
    (fun u hu hl => absurd hl.deriv_eq_zero (hfall u hu).ne)
    (fun u hu hl => absurd hl.deriv_eq_zero (hfall u hu).ne)
    fun hl _ => absurd hl.deriv_eq_zero (hfall x hxK).ne
  show h (f (γ u)) = h (γ u)
  by_cases huO : u ∈ O
  · rw [hfO u huO, hfix u huO fun hm => huK (Ioo_subset_Icc_self hm)]
    exact congrArg h (hμ u)
  · rw [hfout u hu huO]

end Manifold3.SeifertIsotopy.Thin
