/-
Bands that are graphs over a straight line, in the linear coordinates of a covering.
-/
import Canon.Lemmas.Skein.CoverBand
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Bands that are graphs over a straight line

In the linear coordinates `(x 0, x 1, x 2)` of a covering of a thickened surface by `ℝ³`, with
`x 2` the height, most explicit bands are graphs over a straight horizontal line: the band runs
along a horizontal direction `d`, and its cross-section over the point `t • d` is a segment in
the plane spanned by a second horizontal direction `n` and the vertical direction.  Vertical
bands, flat bands, bands with bumps in the height, staircases, and all straight-line
interpolations between them are of this form.

## Main definitions and results

* `Skein.graphBand d₀ d₁ n₀ n₁ g h α β`: the map
  `(t, s) ↦ t • d + (g t + α * s) • n + (h t + β * s) • e₂`, for `d = (d₀, d₁, 0)`,
  `n = (n₀, n₁, 0)`, `e₂ = (0, 0, 1)`.
* `Skein.isBandFamilyMod_graphBand`: it is a band modulo a subgroup `Γ` of horizontal vectors
  containing `d`, when the cross-sections stay in a slab around the line `ℝ d` which `Γ` meets
  only in the integer multiples of `d`.
* `Skein.contDiff_graphBand_family`: joint smoothness of a family of such bands.
* `Skein.isBandFamilyMod_of_forall_single`: a family of maps is a family of bands modulo `Γ`
  when each map is one and different maps have disjoint images modulo `Γ`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

/-- If a map `f` becomes an injective continuous linear map after composition with a
differentiable map `P`, then the differential of `f` is injective. -/
theorem injective_fderiv_of_comp_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {P : F → G} {L : E →L[ℝ] G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hP : DifferentiableAt ℝ P (f x)) (hL : Function.Injective L) (h : ∀ y, P (f y) = L y) :
    Function.Injective (fderiv ℝ f x) := by
  have hcomp : fderiv ℝ (P ∘ f) x = (fderiv ℝ P (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x hP hf
  have hPL : P ∘ f = L := funext h
  rw [hPL, ContinuousLinearMap.fderiv] at hcomp
  intro v w hvw
  apply hL
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]

/-- A family of maps is a family of bands modulo `Γ` as soon as each map alone is a band modulo
`Γ` and two different maps never take values differing by an element of `Γ` on their strips. -/
theorem isBandFamilyMod_of_forall_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γ : AddSubgroup V} {n : ℕ} {b : Fin n → ℝ × ℝ → V}
    (h1 : ∀ i, IsBandFamilyMod Γ fun _ : Fin 1 => b i)
    (h2 : ∀ i j, i ≠ j → ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) - b j (s', t') ∉ Γ) :
    IsBandFamilyMod Γ b := by
  refine ⟨fun i => (h1 i).1 0, fun i s t => (h1 i).2.1 0 s t,
    fun i s t ht => (h1 i).2.2.1 0 s t ht, fun i j s t s' t' ht ht' hmem => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨-, h3, h4⟩ := (h1 i).2.2.2 0 0 s t s' t' ht ht' hmem
    exact ⟨rfl, h3, h4⟩
  · exact absurd hmem (h2 i j hij s t s' t' ht ht')

/-- The band which is a graph over the horizontal line `ℝ d`, `d = (d₀, d₁, 0)`: the point
`(t, s)` is sent to `t • d + (g t + α * s) • n + (h t + β * s) • e₂`, where `n = (n₀, n₁, 0)` is
a second horizontal direction and `e₂ = (0, 0, 1)` is the vertical direction.  So `g` is the
sideways displacement of the band and `h` its height, along the line, and the cross-sections
are the segments of direction `α • n + β • e₂`. -/
def graphBand (d₀ d₁ n₀ n₁ : ℝ) (g h : ℝ → ℝ) (α β : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 * d₀ + (g p.1 + α * p.2) * n₀, p.1 * d₁ + (g p.1 + α * p.2) * n₁, h p.1 + β * p.2]

/-- A family of graph bands whose sideways displacement, height and cross-sections depend
smoothly on a parameter is jointly smooth. -/
theorem contDiff_graphBand_family {d₀ d₁ n₀ n₁ : ℝ} {g h : ℝ → ℝ → ℝ} {α β : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2) (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      graphBand d₀ d₁ n₀ n₁ (g p.1) (h p.1) (α p.1) (β p.1) p.2 := by
  have hpair : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hg' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 := hg.comp hpair
  have hh' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 := hh.comp hpair
  have hα' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => α p.1 := hα.comp contDiff_fst
  have hβ' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => β p.1 := hβ.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [graphBand] using
      (ht.mul contDiff_const).add ((hg'.add (hα'.mul hs)).mul contDiff_const)
  · simpa [graphBand] using
      (ht.mul contDiff_const).add ((hg'.add (hα'.mul hs)).mul contDiff_const)
  · simpa [graphBand] using hh'.add (hβ'.mul hs)

/-- A graph band is smooth when its sideways displacement and its height are. -/
theorem contDiff_graphBand {d₀ d₁ n₀ n₁ : ℝ} {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (α β : ℝ) : ContDiff ℝ ∞ (graphBand d₀ d₁ n₀ n₁ g h α β) := by
  have key := contDiff_graphBand_family (d₀ := d₀) (d₁ := d₁) (n₀ := n₀) (n₁ := n₁)
    (g := fun _ => g) (h := fun _ => h) (α := fun _ => α) (β := fun _ => β)
    (hg.comp contDiff_snd) (hh.comp contDiff_snd) contDiff_const contDiff_const
  exact key.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

/-- The differential of a graph band is injective when the two horizontal directions are
independent and the cross-sections are not reduced to points. -/
theorem injective_fderiv_graphBand {d₀ d₁ n₀ n₁ : ℝ} (hdet : d₀ * n₁ - d₁ * n₀ ≠ 0)
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {α β : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (p : ℝ × ℝ) : Function.Injective (fderiv ℝ (graphBand d₀ d₁ n₀ n₁ g h α β) p) := by
  set D : ℝ := d₀ * n₁ - d₁ * n₀ with hD
  set τ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (x 0 * n₁ - x 1 * n₀) / D with hτ
  set σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (x 1 * d₀ - x 0 * d₁) / D with hσ
  set P : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun x =>
    (τ x, α * (σ x - g (τ x)) + β * (x 2 - h (τ x))) with hP
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((α * α + β * β) • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hc : α * α + β * β ≠ 0 := by
    rcases hαβ with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg β]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg α]
  have hLinj : Function.Injective L := by
    intro v w hvw
    have h1 : (L v).1 = (L w).1 := congrArg Prod.fst hvw
    have h2 : (L v).2 = (L w).2 := congrArg Prod.snd hvw
    simp only [hL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    exact Prod.ext h1 (mul_left_cancel₀ hc h2)
  have hτd : ContDiff ℝ ∞ τ := by
    rw [hτ]
    fun_prop
  have hσd : ContDiff ℝ ∞ σ := by
    rw [hσ]
    fun_prop
  have hPd : ContDiff ℝ ∞ P := by
    have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
    exact hτd.prodMk ((contDiff_const.mul (hσd.sub (hg.comp hτd))).add
      (contDiff_const.mul (h2.sub (hh.comp hτd))))
  refine injective_fderiv_of_comp_eq (P := P) (L := L)
    ((contDiff_graphBand hg hh α β).differentiable (by simp) p)
    (hPd.differentiable (by simp) _) hLinj fun y => ?_
  have e1 : τ (graphBand d₀ d₁ n₀ n₁ g h α β y) = y.1 := by
    simp only [hτ, graphBand]
    rw [div_eq_iff hdet]
    simp
    ring
  have e2 : σ (graphBand d₀ d₁ n₀ n₁ g h α β y) = g y.1 + α * y.2 := by
    simp only [hσ, graphBand]
    rw [div_eq_iff hdet]
    simp
    ring
  have e3 : (graphBand d₀ d₁ n₀ n₁ g h α β y) 2 = h y.1 + β * y.2 := by
    simp [graphBand]
  refine Prod.ext ?_ ?_
  · simp only [hP, e1, hL]
    simp
  · simp only [hP, e1, e2, e3, hL]
    simp
    ring

/-- A graph band over the horizontal line `ℝ d` is a band modulo a subgroup `Γ` of horizontal
vectors containing `d`, provided that `Γ` meets the slab of half-width `W` around the line, in
the direction `n`, only in the integer multiples of `d`, and that the cross-sections of the band
stay in a slab of half-width `W / 2`: the oscillation of the sideways displacement `g` plus the
width `2 |α|` of a cross-section is at most `W`. -/
theorem isBandFamilyMod_graphBand {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))}
    {d₀ d₁ n₀ n₁ W : ℝ} (hdet : d₀ * n₁ - d₁ * n₀ ≠ 0) (hΓ : ∀ γ ∈ Γ, γ 2 = 0)
    (hd : !₂[d₀, d₁, 0] ∈ Γ)
    (hslab : ∀ γ ∈ Γ, ∀ τ σ : ℝ, |σ| ≤ W → γ 0 = τ * d₀ + σ * n₀ → γ 1 = τ * d₁ + σ * n₁ →
      σ = 0 ∧ ∃ m : ℤ, τ = m)
    {g h : ℝ → ℝ} {α β : ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgp : Function.Periodic g 1) (hhp : Function.Periodic h 1) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hW : ∀ t t', |g t - g t'| + 2 * |α| ≤ W) :
    IsBandFamilyMod Γ fun _ : Fin 1 => graphBand d₀ d₁ n₀ n₁ g h α β := by
  refine ⟨fun _ => contDiff_graphBand hg hh α β, fun _ s t => ?_,
    fun _ s t _ => injective_fderiv_graphBand hdet hg hh hαβ (s, t),
    fun _ _ s t s' t' ht ht' hmem => ?_⟩
  · have e : graphBand d₀ d₁ n₀ n₁ g h α β (s + 1, t) - graphBand d₀ d₁ n₀ n₁ g h α β (s, t) =
        !₂[d₀, d₁, 0] := by
      ext i
      fin_cases i
      · simp [graphBand, hgp s]
        ring
      · simp [graphBand, hgp s]
        ring
      · simp [graphBand, hhp s]
    rw [e]
    exact hd
  · set γ := graphBand d₀ d₁ n₀ n₁ g h α β (s, t) - graphBand d₀ d₁ n₀ n₁ g h α β (s', t')
      with hγ
    have h0 : γ 0 = (s - s') * d₀ + (g s - g s' + α * (t - t')) * n₀ := by
      simp [hγ, graphBand]
      ring
    have h1 : γ 1 = (s - s') * d₁ + (g s - g s' + α * (t - t')) * n₁ := by
      simp [hγ, graphBand]
      ring
    have h2 : γ 2 = h s - h s' + β * (t - t') := by
      simp [hγ, graphBand]
      ring
    have hbound : |g s - g s' + α * (t - t')| ≤ W := by
      have ht2 : |t - t'| ≤ 2 := by
        rw [abs_le] at ht ht' ⊢
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      calc |g s - g s' + α * (t - t')| ≤ |g s - g s'| + |α * (t - t')| := abs_add_le _ _
        _ = |g s - g s'| + |α| * |t - t'| := by rw [abs_mul]
        _ ≤ |g s - g s'| + |α| * 2 := by
          have := mul_le_mul_of_nonneg_left ht2 (abs_nonneg α)
          linarith
        _ ≤ W := by linarith [hW s s']
    obtain ⟨hσ, m, hm⟩ := hslab γ hmem (s - s') (g s - g s' + α * (t - t')) hbound h0 h1
    have hs : s = s' + m := by linarith
    have hgs : g s = g s' := by
      rw [hs]
      simpa [mul_comm] using (hgp.int_mul m s')
    have hhs : h s = h s' := by
      rw [hs]
      simpa [mul_comm] using (hhp.int_mul m s')
    have ha : α * (t - t') = 0 := by linarith
    have hb : β * (t - t') = 0 := by
      have := hΓ γ hmem
      rw [h2] at this
      linarith
    have htt : t - t' = 0 := by
      rcases hαβ with h | h
      · exact (mul_eq_zero.1 ha).resolve_left h
      · exact (mul_eq_zero.1 hb).resolve_left h
    refine ⟨Subsingleton.elim _ _, by linarith, -m, ?_⟩
    push_cast
    linarith

end Skein
