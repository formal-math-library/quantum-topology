/-
Compact parts of a modular surface: bounded height, and the thick part met by every closed
geodesic.
-/
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Lift
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Hyperbolic
import Mathlib.NumberTheory.Modular
import Mathlib.GroupTheory.Index

/-!
# Thick and thin parts of a modular surface

The height of the lifts of a compact set is bounded, since no matrix of `SL(2, ℤ)` raises a point
of height `y` above `max y y⁻¹`.  Where some translate has height above `1` the half-plane falls
apart into disjoint horoballs, so an equivariant line of a hyperbolic matrix must leave them, and
the rest of the half-plane has compact image in the surface, the group having finite index.

* `Surface.IsModularUniformization.exists_im_le`: bounded height over a compact set.
* `Surface.IsModularUniformization.exists_isCompact_meets`: the thick part.
-/

open scoped MatrixGroups UpperHalfPlane
open Topology Set

namespace Surface

/-- The height after a matrix of `SL(2, ℤ)` with nonzero lower left entry. -/
theorem im_smul_le_inv {g : SL(2, ℤ)} (hg : g 1 0 ≠ 0) (z : ℍ) : (g • z).im ≤ z.im⁻¹ := by
  have hy := z.im_pos
  have h1 : (1 : ℝ) ≤ ((g 1 0 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hg)
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  rw [div_le_iff₀ (Complex.normSq_pos.2 fun h => by
    have := congrArg Complex.im h
    simp at this
    exact this.elim hg hy.ne'), ← div_eq_inv_mul, le_div_iff₀ hy]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero, sub_zero, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg z.im),
    sq_nonneg ((g 1 0 : ℝ) * z.re + g 1 1)]

/-- A matrix fixing the cusp at infinity keeps the height. -/
theorem im_smul_of_lowerLeft_eq_zero {g : SL(2, ℤ)} (hg : g 1 0 = 0) (z : ℍ) :
    (g • z).im = z.im := by
  have hdet := det_entries g
  rw [hg, mul_zero, sub_zero] at hdet
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, d⟩ | ⟨-, d⟩ <;>
    simp [hg, d]

/-- Two translates above height `1` differ by a matrix fixing the cusp at infinity. -/
theorem lowerLeft_eq_zero_of_one_lt_im {g : SL(2, ℤ)} {z : ℍ} (h1 : 1 < z.im)
    (h2 : 1 < (g • z).im) : g 1 0 = 0 := by
  by_contra hg
  have := im_smul_le_inv hg z
  linarith [inv_lt_one_of_one_lt₀ h1]

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- A compact set of the surface is covered by a compact set of the half-plane. -/
theorem IsModularUniformization.exists_isCompact_cover (hp : IsModularUniformization Γ p)
    {K : Set S} (hK : IsCompact K) : ∃ K' : Set ℍ, IsCompact K' ∧ K ⊆ p '' K' := by
  choose z hz using hp.surjective
  choose N hN hNz using fun x : S => exists_compact_mem_nhds (z x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => p '' N x) fun x _ => by
    have := hp.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds (hNz x)
    rwa [hz] at this
  refine ⟨⋃ x ∈ t, N x, t.finite_toSet.isCompact_biUnion fun x _ => hN x, ?_⟩
  rwa [image_iUnion₂]

/-- The points over a compact set have bounded height. -/
theorem IsModularUniformization.exists_im_le (hp : IsModularUniformization Γ p) {K : Set S}
    (hK : IsCompact K) : ∃ Y : ℝ, ∀ z : ℍ, p z ∈ K → z.im ≤ Y := by
  obtain ⟨K', hK', hsub⟩ := hp.exists_isCompact_cover hK
  have hc : Continuous fun z : ℍ => z.im + z.im⁻¹ :=
    UpperHalfPlane.continuous_im.add (UpperHalfPlane.continuous_im.inv₀ fun z => z.im_pos.ne')
  obtain ⟨Y, hY⟩ := hK'.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Y, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := hsub hz
  obtain ⟨g, -, rfl⟩ := (hp.eq_iff _ _).1 e
  have hb := (Real.norm_eq_abs _ ▸ hY w hw : |w.im + w.im⁻¹| ≤ Y)
  have hy := w.im_pos
  have hi := inv_pos.2 hy
  rw [abs_of_pos (by linarith)] at hb
  rcases eq_or_ne (g 1 0) 0 with hg | hg
  · rw [im_smul_of_lowerLeft_eq_zero hg]
    linarith
  · linarith [im_smul_le_inv hg w]

/-- **The thick part.** Some compact set meets the image of every equivariant line of every
hyperbolic matrix of the group. -/
theorem IsModularUniformization.exists_isCompact_meets (hp : IsModularUniformization Γ p) :
    ∃ K : Set S, IsCompact K ∧ ∀ k : SL(2, ℤ), 2 < |k 0 0 + k 1 1| → ∀ G : ℝ → ℍ, Continuous G →
      (∀ t, G (t + 1) = k • G t) → ∃ t, p (G t) ∈ K := by
  have := hp.isSurfaceGroup.finiteIndex
  have : Finite (SL(2, ℤ) ⧸ Γ) := Γ.finite_quotient_of_finiteIndex
  refine ⟨⋃ q : SL(2, ℤ) ⧸ Γ,
    (fun w => p (q.out⁻¹ • w)) '' ModularGroup.truncatedFundamentalDomain 1,
    isCompact_iUnion fun q => (ModularGroup.isCompact_truncatedFundamentalDomain 1).image
      (hp.isCoveringMap.continuous.comp (continuous_modular_smul _)), fun k hk G hG hGk => ?_⟩
  have hthick : ∀ z : ℍ, (∀ g : SL(2, ℤ), (g • z).im ≤ 1) → p z ∈ ⋃ q : SL(2, ℤ) ⧸ Γ,
      (fun w => p (q.out⁻¹ • w)) '' ModularGroup.truncatedFundamentalDomain 1 := fun z hz => by
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ g
    refine mem_iUnion.2 ⟨(g : SL(2, ℤ) ⧸ Γ), g • z, ⟨hg, hz g⟩, ?_⟩
    simp only [hγ, mul_inv_rev, mul_smul, inv_smul_smul]
    exact hp.map_smul (inv_mem γ.2) z
  by_contra hno
  push Not at hno
  have hcov : ∀ t, ∃ g : SL(2, ℤ), 1 < (g • G t).im := fun t => by
    by_contra h
    push Not at h
    exact hno t (hthick _ h)
  obtain ⟨g₀, h₀⟩ := hcov 0
  have hopen : ∀ g : SL(2, ℤ), IsOpen {t | 1 < (g • G t).im} := fun g =>
    isOpen_lt continuous_const
      (UpperHalfPlane.continuous_im.comp ((continuous_modular_smul g).comp hG))
  have hclopen : IsClopen {t | 1 < (g₀ • G t).im} := by
    refine ⟨⟨isOpen_iff_forall_mem_open.2 fun t ht => ?_⟩, hopen g₀⟩
    obtain ⟨g, hg⟩ := hcov t
    refine ⟨_, fun s (hs : 1 < (g • G s).im) hs' => ht ?_, hopen g, hg⟩
    have hc : (g₀ * g⁻¹) 1 0 = 0 := lowerLeft_eq_zero_of_one_lt_im hs (by
      rw [mul_smul, inv_smul_smul]; exact hs')
    show 1 < (g₀ • G t).im
    rw [← im_smul_of_lowerLeft_eq_zero hc, mul_smul, inv_smul_smul] at hg
    exact hg
  have huniv := hclopen.eq_univ ⟨0, h₀⟩
  have h₁ : (1 : ℝ) ∈ {t | 1 < (g₀ • G t).im} := huniv ▸ mem_univ _
  have hc : (g₀ * k * g₀⁻¹) 1 0 = 0 := lowerLeft_eq_zero_of_one_lt_im h₀ (by
    have h1' : 1 < (g₀ • G (0 + 1)).im := by rwa [zero_add]
    rw [hGk] at h1'
    rwa [mul_smul, mul_smul, inv_smul_smul])
  refine (offDiag_ne_zero ?_).1 hc
  rwa [trace_conj]

end Surface
