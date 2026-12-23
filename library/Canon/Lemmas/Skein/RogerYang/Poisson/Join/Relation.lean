/-
The puncture relation for two straight ends with vertical bands.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Join.Band

/-!
# The puncture relation for two straight ends

In a positive chart two bands that leave the puncture in opposite directions at consecutive
levels, the higher in the direction `-ζ`, satisfy `v L = s L_l + s⁻¹ L_r`, the left resolution
being the joined band on the side of `i ζ`.

## Main statement

* `Skein.RogerYang.Poisson.smul_mk_eq_join`.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Merge Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar}
  {χ : OpenPartialHomeomorph Sbar ℂ} {ζ : ℂ} {k : Fin 2 → ℝ → Sbar} {δ η c e : ℝ}
  {G : Fin 2 → ℝ × ℝ → ℝ} {h : ℝ → ℝ} {lo hi : ℝ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A system of one band is the image of the band. -/
theorem bandSystemSet_single (f : ℝ × ℝ → Sbar × ℝ) :
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ)) (fun _ : Fin 1 => f) =
      f '' bandRect := by
  simp [bandSystemSet, bandSet, arcBandSet, iUnion_const]

/-- **The puncture relation of two straight ends.** -/
theorem smul_mk_eq_join (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
    (u : V → Rˣ) (hχ : IsEndChart V χ v) (hv : v ∈ V) (hpos : IsPositiveChart o χ)
    (hg : IsGermPair χ ζ k δ) (hf : IsFar χ ζ k δ η G lo hi) (hc : 0 < c) (hcη : 3 * c ≤ η)
    (hl : IsLevelled G δ h lo hi) (hG : IsHeights k G) {L Ll Lr : Link V}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j => heightBand (k j) (G j)))
    (hLl : Ll.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (joinCurve χ ζ c 1 k) (joinHeight c h G)))
    (hLr : Lr.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (joinCurve χ ζ c (-1) k) (joinHeight c h G))) :
    (u ⟨v, hv⟩ : R) • SkeinModule.mk o R s u L =
      (s : R) • SkeinModule.mk o R s u Ll + ((s⁻¹ : Rˣ) : R) • SkeinModule.mk o R s u Lr := by
  have hpart : ∀ {X B Y : Set (Sbar × ℝ)}, Y ⊆ B →
      ((X \ B) ∪ Y) ∩ B = Y ∧ ((X \ B) ∪ Y) \ B = X \ B := fun {X B Y} h =>
    ⟨by rw [union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left.2 h],
      by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 h, union_empty]⟩
  have hsub : ∀ Y : Set (EuclideanSpace ℝ (Fin 3)),
      chartBall χ ζ c h '' (Y ∩ standardBall) ⊆ chartBall χ ζ c h '' standardBall := fun Y =>
    image_mono inter_subset_right
  have hset : ∀ e : ℝ, |e| = 1 →
      bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
          (fun _ : Fin 1 => heightBand (joinCurve χ ζ c e k) (joinHeight c h G)) =
        L.1 \ chartBall χ ζ c h '' standardBall ∪
          chartBall χ ζ c h '' (punctureResolution e ∩ standardBall) := fun e he => by
    rw [bandSystemSet_single, hL]
    exact image_joinBand_eq hg hf hc hcη hl hG he
  have h1 := hLl.trans (hset 1 abs_one)
  have h2 := hLr.trans (hset (-1) (by norm_num))
  have hball : IsPunctureBall o V v (chartBall χ ζ c h) :=
    isPunctureBall_chartBall o hχ hv hpos hg.ne_zero hc (fun z hz => hg.ball z (hz.trans
      (mul_le_mul_of_nonneg_right (by linarith [hf.le]) (norm_nonneg _)))) hl.contDiff hl.deriv_pos
  have hmem : ((u ⟨v, hv⟩ : R) • Finsupp.single (LinkClass.mk L) 1 -
      (s : R) • Finsupp.single (LinkClass.mk Ll) 1 -
      ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk Lr) 1) ∈
        Submodule.span R (relators o R s u) :=
    Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨⟨v, hv⟩, L, Ll, Lr,
      ⟨chartBall χ ζ c h, hball, hL ▸ inter_chartBall hg hf hc hcη hl hG,
        h1 ▸ (hpart (hsub _)).1, h2 ▸ (hpart (hsub _)).1, h1 ▸ (hpart (hsub _)).2.symm,
        h2 ▸ (hpart (hsub _)).2.symm⟩, rfl⟩)))
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R s u))).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero, sub_eq_iff_eq_add] at h0
  exact h0.trans (add_comm _ _)

end Skein.RogerYang.Poisson
