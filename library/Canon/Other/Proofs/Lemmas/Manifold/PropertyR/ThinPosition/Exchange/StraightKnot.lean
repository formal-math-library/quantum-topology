import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Straighten

/-!
# Moving two level discs along with a straightened knot

An isotopy that keeps the height and fixes a regular level makes a knot vertical in a slab about
the level. It carries level discs to level discs of the new knot with the same arcs in the level.

## Main definitions

* `Canon.ThinPosition.LevelDisc.transport`

## Main results

* `Canon.ThinPosition.exists_straight_knot`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace LevelDisc

variable {K K' : Knot} {r : ℝ} (D : LevelDisc K r) (h : SphereThree ≃ₜ SphereThree)
  (himg : h '' K.1.sphereImage = K'.1.sphereImage) (hfix : ∀ x, x.1 3 = r → h x = x)

/-- The image of a level disc under a homeomorphism that fixes the level. -/
def transport : LevelDisc K' r where
  thick := h ∘ D.thick
  arc := D.arc
  isOpenEmbedding := h.isOpenEmbedding.comp D.isOpenEmbedding
  inter_knot := by
    rw [← himg]
    simp only [comp_apply]
    rw [← image_image h (fun z => D.thick (z, 0)), ← image_inter h.injective, D.inter_knot,
      image_image]
  height_diameter x hx := by
    show (h (D.thick ((x : ℂ), 0))).1 3 = r
    rw [hfix _ (D.height_diameter x hx), D.height_diameter x hx]
  contDiff_arc := D.contDiff_arc
  injOn_arc := D.injOn_arc
  image_arc := D.image_arc.trans
    (image_congr fun x hx => (hfix _ (D.height_diameter x hx)).symm)
  arc_neg_one := D.arc_neg_one.trans
    (hfix _ (D.height_ends (Or.inl rfl))).symm
  arc_one := D.arc_one.trans
    (hfix _ (D.height_ends (Or.inr rfl))).symm

theorem disc_transport : (D.transport h himg hfix).disc = h '' D.disc :=
  (image_image h (fun z => D.thick (z, 0)) halfDisc).symm

theorem ends_transport : (D.transport h himg hfix).ends = h '' D.ends :=
  (image_pair h _ _).symm

variable {D h himg hfix} (hheight : ∀ x, (h x).1 3 = x.1 3)

include hheight in
theorem IsHigh.transport (hD : D.IsHigh) : (D.transport h himg hfix).IsHigh := fun z hz hz' => by
  show r < (h (D.thick (z, 0))).1 3
  rw [hheight]
  exact hD z hz hz'

include hheight in
theorem IsLow.transport (hD : D.IsLow) : (D.transport h himg hfix).IsLow := fun z hz hz' => by
  show (h (D.thick (z, 0))).1 3 < r
  rw [hheight]
  exact hD z hz hz'

end LevelDisc

lemma neg_one_lt_levelHeight (y : ℝ) : -1 < levelHeight y := by
  have h : 2 / (Real.exp (2 * y) + 1) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (2 * y)]
  show -1 < 1 - 2 / (Real.exp (2 * y) + 1)
  linarith

/-- A knot with two level discs at a regular level is ambient isotopic, with its height unchanged
and the discs carried along, to one that is vertical in a slab about the level in a chart that
holds the arcs in the level. -/
theorem exists_straight_knot {K : Knot} {r : ℝ} (hK : HasGenericHeight K)
    (hr : ∀ t, height K t = r → deriv (height K) t ≠ 0) (D D' : LevelDisc K r) (hD : D.IsHigh)
    (hD' : D'.IsLow) (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends) :
    ∃ K₁ : Knot, AreAmbientIsotopic K.1.sphereImage K₁.1.sphereImage ∧ height K₁ = height K ∧
      (∀ t, K₁.curve t ≠ 0) ∧
      ∃ E E' : LevelDisc K₁ r, E.IsHigh ∧ E'.IsLow ∧ E.disc ∩ E'.disc ⊆ E.ends ∩ E'.ends ∧
        ∃ (R : E3 ≃ₗᵢ[ℝ] E3) (c : ℝ → ℂ) (y₀ δ : ℝ), ContDiff ℝ ∞ c ∧ Periodic c 1 ∧
          levelHeight y₀ = r ∧ 0 < δ ∧
          (∀ t, K₁.curve t = levelChart R (c t, Real.log ‖K.curve t‖)) ∧
          (∀ t, |Real.log ‖K.curve t‖ - y₀| ≤ δ →
            deriv (fun s => Real.log ‖K.curve s‖) t ≠ 0 ∧ deriv c t = 0) ∧
          (∀ x ∈ Icc (-1 : ℝ) 1, E.arc x ∈ (levelChart R).target) ∧
          ∀ x ∈ Icc (-1 : ℝ) 1, E'.arc x ∈ (levelChart R).target := by
  obtain ⟨R, hR⟩ := exists_levelChart_of_curves ![K.curve, D.arc, D'.arc] fun i => by
    fin_cases i
    exacts [K.contDiff_curve, D.contDiff_arc, D'.contDiff_arc]
  set L : ℝ → ℝ := fun t => Real.log ‖K.curve t‖
  set c₀ : ℝ → ℂ := fun t => ((levelChart R).symm (K.curve t)).1
  have htarget : ∀ t, K.curve t ∈ (levelChart R).target := fun t =>
    hR 0 t (hK.curve_ne_zero t)
  have hcurve : ∀ t, levelChart R (c₀ t, L t) = K.curve t := fun t =>
    (levelChart R).right_inv (htarget t)
  have hL : ContDiff ℝ ∞ L :=
    (K.contDiff_curve.norm ℝ hK.curve_ne_zero).log fun t => norm_ne_zero_iff.2 (hK.curve_ne_zero t)
  have hc₀ : ContDiff ℝ ∞ c₀ :=
    contDiff_fst.comp ((contDiffOn_levelChart_symm R).comp_contDiff K.contDiff_curve htarget)
  have hLp : Periodic L 1 := K.periodic_curve.comp fun x => Real.log ‖x‖
  have hcp : Periodic c₀ 1 := K.periodic_curve.comp fun x => ((levelChart R).symm x).1
  have hheight : height K = levelHeight ∘ L := funext fun t => by
    show (toSphereThree (K.curve t)).1 3 = levelHeight (L t)
    rw [← hcurve t]
    exact height_chartMap R _
  obtain ⟨a, b, -, -, har, -⟩ := D.exists_rim
  set y₀ := L a
  have hy : levelHeight y₀ = r := by rw [← har, hheight]; rfl
  have hreg : ∀ t, L t = y₀ → deriv L t ≠ 0 := fun t ht h0 => by
    refine hr t (by rw [hheight, comp_apply, ht, hy]) ?_
    rw [hheight, deriv_comp _ ((hasDerivAt_levelHeight _).differentiableAt)
      (hL.differentiable (by simp) t), h0, mul_zero]
  have hinj : ∀ s t, c₀ s = c₀ t → L s = L t → ∃ k : ℤ, t = s + k := fun s t h h' => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (K.coe_eq_of_curve_eq
        (show K.curve s = K.curve t by rw [← hcurve s, ← hcurve t, h, h'])))
    exact ⟨k, by simp at hk; linarith⟩
  obtain ⟨δ, hδ, c, hc, hcper, hslab, hflat, h, hiso, hh, hhheight, hfix⟩ :=
    exists_straight R hc₀ hL hcp hLp hinj hreg
  set γ : ℝ → E3 := fun t => levelChart R (c t, L t)
  have hγ : ∀ t, toSphereThree (γ t) = h (toSphereThree (K.curve t)) := fun t => by
    rw [← hcurve t]
    exact (hh t).symm
  have hne : ∀ t, γ t ≠ 0 := fun t => norm_ne_zero_iff.1 (by
    rw [norm_levelChart]; exact (Real.exp_pos _).ne')
  have hγs : ContDiff ℝ ∞ γ := (contDiff_levelChart R).comp (hc.prodMk hL)
  have himm : ∀ t, deriv γ t ≠ 0 := fun t h0 => by
    by_cases hd : deriv L t = 0
    · refine K.deriv_curve_ne_zero t (Eq.trans (EventuallyEq.deriv_eq ?_) h0)
      filter_upwards [hflat t hd] with s hs
      rw [← hcurve s]
      show levelChart R (c₀ s, L s) = levelChart R (c s, L s)
      rw [hs]
    · refine hd ?_
      have e : L = fun s => Real.log ‖γ s‖ := funext fun s => by
        simp only [γ, norm_levelChart, Real.log_exp]
      have h1 := ((hγs.differentiable (by simp) t).hasDerivAt.norm_sq).sqrt
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne t)))
      simp only [Real.sqrt_sq (norm_nonneg _), h0, inner_zero_right, mul_zero, zero_div] at h1
      rw [e]
      simpa using (h1.log (norm_ne_zero_iff.2 (hne t))).deriv
  set K₁ := Knot.ofCurve γ hγs
    (fun t => by simp only [γ]; rw [hcper t, hLp t]) himm fun s t he => K.coe_eq_of_curve_eq
      (toSphereThree_injective (h.injective (by rw [← hγ, ← hγ, he])))
  have hK₁ : ∀ t, K₁.curve t = γ t := fun t => rfl
  have himg : h '' K.1.sphereImage = K₁.1.sphereImage := by
    rw [← range_sphereCurve, ← range_sphereCurve, ← range_comp]
    exact congrArg range (funext fun t => (hγ t).symm)
  have hfix' : ∀ x, x.1 3 = r → h x = x := fun x hx => hfix x (hx.trans hy.symm)
  have harc : ∀ (F : LevelDisc K r), ∀ x ∈ Icc (-1 : ℝ) 1, F.arc x ≠ 0 := fun F x hx h0 => by
    obtain ⟨u, hu, hue⟩ := F.image_arc.subset (mem_image_of_mem _ (mem_image_of_mem _ hx))
    have := F.height_diameter u hu
    rw [show F.thick ((u : ℂ), 0) = toSphereThree (F.arc x) from hue, h0,
      height_toSphereThree] at this
    norm_num at this
    linarith [neg_one_lt_levelHeight y₀]
  refine ⟨K₁, ⟨h, hiso, himg⟩, funext fun t => ?_, hne, D.transport h himg hfix',
    D'.transport h himg hfix', hD.transport hhheight, hD'.transport hhheight, ?_,
    R, c, y₀, δ, hc, hcper, hy, hδ, hK₁, hslab, fun x hx => hR 1 x (harc D x hx),
    fun x hx => hR 2 x (harc D' x hx)⟩
  · show (toSphereThree (γ t)).1 3 = (toSphereThree (K.curve t)).1 3
    rw [hγ, hhheight]
  · rw [LevelDisc.disc_transport, LevelDisc.disc_transport, LevelDisc.ends_transport,
      LevelDisc.ends_transport, ← image_inter h.injective, ← image_inter h.injective]
    exact image_mono hDD

end Canon.ThinPosition
