/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.TangentShearCrossing
import Canon.Lemmas.Skein.Wall.TangentShearModel
import Canon.Lemmas.Skein.Wall.WallChart

/-!
# A band crossing the wall straight, read in a wall chart

A piece of a band of a tangle which crosses the wall in a vertical segment, and has no other
point over the wall, is read in a wall chart at the foot of the segment: it becomes a smooth
band of `ℝ³`, defined on the whole plane of parameters, whose two halves are half-bands of the
model (`Skein.IsHalfBand`) ending on the wall `x = 0` from its two sides.  This is the form in
which the shear of `Canon/Lemmas/Skein/Wall/TangentShearModel.lean` is applied to the band.

## Main results

* `Skein.isHalfBand_comp_affine`: in `ℝ³`, a smooth band whose segment `t = t₀` is a vertical
  segment on the wall, with injective derivative there, is a half-band on each side.
* `Skein.exists_isWallChart_isHalfBand`: a piece of band crossing the wall straight is, in a
  wall chart, a band of `ℝ³` with two half-bands on the two sides of the wall.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

universe u

namespace Skein

/-! ### The model in `ℝ³` -/

/-- The derivative of a coordinate of a smooth map of the plane into `ℝ³` along a curve. -/
theorem hasDerivAt_coord_comp {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    (i : Fin 3) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun τ => P (γ τ) i) (fderiv ℝ P (γ t) v i) t := by
  have h2 : HasFDerivAt P (fderiv ℝ P (γ t)) (γ t) := (hP.differentiable (by simp) _).hasFDerivAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (h2.comp_hasDerivAt t hγ)

/-- **A band crossing the wall straight is a half-band on each side.**  Let `P` be a smooth map
of the plane into `ℝ³` whose segment `t = t₀` is a vertical segment over the point `(0, y₀)` of
the wall `x = 0`, run through upwards, at the points of which the derivative of `P` is
injective.  If the points `P (t₀ + κ τ, s)`, `0 < τ ≤ τ₂`, lie on the side `ε x > 0` of the
wall, then `(τ, s) ↦ P (t₀ + κ τ, s)` is a half-band ending on the wall on that side. -/
theorem isHalfBand_comp_affine {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    {t₀ κ ε y₀ lo hi τ₂ : ℝ} (hκ : κ ≠ 0)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, P (t₀, s) 0 = 0) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, P (t₀, s) 1 = y₀)
    (hlo : P (t₀, -1) 2 = lo) (hhi : P (t₀, 1) 2 = hi)
    (hmono : StrictMonoOn (fun s => P (t₀, s) 2) (Icc (-1) 1))
    (hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ P (t₀, s)))
    (hside : ∀ τ ∈ Ioc 0 τ₂, ∀ s ∈ Icc (-1 : ℝ) 1, 0 < ε * P (t₀ + κ * τ, s) 0) :
    IsHalfBand ε y₀ lo hi τ₂ fun q => P (t₀ + κ * q.1, q.2) := by
  -- the derivative across the band
  have hs : ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun s' => P (t₀, s') i) (fderiv ℝ P (t₀, s) (0, 1) i) s := fun s i =>
    hasDerivAt_coord_comp hP i (γ := fun s' => (t₀, s'))
      ((hasDerivAt_const s t₀).prodMk (hasDerivAt_id' s))
  have hu : ∀ s ∈ Icc (-1 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) s :=
    uniqueDiffOn_Icc (by norm_num)
  have hs0 : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ P (t₀, s) (0, 1) 0 = 0 := fun s hs' =>
    (hu s hs').eq_deriv _ (hs s 0).hasDerivWithinAt
      ((hasDerivWithinAt_const s _ (0 : ℝ)).congr (fun x hx => h0 x hx) (h0 s hs'))
  have hs1 : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ P (t₀, s) (0, 1) 1 = 0 := fun s hs' =>
    (hu s hs').eq_deriv _ (hs s 1).hasDerivWithinAt
      ((hasDerivWithinAt_const s _ y₀).congr (fun x hx => h1 x hx) (h1 s hs'))
  have hs2 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < fderiv ℝ P (t₀, s) (0, 1) 2 := by
    intro s hs'
    have hnn : 0 ≤ fderiv ℝ P (t₀, s) (0, 1) 2 := by
      rw [← ((hs s 2).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)).derivWithin (hu s hs')]
      exact hmono.monotoneOn.derivWithin_nonneg
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hv : fderiv ℝ P (t₀, s) (0, 1) = fderiv ℝ P (t₀, s) 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · exact hs0 s hs'
      · exact hs1 s hs'
      · exact hz.symm
    have h01 := hinj s hs' hv
    exact one_ne_zero (congrArg Prod.snd h01)
  -- the derivative along the band
  have ht : ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => P (t₀ + κ * τ, s) i) (fderiv ℝ P (t₀, s) (κ, 0) i) 0 := by
    intro s i
    have hγ : HasDerivAt (fun τ : ℝ => ((t₀ + κ * τ, s) : ℝ × ℝ)) (κ, 0) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).const_mul κ).const_add t₀
      rw [mul_one] at h
      exact h.prodMk (hasDerivAt_const (0 : ℝ) s)
    have h := hasDerivAt_coord_comp hP i hγ
    simpa using h
  refine ⟨hP.comp (by fun_prop), fun s hs' => ?_, fun s hs' => ?_, ?_, ?_, fun s hs' => ?_,
    hside, fun s hs' => ?_⟩
  · simpa using h0 s hs'
  · simpa using h1 s hs'
  · simpa using hlo
  · simpa using hhi
  · have h : (fun s => P (t₀ + κ * ((0 : ℝ), s).1, ((0 : ℝ), s).2) 2) = fun s => P (t₀, s) 2 := by
      funext s
      simp
    beta_reduce
    rw [h, (hs s 2).deriv]
    exact hs2 s hs'
  · by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have hd0 : fderiv ℝ P (t₀, s) (κ, 0) 0 = 0 := by
      rw [← (ht s 0).deriv]
      exact hcon.1
    have hd1 : fderiv ℝ P (t₀, s) (κ, 0) 1 = 0 := by
      rw [← (ht s 1).deriv]
      exact hcon.2
    set c : ℝ := fderiv ℝ P (t₀, s) (κ, 0) 2 / fderiv ℝ P (t₀, s) (0, 1) 2 with hc
    have hv : fderiv ℝ P (t₀, s) ((κ, 0) - c • ((0 : ℝ), (1 : ℝ))) = fderiv ℝ P (t₀, s) 0 := by
      rw [map_zero, map_sub, map_smul]
      ext i
      fin_cases i
      · simp [hd0, hs0 s hs']
      · simp [hd1, hs1 s hs']
      · simp only [Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        rw [hc, div_mul_cancel₀ _ (hs2 s hs').ne', sub_self]
    have h01 := hinj s hs' hv
    exact hκ (by simpa using congrArg Prod.fst h01)

/-! ### The band in a wall chart -/

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : Set S}

/-- **A straight crossing in a wall chart.**  Let `b` be smooth with injective differential on
the rectangle `[t₀ - τ₁, t₀ + τ₁] × [-1, 1]`, cross the wall straight along the segment `t = t₀`,
and have no other point over the wall.  Then in a wall chart `ψ` the piece of band near the
segment, run through in the direction `σ = ±1`, is a smooth band `p` of `ℝ³` whose two halves
are half-bands of the model (`Skein.IsHalfBand`) on the two sides of the wall. -/
theorem exists_isWallChart_isHalfBand (o : Manifold.Orientation (𝓡∂ 2) S)
    (hW : IsWallCurve (𝓡∂ 2) W) {b : ℝ × ℝ → S × ℝ} {t₀ τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b
      (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1))
    (hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b
      (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) (t₀, s)))
    (hbW : (b (t₀, 0)).1 ∈ W)
    (hstr : ∀ s ∈ Icc (-1 : ℝ) 1, IsStraightCrossing W b (t₀, s))
    (hoff : ∀ p ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1, (b p).1 ∈ W → p.1 = t₀) :
    ∃ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (p : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (σ y₀ lo hi τ₂ : ℝ),
      KRel.IsWallChart o W e ψ ∧ (σ = 1 ∨ σ = -1) ∧ τ₂ ∈ Ioc 0 τ₁ ∧
      IsHalfBand 1 y₀ lo hi τ₂ p ∧ IsHalfBand (-1) y₀ lo hi τ₂ (fun q => p (-q.1, q.2)) ∧
      ∀ τ ∈ Icc (-τ₂) τ₂, ∀ s ∈ Icc (-1 : ℝ) 1, ψ (p (τ, s)) = b (t₀ + σ * τ, s) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  set R₁ : Set (ℝ × ℝ) := Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1 with hR₁
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨e, ψ, hψ, hx₀e, hex₀, -⟩ := KRel.exists_isWallChart hE o hW hbW Filter.univ_mem
  -- the segment lies over one point
  have hseg : ∀ s ∈ Icc (-1 : ℝ) 1, (b (t₀, s)).1 = (b (t₀, 0)).1 := fun s hs =>
    (hstr 0 h0).1 s hs
  have hcont : ContinuousOn b R₁ := hb.continuousOn
  -- a shorter piece which lies in the chart
  obtain ⟨τ₂, hτ₂, hτ₂le, hsrc⟩ : ∃ τ₂ > 0, τ₂ ≤ τ₁ ∧
      ∀ q ∈ Icc (t₀ - τ₂) (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1, (b q).1 ∈ e.source := by
    set F : Set (ℝ × ℝ) := R₁ ∩ (fun q => (b q).1) ⁻¹' e.sourceᶜ with hF
    have hFc : IsCompact F :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        ((continuous_fst.comp_continuousOn hcont).preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_Icc) e.open_source.isClosed_compl) inter_subset_left
    obtain ⟨δ, hδ, hδF⟩ : ∃ δ > 0, ∀ q ∈ F, δ ≤ |q.1 - t₀| := by
      rcases F.eq_empty_or_nonempty with hFe | hFne
      · exact ⟨1, one_pos, fun q hq => absurd hq (hFe ▸ notMem_empty q)⟩
      · obtain ⟨q₀, hq₀, hmin⟩ := hFc.exists_isMinOn hFne
          (f := fun q : ℝ × ℝ => |q.1 - t₀|) (by fun_prop : Continuous _).continuousOn
        refine ⟨|q₀.1 - t₀|, abs_pos.2 fun hz => hq₀.2 ?_, fun q hq => hmin hq⟩
        have h1 : q₀ = (t₀, q₀.2) := Prod.ext (sub_eq_zero.1 hz) rfl
        change (b q₀).1 ∈ e.source
        rw [h1, hseg _ hq₀.1.2]
        exact hx₀e
    refine ⟨min τ₁ (δ / 2), lt_min hτ₁ (half_pos hδ), min_le_left _ _, fun q hq => ?_⟩
    by_contra hcon
    have h1 := min_le_left τ₁ (δ / 2)
    have h2 := min_le_right τ₁ (δ / 2)
    have hqR : q ∈ R₁ := ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    have h3 := hδF q ⟨hqR, hcon⟩
    have h4 : |q.1 - t₀| ≤ min τ₁ (δ / 2) := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    linarith
  set R₂ : Set (ℝ × ℝ) := Icc (t₀ - τ₂) (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1 with hR₂
  have hR₂R₁ : R₂ ⊆ R₁ := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have hmid : ∀ s ∈ Icc (-1 : ℝ) 1, ((t₀, s) : ℝ × ℝ) ∈ R₂ := fun s hs =>
    ⟨⟨by linarith, by linarith⟩, hs⟩
  -- the piece read in the chart, and its extension to the plane
  have hP₀ : ContDiffOn ℝ ∞ (fun q => Fibred.fibreInv ψ (b q)) R₂ := by
    intro q hq
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b R₂ q :=
      (hb q (hR₂R₁ hq)).mono hR₂R₁
    have h2 := hψ.isFibreChart.contMDiffAt_fibreInv (hψ.mem_range_iff.2 (hsrc q hq))
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h2.comp_contMDiffWithinAt q h1)
  obtain ⟨P, hP, hPP₀⟩ : ∃ P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ P ∧
      ∀ q ∈ R₂, P q = Fibred.fibreInv ψ (b q) := by
    have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((t₀ + τ₂ * (2 * q.1 - 1), q.2) : ℝ × ℝ) := by
      fun_prop
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
      (fun q : ℝ × ℝ => Fibred.fibreInv ψ (b (t₀ + τ₂ * (2 * q.1 - 1), q.2)))
      (hP₀.comp hA.contDiffOn fun q hq =>
        ⟨⟨by nlinarith [hq.1.1, hq.1.2], by nlinarith [hq.1.1, hq.1.2]⟩, hq.2⟩)
    refine ⟨fun q => g (((q.1 - t₀) / τ₂ + 1) / 2, q.2), hg.comp (by fun_prop), fun q hq => ?_⟩
    have h1 : -1 ≤ (q.1 - t₀) / τ₂ := by
      rw [le_div_iff₀ hτ₂]
      linarith [hq.1.1]
    have h2 : (q.1 - t₀) / τ₂ ≤ 1 := by
      rw [div_le_iff₀ hτ₂]
      linarith [hq.1.2]
    have h3 : t₀ + τ₂ * (2 * (((q.1 - t₀) / τ₂ + 1) / 2) - 1) = q.1 := by
      field_simp
      ring
    have h4 := hgf (((q.1 - t₀) / τ₂ + 1) / 2, q.2) ⟨⟨by linarith, by linarith⟩, hq.2⟩
    dsimp only at h4
    rw [h3] at h4
    exact h4
  -- the coordinates of the piece
  have hc0 : ∀ q ∈ R₂, P q 0 = e (b q).1 0 := fun q hq => by
    rw [hPP₀ q hq]
    exact hψ.fibreInv_apply_zero (hsrc q hq)
  have hc1 : ∀ q ∈ R₂, P q 1 = e (b q).1 1 := fun q hq => by
    rw [hPP₀ q hq]
    exact hψ.fibreInv_apply_one (hsrc q hq)
  have hc2 : ∀ q ∈ R₂, P q 2 = (b q).2 := fun q hq => by
    rw [hPP₀ q hq]
    exact hψ.fibreInv_apply_two (hsrc q hq)
  have hψP : ∀ q ∈ R₂, ψ (P q) = b q := fun q hq => by
    rw [hPP₀ q hq]
    exact hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 (hsrc q hq))
  have hX : Continuous fun q : ℝ × ℝ => P q 0 := ((KRel.contDiff_coord 0).comp hP).continuous
  have hXne : ∀ q ∈ R₂, q.1 ≠ t₀ → P q 0 ≠ 0 := by
    intro q hq hqt hz
    rw [hc0 q hq] at hz
    exact hqt (hoff q (hR₂R₁ hq) ((hψ.mem_wall_iff _ (hsrc q hq)).2 hz))
  -- the chart coordinate across the wall has one sign on each of the two halves of the piece
  have hsubR : Ioc t₀ (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1 ⊆ R₂ := fun q hq =>
    ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
  have hsubL : Ico (t₀ - τ₂) t₀ ×ˢ Icc (-1 : ℝ) 1 ⊆ R₂ := fun q hq =>
    ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
  have hmemR : ∀ τ ∈ Ioc 0 τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((t₀ + τ, s) : ℝ × ℝ) ∈ Ioc t₀ (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1 := fun τ hτ s hs =>
    ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hs⟩
  have hmemL : ∀ τ ∈ Ioc 0 τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((t₀ - τ, s) : ℝ × ℝ) ∈ Ico (t₀ - τ₂) t₀ ×ˢ Icc (-1 : ℝ) 1 := fun τ hτ s hs =>
    ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, hs⟩
  have hsR := ((convex_Ioc t₀ (t₀ + τ₂)).prod
    (convex_Icc (-1 : ℝ) 1)).isPreconnected.forall_pos_or_forall_neg hX.continuousOn
    fun q hq => hXne q (hsubR hq) hq.1.1.ne'
  have hsL := ((convex_Ico (t₀ - τ₂) t₀).prod
    (convex_Icc (-1 : ℝ) 1)).isPreconnected.forall_pos_or_forall_neg hX.continuousOn
    fun q hq => hXne q (hsubL hq) hq.1.2.ne
  -- the two signs are opposite, since the middle curve of the piece crosses the wall
  have hγc : ContinuousAt (fun t => (b (t, 0)).1) t₀ :=
    ((continuous_fst.comp_continuousOn hcont).comp (Continuous.prodMk_left (0 : ℝ)).continuousOn
      fun t ht => (⟨ht, h0⟩ : ((t, 0) : ℝ × ℝ) ∈ R₁)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hcross : IsCrossingAtB W (fun t => (b (t, 0)).1) t₀ := (hstr 0 h0).2.2
  obtain ⟨σ, hσ, hσside⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ τ ∈ Ioc 0 τ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < P (t₀ + σ * τ, s) 0 ∧ P (t₀ + -σ * τ, s) 0 < 0 := by
    have hIl : Ioo (t₀ - τ₂) t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT (by linarith)
    have hIr : Ioo t₀ (t₀ + τ₂) ∈ 𝓝[>] t₀ := Ioo_mem_nhdsGT (by linarith)
    rcases hψ.eventually_chart_zero_of_isCrossingAtB hγc hx₀e hcross with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · obtain ⟨τl, hτl, hτlI⟩ := (hl.and hIl).exists
      obtain ⟨τr, hτr, hτrI⟩ := (hr.and hIr).exists
      have hql : ((τl, 0) : ℝ × ℝ) ∈ Ico (t₀ - τ₂) t₀ ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hτlI.1.le, hτlI.2⟩, h0⟩
      have hqr : ((τr, 0) : ℝ × ℝ) ∈ Ioc t₀ (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hτrI.1, hτrI.2.le⟩, h0⟩
      have hτl' : P (τl, 0) 0 < 0 := by
        rw [hc0 _ (hsubL hql)]
        exact hτl
      have hτr' : 0 < P (τr, 0) 0 := by
        rw [hc0 _ (hsubR hqr)]
        exact hτr
      have hR := hsR.resolve_right fun h => lt_asymm (h _ hqr) hτr'
      have hL := hsL.resolve_left fun h => lt_asymm (h _ hql) hτl'
      refine ⟨1, Or.inl rfl, fun τ hτ s hs => ⟨?_, ?_⟩⟩
      · rw [one_mul]
        exact hR _ (hmemR τ hτ s hs)
      · rw [neg_one_mul, ← sub_eq_add_neg]
        exact hL _ (hmemL τ hτ s hs)
    · obtain ⟨τl, hτl, hτlI⟩ := (hl.and hIl).exists
      obtain ⟨τr, hτr, hτrI⟩ := (hr.and hIr).exists
      have hql : ((τl, 0) : ℝ × ℝ) ∈ Ico (t₀ - τ₂) t₀ ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hτlI.1.le, hτlI.2⟩, h0⟩
      have hqr : ((τr, 0) : ℝ × ℝ) ∈ Ioc t₀ (t₀ + τ₂) ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hτrI.1, hτrI.2.le⟩, h0⟩
      have hτl' : 0 < P (τl, 0) 0 := by
        rw [hc0 _ (hsubL hql)]
        exact hτl
      have hτr' : P (τr, 0) 0 < 0 := by
        rw [hc0 _ (hsubR hqr)]
        exact hτr
      have hR := hsR.resolve_left fun h => lt_asymm (h _ hqr) hτr'
      have hL := hsL.resolve_right fun h => lt_asymm (h _ hql) hτl'
      refine ⟨-1, Or.inr rfl, fun τ hτ s hs => ⟨?_, ?_⟩⟩
      · rw [neg_one_mul, ← sub_eq_add_neg]
        exact hL _ (hmemL τ hτ s hs)
      · rw [neg_neg, one_mul]
        exact hR _ (hmemR τ hτ s hs)
  have hσ0 : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num
  -- the hypotheses of the model
  have hP0 : ∀ s ∈ Icc (-1 : ℝ) 1, P (t₀, s) 0 = 0 := fun s hs => by
    rw [hc0 _ (hmid s hs), hseg s hs, hex₀]
    rfl
  have hP1 : ∀ s ∈ Icc (-1 : ℝ) 1, P (t₀, s) 1 = 0 := fun s hs => by
    rw [hc1 _ (hmid s hs), hseg s hs, hex₀]
    rfl
  have hmono : StrictMonoOn (fun s => P (t₀, s) 2) (Icc (-1) 1) :=
    (hstr 0 h0).2.1.congr fun s hs => (hc2 _ (hmid s hs)).symm
  have hinjP : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (fderiv ℝ P (t₀, s)) := by
    intro s hs
    have hx : ((t₀, s) : ℝ × ℝ) ∈ R₁ := hR₂R₁ (hmid s hs)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) R₁ ((t₀, s) : ℝ × ℝ) :=
      (((uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))) _
        hx).uniqueMDiffWithinAt
    have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ
        (P (t₀, s)) := hψ.isFibreChart.contMDiff.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) P (t₀, s) :=
      hP.contMDiff.mdifferentiableAt (by simp)
    have hev : b =ᶠ[𝓝[R₁] ((t₀, s) : ℝ × ℝ)] ψ ∘ P := by
      have hopen : (Ioo (t₀ - τ₂) (t₀ + τ₂) ×ˢ univ : Set (ℝ × ℝ)) ∈ 𝓝 ((t₀, s) : ℝ × ℝ) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with q hq hqR₁
      exact (hψP q ⟨⟨hq.1.1.le, hq.1.2.le⟩, hqR₁.2⟩).symm
    have hi := hinj s hs
    rw [hev.mfderivWithin_eq (hψP _ (hmid s hs)).symm,
      mfderivWithin_eq_mfderiv hu (hd1.comp _ hd2), mfderiv_comp _ hd1 hd2,
      mfderiv_eq_fderiv] at hi
    exact Function.Injective.of_comp hi
  have hflip : (fun q : ℝ × ℝ => (fun q : ℝ × ℝ => P (t₀ + σ * q.1, q.2)) (-q.1, q.2)) =
      fun q : ℝ × ℝ => P (t₀ + -σ * q.1, q.2) := by
    funext q
    show P (t₀ + σ * -q.1, q.2) = P (t₀ + -σ * q.1, q.2)
    rw [mul_neg, neg_mul]
  refine ⟨e, ψ, fun q => P (t₀ + σ * q.1, q.2), σ, 0, P (t₀, -1) 2, P (t₀, 1) 2, τ₂, hψ, hσ,
    ⟨hτ₂, hτ₂le⟩, ?_, ?_, fun τ hτ s hs => ?_⟩
  · exact isHalfBand_comp_affine hP hσ0 hP0 hP1 rfl rfl hmono hinjP fun τ hτ s hs => by
      rw [one_mul]
      exact (hσside τ hτ s hs).1
  · rw [hflip]
    exact isHalfBand_comp_affine hP (neg_ne_zero.2 hσ0) hP0 hP1 rfl rfl hmono hinjP
      fun τ hτ s hs => by
        have := (hσside τ hτ s hs).2
        linarith
  · refine hψP _ ⟨?_, hs⟩
    rcases hσ with rfl | rfl
    · exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

end Skein
