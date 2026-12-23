/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupChart
import Canon.Lemmas.Skein.Wall.CupFlat
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.ExchangePicture
import Canon.Lemmas.Skein.Wall.NeedleCrossing
import Canon.Lemmas.Skein.Wall.NeedleHeight
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallNear

/-!
# A needle pushed through the wall is a cup move

Let the core of a component of a germ of a tangle be, along an arc, a curve
`s ↦ (xa, Ys s, h (Ys s))` in the plane `x = xa` beside the wall of a wall chart.  The needle of
size `μ` at a point of the arc (`Skein.KRel.needleProfile`, `Skein.KRel.needleBox`) pushes a
finger of the strand through the wall.  This file proves that, for small `μ`, the germ and its
image under the needle have vertical realisations which differ by a cup move through the wall
(`Skein.StatedTangle.IsWallCupMove`).

## Main results

* `Skein.KRel.exists_pos_window`: a window of a curve of the line with nonzero derivative.
* `Skein.KRel.IsTangleGerm.exists_pos_forall_sameParam_of_mem`: thin transversals of a germ meet
  a closed set only near the parameters whose core point lies in it.
* `Skein.KRel.FramingHomotopic.comp_diffeomorph`: the image under a diffeomorphism of framings
  in one class.
* `Skein.KRel.IsWallChart.exists_isWallCupMove_needle`: the cup move.

## Implementation notes

The realisation `T` is the tangle of the thin bands of width `μ / 4` of a framing which is the
exact vertical ribbon along the strand (`Skein.KRel.IsWallChart.exists_flatStrand_thinBand`), and
`T'` is its image under the needle.  In the box of the needle `T` is the ribbon
(`Skein.KRel.IsTangleGerm.exists_pos_forall_sameParam_of_mem`), which the chart of the cup move
(`Skein.KRel.IsWallChart.exists_cupChart_needle`) carries to the standard strand and its image to
the standard finger; the crossings of the finger with the wall are vertical and transversal
(`Skein.KRel.IsWallChart.isVerticalCrossing_needle`) and have distinct heights
(`Skein.KRel.IsWallChart.needle_height_injective`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Two facts of calculus -/

/-- A box of `ℝ³` is compact. -/
theorem isCompact_setOf_abs_le (A y₀ zc ρ : ℝ) :
    IsCompact {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ A ∧ |q 1 - y₀| ≤ ρ ∧ |q 2 - zc| ≤ ρ} := by
  have h : {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ A ∧ |q 1 - y₀| ≤ ρ ∧ |q 2 - zc| ≤ ρ} =
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
        Set.pi univ fun i => Icc (![-A, y₀ - ρ, zc - ρ] i) (![A, y₀ + ρ, zc + ρ] i) := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_pi, mem_univ, forall_const, Fin.forall_fin_succ,
      mem_Icc, abs_le, abs_sub_comm]
    simp
    intro _ _
    constructor <;> rintro ⟨⟨h3, h4⟩, h5, h6⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun i => isCompact_Icc

/-- **A window of a curve with nonzero derivative.**  Let `Ys` be smooth with nonzero derivative
on `[s₁, s₂]`, and let `[sc - r, sc + r]` lie in `[s₁, s₂]`.  There is `ρ > 0` such that the
parameters of `[s₁, s₂]` at which `Ys` is within `ρ` of `Ys sc` lie in `(sc - r, sc + r)`, and
every value within `ρ` of `Ys sc` is taken there. -/
theorem exists_pos_window {Ys : ℝ → ℝ} (hYs : ContDiff ℝ ∞ Ys) {s₁ s₂ sc r : ℝ} (hr : 0 < r)
    (hsub : Icc (sc - r) (sc + r) ⊆ Icc s₁ s₂) (hYs' : ∀ s ∈ Icc s₁ s₂, deriv Ys s ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ s ∈ Icc s₁ s₂, |Ys s - Ys sc| ≤ ρ → s ∈ Ioo (sc - r) (sc + r)) ∧
      ∀ y : ℝ, |y - Ys sc| ≤ ρ → ∃ s ∈ Ioo (sc - r) (sc + r), Ys s = y := by
  have hsc : sc ∈ Icc s₁ s₂ := hsub ⟨by linarith, by linarith⟩
  -- `Ys` is injective on `[s₁, s₂]`, by Rolle
  have hinj : InjOn Ys (Icc s₁ s₂) := by
    have key : ∀ a ∈ Icc s₁ s₂, ∀ b ∈ Icc s₁ s₂, a < b → Ys a ≠ Ys b := by
      intro a ha b hb hab heq
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hab hYs.continuous.continuousOn heq
      exact hYs' c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hc0
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact absurd heq (key a ha b hb h)
    · exact h
    · exact absurd heq.symm (key b hb a ha h)
  -- the values on the rest of `[s₁, s₂]` stay away from `Ys sc`
  have hC : IsCompact (Ys '' (Icc s₁ s₂ \ Ioo (sc - r) (sc + r))) :=
    (isCompact_Icc.diff isOpen_Ioo).image hYs.continuous
  have hnot : Ys sc ∉ Ys '' (Icc s₁ s₂ \ Ioo (sc - r) (sc + r)) := by
    rintro ⟨s, ⟨hs, hs'⟩, heq⟩
    rw [hinj hs hsc heq] at hs'
    exact hs' ⟨by linarith, by linarith⟩
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl (Ys sc) hnot
  -- the values near `Ys sc` are taken near `sc`
  have hstrict : HasStrictDerivAt Ys (deriv Ys sc) sc :=
    hYs.contDiffAt.hasStrictDerivAt (by simp)
  have hmap : Ys '' Ioo (sc - r) (sc + r) ∈ 𝓝 (Ys sc) := by
    rw [← hstrict.map_nhds_eq (hYs' sc hsc)]
    exact Filter.image_mem_map (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.mem_nhds_iff.1 hmap
  refine ⟨min ρ₁ ρ₂ / 2, by positivity, fun s hs hsρ => ?_, fun y hy => ?_⟩
  · by_contra hs'
    have h1 : Ys s ∈ Metric.ball (Ys sc) ρ₁ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have := min_le_left ρ₁ ρ₂
      linarith
    exact hρ₁sub h1 ⟨s, ⟨hs, hs'⟩, rfl⟩
  · have h1 : y ∈ Metric.ball (Ys sc) ρ₂ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have := min_le_right ρ₁ ρ₂
      linarith
    obtain ⟨s, hs, rfl⟩ := hρ₂sub h1
    exact ⟨s, hs, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-! ### Germs -/

/-- Parameters which are the same point of a germ of a tangle differ by an integer, and the
transversals at parameters which differ by this integer are the same. -/
theorem SameParam.exists_intCast_add {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k k' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam k k' s s') :
    ∃ z : ℤ, s' = s + z ∧ ∀ s'' t : ℝ, Sum.elim c a k (s'', t) = Sum.elim c a k' (s'' + z, t) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact ⟨0, by simp, by simp⟩
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    exact ⟨z, Eq.refl _, fun s'' t => (apply_add_int_of_periodic (hg.closed.2.1 i) z s'' t).symm⟩

/-- A diffeomorphism of the thickened surface which fixes the points over the boundary carries
framings of the same cores in the same class to framings of the same cores in the same
class. -/
theorem FramingHomotopic.comp_diffeomorph {X : Set S} {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (h : FramingHomotopic I X c c' a a')
    (Θ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Θ x = x) :
    FramingHomotopic I X (fun i q => Θ (c i q)) (fun i q => Θ (c' i q))
      (fun j q => Θ (a j q)) fun j q => Θ (a' j q) := by
  obtain ⟨C, A, hG, rfl, rfl, rfl, rfl, hcore⟩ := h
  refine ⟨fun u i q => Θ (C u i q), fun u j q => Θ (A u j q),
    ⟨fun i => Θ.contMDiff.comp (hG.1 i), fun j => Θ.contMDiff.comp_contMDiffOn (hG.2.1 j),
      fun u hu => (hG.2.2 u hu).comp_diffeomorph Θ hfix⟩, rfl, rfl, rfl, rfl,
    fun u hu k s hs => ?_⟩
  rw [core_comp, core_comp, hcore u hu k s hs]

/-! ### Thin transversals of a germ -/

/-- **Thin transversals meet a closed set only near the parameters whose core point lies in
it.**  Let `N` be a closed set and `U` an open set of parameters of the component `k` of a germ
of a tangle, such that every parameter whose core point lies in `N` is the same point as a
parameter of `U`.  Then, up to a width `ε > 0`, every parameter whose transversal meets `N` is
the same point as a parameter of `U`. -/
theorem IsTangleGerm.exists_pos_forall_sameParam_of_mem {X : Set S}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {N : Set (S × ℝ)} (hN : IsClosed N) (k : Fin n ⊕ Fin m) {U : Set ℝ} (hU : IsOpen U)
    (hcore : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', core c a k' s' ∈ N →
      ∃ s ∈ U, SameParam k' k s' s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', ∀ τ : ℝ, |τ| ≤ ε →
      Sum.elim c a k' (s', τ) ∈ N → ∃ s ∈ U, SameParam k' k s' s := by
  have hG := hg.isTangleGermFamily_const
  have hk : ∀ k' : Fin n ⊕ Fin m, ∃ ε : ℝ, 0 < ε ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ {s' : ℝ | ∃ s ∈ U, SameParam k' k s' s}ᶜ),
      ∀ τ : ℝ, |τ| ≤ ε → Sum.elim c a k' (q.2, τ) ∈ Nᶜ := by
    intro k'
    have hQ : IsCompact (Icc (0 : ℝ) 1 ∩ {s' : ℝ | ∃ s ∈ U, SameParam k' k s' s}ᶜ) :=
      isCompact_Icc.inter_right (isOpen_setOf_exists_sameParam k' k hU).isClosed_compl
    exact hG.exists_pos_forall_mem_of_isCompact k' continuous_id hN.isOpen_compl
      (isCompact_Icc.prod hQ) (fun q hq => Icc_subset_coreDom k' hq.2.1) fun q hq hqN =>
        hq.2.2 (hcore k' q.2 (Icc_subset_coreDom k' hq.2.1) hqN)
  choose δ hδ hδk using hk
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_le_of_finite hδ
  refine ⟨ε, hε, fun k' s' hs' τ hτ hτN => ?_⟩
  by_contra hno
  obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k' hs'
  refine hδk k' (0, s₀) ⟨left_mem_Icc.2 zero_le_one, hs₀, fun ⟨s, hs, h⟩ => ?_⟩ τ
    (hτ.trans (hεδ k')) ?_
  · exact hno ⟨s, hs, hsame.trans h⟩
  · show Sum.elim c a k' (s₀, τ) ∈ N
    rw [← hsame.sumElim_eq hg τ]
    exact hτN

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-! ### The cup move -/

/-- **A needle pushed through the wall is a cup move.**  Let `(c, a)` be a germ of a tangle with
cores in good position.  Suppose that along the arc `s₁ ≤ s ≤ s₂` of parameters of the
component `k` the core is, in the wall chart, the curve `s ↦ (xa, Ys s, h (Ys s))` in the plane
`x = xa` beside the wall, with `Ys` of nonzero derivative and `h` a diffeomorphism of the line;
that the box `|x| ≤ 3 |xa|`, `y ∈ [Y₁, Y₂]`, `z ∈ [Z₁, Z₂]` of the chart, which contains the
point of parameter `sc` in its interior, contains no other point of the cores; and that no wall
point of the cores over the component of the wall through the chart has its height in
`[Z₁, Z₂]`.  Then for every small `μ > 0` the germ `(c, a)` and its image under the needle of
size `μ` at the point of parameter `sc` have vertical realisations related by a cup move through
the wall.

The needle is a diffeomorphism `Ξ` which in the wall chart is the shear with the profile
`needleProfile xa κ χ ζ`, `κ y = 2 (h y - zc) / μ`, `ζ z = heightCut ((z - zc) / μ)`, for the
height `zc = h (Ys sc)` of the centre and a cut-off `χ` with values in `[0, 1]`, equal to `1`
near `Ys sc`, and which is the identity off the chart.  The hypothesis `hfrme` is the existence
of vertical realisations of germs with cores in good position. -/
theorem IsWallChart.exists_isWallCupMove_needle [T2Space S]
    (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ)
    (hfrme : ∀ {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I (I.boundary S) c a) (hgood : IsCoreGood o W c a)
    {k : Fin n ⊕ Fin m} {s₁ s₂ sc : ℝ} (hsc : sc ∈ Ioo s₁ s₂) (hlt : s₂ - s₁ < 1)
    (hI : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    {xa : ℝ} (hxa : xa ≠ 0) {Ys h : ℝ → ℝ} (hYs : ContDiff ℝ ∞ Ys)
    (hYs' : ∀ s ∈ Icc s₁ s₂, deriv Ys s ≠ 0) (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, deriv h y ≠ 0)
    (hhsurj : Surjective h)
    (hflat : ∀ s ∈ Icc s₁ s₂, core c a k s = ψ !₂[xa, Ys s, h (Ys s)])
    {Y₁ Y₂ Z₁ Z₂ : ℝ} (hY : Ys sc ∈ Ioo Y₁ Y₂) (hZ : h (Ys sc) ∈ Ioo Z₁ Z₂)
    (hiso : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      core c a k' s' ∈ ψ '' {q | |q 0| ≤ 3 * |xa| ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} →
      ∃ s ∈ Icc s₁ s₂, SameParam k' k s' s)
    (hgap : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', (core c a k' s').1 ∈ W →
      connectedComponentIn W (core c a k' s').1 = connectedComponentIn W (e.symm 0) →
      (core c a k' s').2 ∉ Icc Z₁ Z₂)
    {χ : ℝ → ℝ} (hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ᶠ y in 𝓝 (Ys sc), χ y = 1) (σ : Fin m → Bool → ℤˣ) :
    ∃ μ₀ > 0, ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∀ Ξ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      (∀ q, Ξ (ψ q) = ψ (xShear (needleProfile xa (fun y => 2 * (h y - h (Ys sc)) / μ) χ
        fun z => heightCut ((z - h (Ys sc)) / μ)) q)) →
      (∀ x, x ∉ range ψ → Ξ x = x) →
      ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T ∧
        IsVerticalRealisation I W (fun i q => Ξ (c i q)) (fun j q => Ξ (a j q)) σ T' ∧
        StatedTangle.IsWallCupMove o W T T' := by
  -- the framing which is the exact vertical ribbon along the strand
  obtain ⟨c', a', r, w₁, hr, hw₁, hrsub, hF, hflat', hthin⟩ :=
    hψ.exists_flatStrand_thinBand hW hfrme hg hgood hsc hlt hI hxa hYs hYs' hh hflat
  have hg' := hF.isTangleGerm_right
  have hsame := hF.sameCores
  obtain ⟨hinv, εh, -, hinvc, -, hh2, -, -⟩ := exists_contDiff_inverse hh hh' hhsurj
  have hinj : Injective h := LeftInverse.injective hh2
  have hrsub' : Icc (sc - r) (sc + r) ⊆ Icc s₁ s₂ := hrsub.trans Ioo_subset_Icc_self
  -- the radius of the neighbourhood of the centre
  obtain ⟨ρ₁, hρ₁, hwin1, hwin2⟩ := exists_pos_window hYs hr hrsub' hYs'
  obtain ⟨ρ₂, hρ₂, hχρ⟩ := Metric.eventually_nhds_iff.1 hχ1
  obtain ⟨ρ, hρ, hρ1, hρ2, hρY1, hρY2, hρZ1, hρZ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ < ρ₂ ∧
      ρ ≤ Ys sc - Y₁ ∧ ρ ≤ Y₂ - Ys sc ∧ ρ ≤ h (Ys sc) - Z₁ ∧ ρ ≤ Z₂ - h (Ys sc) := by
    refine ⟨min (min ρ₁ (ρ₂ / 2)) (min (min (Ys sc - Y₁) (Y₂ - Ys sc))
      (min (h (Ys sc) - Z₁) (Z₂ - h (Ys sc)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hY.1
      have h2 := hY.2
      have h3 := hZ.1
      have h4 := hZ.2
      simp only [lt_min_iff]
      exact ⟨⟨hρ₁, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η₀, hη₀, hη⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ y, |h y - h (Ys sc)| ≤ η₀ → |y - Ys sc| ≤ ρ := by
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.continuousAt_iff.1 (hinvc.continuous.continuousAt (x := h (Ys sc))) ρ hρ
    refine ⟨δ / 2, by positivity, fun y hy => ?_⟩
    have h1 := hδ' (x := h y) (by rw [Real.dist_eq]; linarith)
    rw [hh2, hh2, Real.dist_eq] at h1
    exact h1.le
  -- the closed neighbourhood of the centre, and the parameters of the points of the bands in it
  set N₀ : Set (S × ℝ) :=
    ψ '' {q | |q 0| ≤ 3 * |xa| ∧ |q 1 - Ys sc| ≤ ρ ∧ |q 2 - h (Ys sc)| ≤ ρ} with hN₀def
  have hN₀ : IsClosed N₀ :=
    ((isCompact_setOf_abs_le _ _ _ _).image hψ.isFibreChart.contMDiff.continuous).isClosed
  have hcoreN : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', core c' a' k' s' ∈ N₀ →
      ∃ s ∈ Ioo (sc - r) (sc + r), SameParam k' k s' s := by
    intro k' s' hs' hN
    rw [hsame k' s' hs'] at hN
    obtain ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ := hN
    have hq1' := abs_le.1 hq1
    have hq2' := abs_le.1 hq2
    obtain ⟨s, hs, hss⟩ := hiso k' s' hs'
      ⟨q, ⟨hq0, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hq⟩
    refine ⟨s, hwin1 s hs ?_, hss⟩
    have h1 : core c a k' s' = ψ !₂[xa, Ys s, h (Ys s)] := by rw [hss.core_eq hg, hflat s hs]
    have h2 : q = !₂[xa, Ys s, h (Ys s)] := hψ.isFibreChart.injective (hq.trans h1)
    have h3 : q 1 = Ys s := by rw [h2]; simp
    rw [← h3]
    exact hq1.trans hρ1
  obtain ⟨w₂, hw₂, hiso2⟩ := hg'.exists_pos_forall_sameParam_of_mem hN₀ k isOpen_Ioo hcoreN
  obtain ⟨w₃, hw₃, hheight⟩ :=
    hg'.isTangleGermFamily_const.exists_pos_forall_abs_height_sub_lt (γ := ρ / 2) (by positivity)
  refine ⟨min (min (4 * w₁) (4 * w₂)) (min (min (4 * w₃) (2 * η₀ / 3)) (ρ / 3)),
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity)),
    fun μ hμ hμ₀ Ξ hΞ hΞ' => ?_⟩
  have hμ1 : μ / 4 ≤ w₁ := by
    have := hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hμ2 : μ / 4 ≤ w₂ := by
    have := hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hμ3 : μ / 4 ≤ w₃ := by
    have := hμ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have hμη : 3 * μ / 2 ≤ η₀ := by
    have := hμ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hμρ : 3 * μ ≤ ρ := by
    have := hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hw : 0 < μ / 4 := by positivity
  have hwt : ∀ t ∈ Icc (-1 : ℝ) 1, |μ / 4 * t| ≤ μ / 4 := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    have : |t| ≤ 1 := abs_le.2 ht
    nlinarith
  obtain ⟨hT, hvc, hva, hdist⟩ := hthin (μ / 4) hw hμ1
  have hχμ : ∀ y, |h y - h (Ys sc)| < μ / 2 → χ y = 1 := fun y hy =>
    hχρ (by rw [Real.dist_eq]; exact lt_of_le_of_lt (hη y (by linarith)) hρ2)
  have hBoxN : ψ '' needleBox xa h (h (Ys sc)) μ ⊆ N₀ := by
    rintro _ ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
    exact ⟨q, ⟨hq0, hη _ (hq1.trans hμη), hq2.trans hμρ⟩, rfl⟩
  -- a transversal which meets the neighbourhood is a transversal of the strand
  have hKF : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' k' (s', μ / 4 * t) ∈ N₀ →
      ∃ s ∈ Ioo (sc - r) (sc + r), SameParam k' k s' s := fun k' s' hs' t ht hN =>
    hiso2 k' s' hs' (μ / 4 * t) ((hwt t ht).trans hμ2) hN
  have hribbon : ∀ s ∈ Ioo (sc - r) (sc + r), ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' k (s, μ / 4 * t) = ψ !₂[xa, Ys s, h (Ys s) + μ / 4 * t] := fun s hs t ht =>
    hflat' s (Ioo_subset_Icc_self hs) _ ((hwt t ht).trans hμ1)
  -- the tangle in the box of the needle
  have hB : bandSystemSet (thinBand (μ / 4) c') (thinBand (μ / 4) a') ∩
      ψ '' needleBox xa h (h (Ys sc)) μ =
      ψ '' {q | q 0 = xa ∧ |h (q 1) - h (Ys sc)| ≤ 3 * μ / 2 ∧ |q 2 - h (q 1)| ≤ μ / 4} := by
    ext x
    constructor
    · rintro ⟨hxB, hxbox⟩
      obtain ⟨k', s', hs', t, ht, rfl⟩ := exists_of_mem_bandSystemSet_thinBand hxB
      obtain ⟨s, hs, hss⟩ := hKF k' s' hs' t ht (hBoxN hxbox)
      rw [hss.sumElim_eq hg' _, hribbon s hs t ht] at hxbox ⊢
      obtain ⟨q, hq, hqe⟩ := hxbox
      rw [hψ.isFibreChart.injective hqe] at hq
      refine mem_image_of_mem ψ ⟨by simp, ?_, ?_⟩
      · simpa using hq.2.1
      · have := hwt t ht
        simpa using this
    · rintro ⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩
      obtain ⟨s, hs, hsy⟩ := hwin2 (q 1) ((hη _ (hq1.trans hμη)).trans hρ1)
      have hq : Sum.elim c' a' k (s, q 2 - h (q 1)) = ψ q := by
        rw [hflat' s (Ioo_subset_Icc_self hs) _ (hq2.trans hμ1), hsy, add_sub_cancel, ← hq0]
        exact congrArg ψ (eq_vec3 q).symm
      refine ⟨(mem_bandSystemSet_thinBand_iff hw).2 ⟨k, s,
        interior_subset (hI (hrsub' (Ioo_subset_Icc_self hs))), _, hq2, hq⟩,
        mem_image_of_mem ψ ⟨?_, hq1, ?_⟩⟩
      · rw [hq0]
        have := abs_nonneg xa
        linarith
      · have h5 : |q 2 - h (Ys sc)| ≤ |q 2 - h (q 1)| + |h (q 1) - h (Ys sc)| := by
          have := abs_add_le (q 2 - h (q 1)) (h (q 1) - h (Ys sc))
          rwa [sub_add_sub_cancel] at this
        linarith
  -- no point of the tangle over the component of the wall has its height near the centre
  have hgapB : ∀ p ∈ bandSystemSet (thinBand (μ / 4) c') (thinBand (μ / 4) a'),
      p.1 ∈ connectedComponentIn W (e.symm 0) →
      p.2 ∉ Icc (h (Ys sc) - μ) (h (Ys sc) + μ) := by
    intro p hp hpc hpz
    have hpW : p.1 ∈ W := connectedComponentIn_subset _ _ hpc
    obtain ⟨k', s', hs', t, ht, rfl⟩ := exists_of_mem_bandSystemSet_thinBand hp
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hshadow : (core c' a' k' s').1 = (Sum.elim c' a' k' (s', μ / 4 * t)).1 := by
      rcases k' with i | j
      · have hv := hvc i (s', t) ht (by rwa [thinBand_apply])
        have := hv.1 0 h0
        simpa [thinBand_apply] using this
      · have hv := hva j (s', t) ⟨hs', ht⟩ (by rwa [thinBand_apply])
        have := hv.1 0 h0
        simpa [thinBand_apply] using this
    have hcW : (core c a k' s').1 ∈ W := by
      rw [← hsame k' s' hs', hshadow]
      exact hpW
    have hcc : connectedComponentIn W (core c a k' s').1 =
        connectedComponentIn W (e.symm 0) := by
      rw [← hsame k' s' hs', hshadow]
      exact (connectedComponentIn_eq hpc).symm
    refine hgap k' s' hs' hcW hcc ?_
    have hht := hheight 0 (left_mem_Icc.2 zero_le_one) k' s' hs' (μ / 4 * t)
      ((hwt t ht).trans hμ3)
    rw [hsame k' s' hs', abs_lt] at hht
    exact ⟨by linarith [hpz.1], by linarith [hpz.2]⟩
  -- the needle fixes the points over the boundary
  have hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ξ x = x := fun x hx =>
    hΞ' x fun hr => (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hψ.isInteriorPoint (hψ.mem_range_iff.1 hr), hx⟩
  have hTΞ := hT.comp_diffeomorph Ξ hfix
  have hTset : (StatedTangle.ofParam hTΞ σ).1.1 =
      Ξ '' bandSystemSet (thinBand (μ / 4) c') (thinBand (μ / 4) a') :=
    TangleStack.bandSystemSet_comp Ξ _ _
  -- near a transversal which meets the neighbourhood the band is the ribbon along the strand
  have hnear : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      (∃ t ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' k' (s', μ / 4 * t) ∈ N₀) →
      ∃ z : ℝ, deriv Ys (s' + z) ≠ 0 ∧ ∀ᶠ s in 𝓝 s', ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c' a' k' (s, μ / 4 * t) =
          ψ !₂[xa, Ys (s + z), h (Ys (s + z)) + μ / 4 * t] := by
    rintro k' s' hs' ⟨t, ht, hN⟩
    obtain ⟨s₀, hs₀, hss⟩ := hKF k' s' hs' t ht hN
    obtain ⟨z, rfl, hz⟩ := hss.exists_intCast_add hg'
    refine ⟨z, hYs' _ (hrsub' (Ioo_subset_Icc_self hs₀)), ?_⟩
    have hopen : ∀ᶠ s in 𝓝 s', s + (z : ℝ) ∈ Ioo (sc - r) (sc + r) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hs₀)
    filter_upwards [hopen] with s hs t ht
    rw [hz, hribbon _ hs t ht]
  refine ⟨StatedTangle.ofParam hT σ, StatedTangle.ofParam hTΞ σ,
    isVerticalRealisation_ofParam σ hw hF hT ⟨hvc, hva, hdist⟩,
    ⟨fun i q => Ξ (c' i q), fun j q => Ξ (a' j q), μ / 4, hw, hF.comp_diffeomorph Ξ hfix, hTΞ,
      rfl, ?_, ?_, ?_⟩, ?_⟩
  · rintro i ⟨s, t⟩ hp hpW
    have hcont : ContinuousAt (fun s' => thinBand (μ / 4) c' i (s', t)) s := by
      have h1 : (fun s' => thinBand (μ / 4) c' i (s', t)) = fun s' => c' i (s', μ / 4 * t) :=
        funext fun s' => thinBand_apply _ _ _ _ _
      rw [h1]
      exact ((hg'.closed.1 i).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt
    have hfl : (∃ t' ∈ Icc (-1 : ℝ) 1, thinBand (μ / 4) c' i (s, t') ∈ N₀) →
        ∃ z : ℝ, deriv Ys (s + z) ≠ 0 ∧ ∀ᶠ s' in 𝓝 s, ∀ t' ∈ Icc (-1 : ℝ) 1,
          thinBand (μ / 4) c' i (s', t') =
            ψ !₂[xa, Ys (s' + z), h (Ys (s' + z)) + μ / 4 * t'] := by
      simpa only [thinBand_apply, Sum.elim_inl] using hnear (Sum.inl i) s (mem_univ _)
    exact hψ.isVerticalCrossing_needle hxa hh hh' hYs hμ hw le_rfl hχμ hΞ hΞ' hN₀ hBoxN hp hcont
      (hvc i (s, t) hp) hfl hpW
  · rintro j ⟨s, t⟩ hp hpW
    have hs : s ∈ Ioo (0 : ℝ) 1 := by
      by_contra hnot
      have hend : s = 0 ∨ s = 1 := by
        rcases hp.1.1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · rcases hp.1.2.eq_or_lt with h1 | h1
          · exact Or.inr h1
          · exact absurd ⟨h0, h1⟩ hnot
      have hb : (thinBand (μ / 4) a' j (s, t)).1 ∈ I.boundary S := by
        rw [thinBand_apply]
        exact (hg'.fst_mem_boundary_iff j hp.1 _).2 hend
      have hpW' : (Ξ (thinBand (μ / 4) a' j (s, t))).1 ∈ W := hpW
      rw [hfix _ hb] at hpW'
      exact hW.disjoint_boundary.le_bot ⟨hpW', hb⟩
    have hcont : ContinuousAt (fun s' => thinBand (μ / 4) a' j (s', t)) s := by
      have h1 : (fun s' => thinBand (μ / 4) a' j (s', t)) = fun s' => a' j (s', μ / 4 * t) :=
        funext fun s' => thinBand_apply _ _ _ _ _
      rw [h1]
      have h2 : ContinuousAt (a' j) (s, μ / 4 * t) :=
        (hg'.contMDiffOn j).continuousOn.continuousAt
          (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem)
      exact h2.comp (f := fun s' : ℝ => (s', μ / 4 * t))
        (continuous_id.prodMk continuous_const).continuousAt
    have hfl : (∃ t' ∈ Icc (-1 : ℝ) 1, thinBand (μ / 4) a' j (s, t') ∈ N₀) →
        ∃ z : ℝ, deriv Ys (s + z) ≠ 0 ∧ ∀ᶠ s' in 𝓝 s, ∀ t' ∈ Icc (-1 : ℝ) 1,
          thinBand (μ / 4) a' j (s', t') =
            ψ !₂[xa, Ys (s' + z), h (Ys (s' + z)) + μ / 4 * t'] := by
      simpa only [thinBand_apply, Sum.elim_inr] using hnear (Sum.inr j) s hp.1
    exact hψ.isVerticalCrossing_needle hxa hh hh' hYs hμ hw le_rfl hχμ hΞ hΞ' hN₀ hBoxN hp.2
      hcont (hva j (s, t) hp) hfl hpW
  · rw [hTset]
    exact hψ.needle_height_injective hxa hinj hμ hχμ hΞ hΞ'
      (hB.subset.trans (image_mono fun q hq => ⟨hq.1, hq.2.2⟩)) hgapB hdist
  · obtain ⟨ψ₂, f, ε, hdisc, hf, hε, hs1, hs2, hs3, hs4⟩ :=
      hψ.exists_cupChart_needle hxa hh hh' hhsurj hχ01 hμ hχμ hΞ hΞ' hB hgapB
    refine ⟨ψ₂, f, ε, hdisc, hf, hε, hs1, ?_, ?_, ?_, hs4⟩
    · rw [hTset]
      exact hs2
    · rw [hTset]
      exact hs3
    · refine (bandEnds_comp_of_eq Ξ (thinBand (μ / 4) a') σ fun j t ht s _ => hfix _ ?_).symm
      rw [thinBand_apply]
      have ht' : t = 0 ∨ t = 1 := by simpa using ht
      exact (hg'.fst_mem_boundary_iff j (by rcases ht' with rfl | rfl <;> simp) _).2 ht'

end Skein.KRel
