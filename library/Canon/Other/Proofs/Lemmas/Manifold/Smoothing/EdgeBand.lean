import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelDiscBand

/-!
# The parallel discs of a level disc

A smooth disc in the side `0 ≤ H` of a level in a 3-manifold, cut out by a function `G`
independent of `H` along the rim, is the middle of a family of disjoint discs of that side on which
`G` is constant and whose rims fill the level near its rim.

## Main results

* `Canon.Smoothing.exists_parallelDiscs`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

/-- The parallel discs of a level disc: `d (p, s)` has `G = s`, lies on the level exactly for `p`
on the circle, and the discs reach every point of the level near the rim. -/
theorem exists_parallelDiscs {W O : Set N} {H G : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) (hO : IsOpen O) (hOW : O ⊆ W)
    (hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {φ : closedBall (0 : E2) 1 → N} (hφ : Continuous φ) (hφi : Injective φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : E2)‖ = 1)
    (hdG : ∀ y ∈ range φ, ∃ v : E3, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ))
    (hind : ∀ y ∈ range φ, H y = 0 → ∃ v : E3,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) :
    ∃ (ε : ℝ) (d : E2 × ℝ → N) (X : Set N), 0 < ε ∧ IsOpen X ∧ range φ ⊆ X ∧
      ContinuousOn d (closedBall 0 1 ×ˢ Icc (-ε) ε) ∧ InjOn d (closedBall 0 1 ×ˢ Icc (-ε) ε) ∧
      (∀ q ∈ closedBall 0 1 ×ˢ Icc (-ε) ε,
        d q ∈ O ∧ 0 ≤ H (d q) ∧ (H (d q) = 0 ↔ ‖q.1‖ = 1) ∧ G (d q) = q.2) ∧
      ∀ y ∈ X, H y = 0 → |G y| ≤ ε → ∃ p : E2, ‖p‖ = 1 ∧ d (p, G y) = y := by
  classical
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3) _
  have hint : (𝓡∂ 3).interior N = univ := by rw [← (𝓡∂ 3).compl_boundary, hbd, compl_empty]
  have hHO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O := hH.mono hOW
  have hmemO : ∀ y ∈ range φ, y ∈ O := fun y hy => (hrange.le hy).1
  have hOi : O ⊆ (𝓡∂ 3).interior N := hint ▸ subset_univ _
  have hpair : ∀ x ∈ range φ, H x = 0 → x ∈ pairDomain O G H := fun x hx h0 => by
    obtain ⟨v, hv⟩ : ∃ v : E3, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg x (hOW (hmemO x hx)) h0 (ContinuousLinearMap.ext hall)
    obtain ⟨w, hw0, hw⟩ := hind x hx h0
    obtain ⟨e, he, hxe, heO, hc⟩ := exists_pairChart hO hOi (contMDiffOn_spaceHalfCharts hG)
      (contMDiffOn_spaceHalfCharts hHO) (hmemO x hx)
      ⟨_, fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hHO (hmemO x hx) v).trans h1)⟩
      ⟨_, (mfderiv_spaceHalfCharts_apply hO hHO (hmemO x hx) w).symm.trans hw0,
        fun h1 => hw ((mfderiv_spaceHalfCharts_apply hO hG (hmemO x hx) w).trans h1)⟩
    exact ⟨e, ⟨he, hc⟩, heO, hxe⟩
  have : Nonempty (closedBall (0 : E2) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨δ, X, Ψ, hδ, hX, hXO, hDX, -, hΨ, hΨp⟩ := exists_levelBand hO hOi
    (contMDiffOn_spaceHalfCharts hG) (contMDiffOn_spaceHalfCharts hHO) (isCompact_range hφ)
    (range_nonempty φ) (fun x hx => ⟨(hrange.le hx).1, (hrange.le hx).2.1⟩)
    (fun y hy => by
      obtain ⟨v, hv⟩ := hdG y hy
      exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hmemO y hy) v).trans h0)⟩)
    fun x hx => (eq_or_lt_of_le (hrange.le hx).2.2).imp (fun h => hpair x hx h.symm) id
  let φT : C(closedBall (0 : E2) 1, {y : N | y ∈ O ∧ G y = 0}) :=
    ⟨fun p => ⟨φ p, (hrange.le ⟨p, rfl⟩).1, (hrange.le ⟨p, rfl⟩).2.1⟩, hφ.subtype_mk _⟩
  -- the band contains the product of the disc and an interval
  obtain ⟨V, J, -, hJ, hφV, hJ0, hVJ⟩ := generalized_tube_lemma (isCompact_range φT.continuous)
    (isCompact_singleton (x := (0 : ℝ))) hΨ.isOpen_range (by
      rintro ⟨_, t⟩ ⟨⟨p, rfl⟩, rfl : t = 0⟩
      refine ⟨⟨φ p, hDX ⟨p, rfl⟩⟩, ?_⟩
      obtain ⟨h1, h2, -⟩ := hΨp _ (hDX ⟨p, rfl⟩)
      have h0 : G (φ p) = 0 := (hrange.le ⟨p, rfl⟩).2.1
      exact Prod.ext (Subtype.ext (h2 h0)) (h1.trans h0))
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.1 hJ _ (hJ0 rfl)
  set ε := r / 2
  have : Nonempty X := ⟨⟨φ ⟨0, by simp⟩, hDX ⟨_, rfl⟩⟩⟩
  let e := hΨ.toOpenPartialHomeomorph fun y : X => Ψ y
  have htarget : ∀ p, ∀ s ∈ Icc (-ε) ε, (φT p, s) ∈ e.target := fun p s hs => by
    show (φT p, s) ∈ (fun y : X => Ψ y) '' univ
    rw [image_univ]
    exact hVJ ⟨hφV ⟨p, rfl⟩, hrJ (mem_ball_zero_iff.2 ((abs_le.2 hs).trans_lt (half_lt_self hr)))⟩
  let d : E2 × ℝ → N := fun q =>
    if hq : q.1 ∈ closedBall (0 : E2) 1 then (e.symm (φT ⟨q.1, hq⟩, q.2) : N) else φ ⟨0, by simp⟩
  have hdval : ∀ (p : closedBall (0 : E2) 1) (s : ℝ), d ((p : E2), s) = e.symm (φT p, s) :=
    fun p s => dif_pos p.2
  have hspec : ∀ (p : closedBall (0 : E2) 1), ∀ s ∈ Icc (-ε) ε,
      d ((p : E2), s) ∈ X ∧ Ψ (d ((p : E2), s)) = (φT p, s) := fun p s hs => by
    rw [hdval]
    exact ⟨(e.symm (φT p, s)).2, e.right_inv (htarget p s hs)⟩
  refine ⟨ε, d, X, half_pos hr, hX, hDX, ?_, ?_, fun q hq => ?_, fun y hy h0 hG0 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hq : ∀ q : (closedBall (0 : E2) 1 ×ˢ Icc (-ε) ε : Set (E2 × ℝ)),
        d q = ((e.symm (φT ⟨q.1.1, q.2.1⟩, q.1.2) : X) : N) := fun q => dif_pos q.2.1
    simp only [Set.domRestrict_def, hq]
    exact continuous_subtype_val.comp (e.continuousOn_symm.comp_continuous
      ((φT.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val)) fun q => htarget _ _ q.2.2)
  · rintro ⟨p, s⟩ ⟨hp, hs⟩ ⟨p', s'⟩ ⟨hp', hs'⟩ he
    have h1 := (hspec ⟨p, hp⟩ s hs).2
    rw [he, (hspec ⟨p', hp'⟩ s' hs').2] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext (congrArg Subtype.val (hφi (congrArg Subtype.val h2))).symm h3.symm
  · obtain ⟨p, s⟩ := q
    obtain ⟨hp, hs⟩ := hq
    obtain ⟨hdX, hdΨ⟩ := hspec ⟨p, hp⟩ s hs
    obtain ⟨h1, -, h3⟩ := hΨp _ hdX
    rw [hdΨ] at h1 h3
    have hnn : 0 ≤ H (φ ⟨p, hp⟩) := (hrange.le ⟨_, rfl⟩).2.2
    have h4 : min (H (φ ⟨p, hp⟩)) δ = min (H (d (p, s))) δ := h3
    refine ⟨hXO hdX, (le_min hnn hδ.le).trans (h4.le.trans (min_le_left _ _)), ?_, h1.symm⟩
    rw [← hrim ⟨p, hp⟩]
    constructor <;> intro h <;> rw [h, min_eq_left hδ.le] at h4
    · exact (min_choice _ δ).elim (fun h' => h'.symm.trans h4) fun h' =>
        absurd (h'.symm.trans h4) hδ.ne'
    · exact (min_choice _ δ).elim (fun h' => h'.symm.trans h4.symm) fun h' =>
        absurd (h'.symm.trans h4.symm) hδ.ne'
  · obtain ⟨h1, -, h3⟩ := hΨp y hy
    rw [h0, min_eq_left hδ.le] at h3
    have hx0 : H (Ψ y).1 = 0 := (min_choice _ δ).elim (fun h' => h'.symm.trans h3) fun h' =>
      absurd (h'.symm.trans h3) hδ.ne'
    obtain ⟨p, hp⟩ := hrange.ge ⟨(Ψ y).1.2.1, (Ψ y).1.2.2, hx0.ge⟩
    refine ⟨p, (hrim p).1 (hp ▸ hx0), ?_⟩
    have hΨy : (φT p, G y) = e ⟨y, hy⟩ := Prod.ext (Subtype.ext hp) h1.symm
    rw [hdval, hΨy, e.left_inv (mem_univ _)]

end Canon.Smoothing

end
