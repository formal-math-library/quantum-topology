/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.TangleIsotopyOpens
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# A germ which is vertical over a diagram

The last step of the vertical normal form of a stated tangle of a triangulated surface: a germ
of a tangle which is, near its cores, the family of the vertical bands over the curves of a
diagram has thin bands which are the vertical bands of a small half-width over the diagram.
Hence, if its thin bands are isotopic to those of a parametrised stated tangle, the heights are
admissible for a small half-width and the tangle is isotopic to the stated tangle over the
diagram.

## Main results

* `Skein.exists_isDiagramParam_of_thinIsotopic`: a parametrised stated tangle whose germ has
  thin bands isotopic to those of a germ that is vertical over the curves `y`, `x` with the
  heights `ηc`, `ηa`, near its cores, is isotopic to the stated tangle over these curves, for
  an admissible half-width.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- **A germ which is vertical over a diagram.**  Let `(c, a)` parametrise a stated tangle, and
let `(c', a')` be a germ of a tangle which is near its cores the family of the vertical bands
over the closed curves `y i` and the arcs `x j`, with the heights `ηc i` and `ηa j`:
`c' i (τ, t) = (y i τ, ηc i τ + t)` and `a' j (τ, t) = (x j τ, ηa j τ + t)` for `|t| ≤ τ₀`.  If
the thin bands of `(c', a')` are isotopic to those of `(c, a)`, the transversal variable of the
rectangles being clamped, then the heights are admissible for some half-width `r`, and for every
state the stated tangle of `(c, a)` is isotopic to the stated tangle over the curves. -/
theorem exists_isDiagramParam_of_thinIsotopic {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} (hηa : ∀ j, ContDiff ℝ ∞ (ηa j))
    {c' : Fin n → ℝ × ℝ → S × ℝ} {a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hvert : ∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ₀ →
      Sum.elim c' a' k (s, t) =
        Sum.elim (loopBands lam g y ηc 1) (arcBands lam f x ηa 1) k (s, t))
    (hiso : KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ c c' (KRel.clampArc a) a') :
    ∃ (r : ℝ) (hp : IsDiagramParam lam g y f x ηc ηa r), ∀ σ : Fin m → Bool → ℤˣ,
      (StatedTangle.ofParam hca σ).IsotopicB (faceDiagramTangle hp σ) := by
  have := lam.t2Space
  obtain ⟨ε, hε, hT⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have hT := hT 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨w₀, hw₀, hiso⟩ := hiso
  -- the half-width
  set w : ℝ := min (min ε w₀) (min (τ₀ / 2) (1 / 2)) with hwdef
  have hw : 0 < w := lt_min (lt_min hε hw₀) (lt_min (by positivity) (by norm_num))
  have hwε : w ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hww₀ : w ≤ w₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hwτ : w ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hp' := hT w hw hwε
  -- near the strip the thin bands of the germ are the vertical bands of half-width `w`
  have hwt : ∀ t : ℝ, |t| < 2 → |w * t| ≤ τ₀ := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [abs_nonneg t]
  have hcl : ∀ i s t, |t| < 2 → loopBands lam g y ηc w i (s, t) = thinBand w c' i (s, t) :=
    fun i s t ht => by
      rw [thinBand_apply]
      have := hvert (Sum.inl i) s (mem_univ s) (w * t) (hwt t ht)
      simp only [Sum.elim_inl] at this
      rw [this]
      simp [loopBands, verticalBand]
  have har : ∀ j, ∀ p ∈ bandRect, arcBands lam f x ηa w j p = thinBand w a' j p := by
    rintro j ⟨s, t⟩ ⟨hs, ht⟩
    rw [thinBand_apply]
    have := hvert (Sum.inr j) s hs (w * t)
      (hwt t ((abs_le.2 ht).trans_lt (by norm_num)))
    simp only [Sum.elim_inr] at this
    rw [this]
    simp [arcBands, verticalBand]
  -- the closed curves and their heights are read off the germ: they are smooth and periodic
  have hcore : ∀ i s, c' i (s, 0) = (lam.arcCurve (g i) (y i) s, ηc i s) := fun i s => by
    have := hvert (Sum.inl i) s (mem_univ s) 0 (by simpa using hτ₀.le)
    simpa [loopBands, verticalBand] using this
  have hsm0 : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => c' i (p.1, 0) := fun i =>
    (hg.closed.1 i).comp (contDiff_fst.prodMk contDiff_const).contMDiff
  have hηc : ∀ i, ContDiff ℝ ∞ (ηc i) := fun i => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => (c' i (s, 0)).2 :=
      contMDiff_snd.comp ((hg.closed.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
    have h2 : (fun s : ℝ => (c' i (s, 0)).2) = ηc i := funext fun s => by rw [hcore]
    rw [h2] at h1
    exact h1.contDiff
  have hper : ∀ i τ, ηc i (τ + 1) = ηc i τ := fun i τ => by
    have := congrArg Prod.snd (hg.closed.2.1 i τ 0)
    rwa [hcore, hcore] at this
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (loopBands lam g y ηc w i) :=
    fun i => by
      have h1 : loopBands lam g y ηc w i =
          fun p : ℝ × ℝ => ((c' i (p.1, 0)).1, (c' i (p.1, 0)).2 + w * p.2) := by
        funext p
        rw [hcore]
        rfl
      rw [h1]
      exact (contMDiff_fst.comp (hsm0 i)).prodMk
        ((contMDiff_snd.comp (hsm0 i)).add (contDiff_const.mul contDiff_snd).contMDiff)
  have hband : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (loopBands lam g y ηc w) :=
    IsBandFamily.congr_of_eqOn hp'.1.1 (U := {t : ℝ | |t| < 2})
      (isOpen_lt continuous_abs continuous_const) (fun t ht => ht.trans_lt (by norm_num)) hsm
      (fun i s t => by
        have h1 : lam.arcCurve (g i) (y i) (s + 1) = lam.arcCurve (g i) (y i) s := by
          have := congrArg Prod.fst (hg.closed.2.1 i s 0)
          rwa [hcore, hcore] at this
        simp only [loopBands, verticalBand]
        rw [h1, hper]) hcl
  have hset : bandSet (loopBands lam g y ηc w) = bandSet (thinBand w c') := by
    ext p
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hcl i s t (ht.trans_lt (by norm_num))).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hcl i s t (ht.trans_lt (by norm_num))⟩
  have hparam : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopBands lam g y ηc w)
      (arcBands lam f x ηa w) := (IsTangleParam.congr_closed hp' hband hset).congr_arcs har
  refine ⟨w, ⟨hηc, hper, hηa, hw, hparam⟩, fun σ => ?_⟩
  obtain ⟨h', hiso'⟩ := hca.exists_isotopicB_thinBand_clampArc σ
    (T := StatedTangle.ofParam hca σ) rfl hw hw2
  refine hiso'.trans (hiso w hw hww₀ σ _ _ rfl ?_)
  show (bandSystemSet (loopBands lam g y ηc w) (arcBands lam f x ηa w),
    bandEnds (arcBands lam f x ηa w) σ) = _
  rw [bandSystemSet, hset, KRel.arcBandSet_congr har, KRel.bandEnds_congr har]
  rfl

end Skein
