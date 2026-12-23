/-
Strands of the cube as strips of a triangular cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.TriangularChart
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.CoreTube

/-!
# Strands of the cube as strips of a triangular cell

A one-strand move in a cell `Γ` of the standard cube replaces a strip of the cell by another
one.  The strips are known in the coordinates of the cube, as maps `σ`, whereas the move is made
in the coordinates of the cell, on the strip `Γ⁻¹ ∘ σ`.  This file makes the transfer: a smooth
strand of the cube which lies in the cell, is the flat strip of the cell near its two ends, and
is an injective immersion on the rectangle `[-3, 3] × [-1, 1]`, is the image under `Γ` of a strip
of the cell.

## Main definitions and statements

* `Skein.KCF.exists_contDiff_comp_eq`: the strip, from the strand near the rectangle.
* `Skein.KCF.exists_isStripOn_of_picture`: a strand of the picture in a cell is a strip of the
  cell.
* `Skein.KCF.IsPlanStrand`: a strand of the cube with a good plan in a triangular cell.
* `Skein.KCF.IsPlanStrand.exists_isStripOn`: such a strand is a strip of the cell.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

/-! ### The strip of a strand -/

/-- Let `Γ` be an injective oriented coordinate ball of `ℝ³` and `σ` a map of the plane which,
near the rectangle `[-2, 2] × [-1, 1]`, is smooth with values in the range of `Γ`, and is the
image of the flat strip where `2 ≤ |t|`.  Then there is a smooth map `S` of the plane which is
the flat strip for `2 ≤ |t|`, with `Γ ∘ S = σ` near the rectangle. -/
theorem exists_contDiff_comp_eq {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΓ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ) (hinj : Function.Injective Γ)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 < ε)
    (hσ : ContDiffOn ℝ ∞ σ {q | |q.1| < 2 + ε ∧ |q.2| < 1 + ε})
    (hflat : ∀ t s, 2 ≤ |t| → |t| < 2 + ε → |s| < 1 + ε → σ (t, s) = Γ !₂[t, s / 4, 0])
    (hmem : ∀ t s, |t| < 2 + ε → |s| < 1 + ε → σ (t, s) ∈ range Γ) :
    ∃ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ S ∧
      (∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0]) ∧
      ∀ t s, |t| ≤ 2 + ε / 2 → |s| ≤ 1 + ε / 2 → Γ (S (t, s)) = σ (t, s) := by
  have hopen : IsOpen (range Γ) := CoreTube.isOpen_range_of_preserves hΓ.1 hΓ.2.1
  have hΨ : ContDiffOn ℝ ∞ (Function.invFunOn Γ univ) (range Γ) :=
    contMDiffOn_iff_contDiffOn.1
      (CoreTube.contMDiffOn_invFunOn_of_preserves hΓ.1 hinj hΓ.2.1)
  set Ψ := Function.invFunOn Γ univ with hΨdef
  have hΨΓ : ∀ p, Ψ (Γ p) = p := fun p => hinj.injOn.leftInvOn_invFunOn (mem_univ p)
  have hΓΨ : ∀ x ∈ range Γ, Γ (Ψ x) = x := by
    rintro x ⟨p, hp⟩
    exact Function.invFunOn_eq ⟨p, mem_univ p, hp⟩
  -- cut-off functions along and across the strip
  let c₁ : ContDiffBump (0 : ℝ) := ⟨2 + ε / 2, 2 + 3 * ε / 4, by positivity, by linarith⟩
  let c₂ : ContDiffBump (0 : ℝ) := ⟨1 + ε / 2, 1 + 3 * ε / 4, by positivity, by linarith⟩
  have hc₁0 : ∀ t : ℝ, 2 + 3 * ε / 4 ≤ |t| → c₁ t = 0 := fun t ht =>
    c₁.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)
  have hc₂0 : ∀ s : ℝ, 1 + 3 * ε / 4 ≤ |s| → c₂ s = 0 := fun s hs =>
    c₂.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs)
  have hc₁1 : ∀ t : ℝ, |t| ≤ 2 + ε / 2 → c₁ t = 1 := fun t ht =>
    c₁.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact ht)
  have hc₂1 : ∀ s : ℝ, |s| ≤ 1 + ε / 2 → c₂ s = 1 := fun s hs =>
    c₂.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hs)
  set flat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1, q.2 / 4, 0] with hflatdef
  have hflatC : ContDiff ℝ ∞ flat := (isStripOn_flat fun j : Fin 0 => j.elim0).contDiff
  set S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => flat q + (c₁ q.1 * c₂ q.2) • (Ψ (σ q) - flat q) with hS
  have hN : IsOpen {q : ℝ × ℝ | |q.1| < 2 + ε ∧ |q.2| < 1 + ε} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : |q.1| < 2 + ε ∧ |q.2| < 1 + ε
    · have h1 : ContDiffAt ℝ ∞ (fun q => Ψ (σ q)) q :=
        (hΨ.contDiffAt (hopen.mem_nhds (hmem _ _ hq.1 hq.2))).comp q
          (hσ.contDiffAt (hN.mem_nhds hq))
      exact hflatC.contDiffAt.add
        (((c₁.contDiff.comp contDiff_fst).mul (c₂.contDiff.comp contDiff_snd)).contDiffAt.smul
          (h1.sub hflatC.contDiffAt))
    · have hev : ∀ᶠ q' in 𝓝 q, S q' = flat q' := by
        rw [not_and_or, not_lt, not_lt] at hq
        rcases hq with hq | hq
        · have ho : IsOpen {q' : ℝ × ℝ | 2 + 3 * ε / 4 < |q'.1|} :=
            isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
          filter_upwards [ho.mem_nhds (show 2 + 3 * ε / 4 < |q.1| by linarith)] with q' hq'
          simp only [hS]
          rw [hc₁0 _ (le_of_lt hq'), zero_mul, zero_smul, add_zero]
        · have ho : IsOpen {q' : ℝ × ℝ | 1 + 3 * ε / 4 < |q'.2|} :=
            isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
          filter_upwards [ho.mem_nhds (show 1 + 3 * ε / 4 < |q.2| by linarith)] with q' hq'
          simp only [hS]
          rw [hc₂0 _ (le_of_lt hq'), mul_zero, zero_smul, add_zero]
      exact hflatC.contDiffAt.congr_of_eventuallyEq hev
  · intro t s ht
    show flat (t, s) + (c₁ t * c₂ s) • (Ψ (σ (t, s)) - flat (t, s)) = !₂[t, s / 4, 0]
    by_cases hq : |t| < 2 + ε ∧ |s| < 1 + ε
    · rw [hflat t s ht hq.1 hq.2, hΨΓ]
      show flat (t, s) + (c₁ t * c₂ s) • (flat (t, s) - flat (t, s)) = flat (t, s)
      rw [sub_self, smul_zero, add_zero]
    · rw [not_and_or, not_lt, not_lt] at hq
      rcases hq with hq | hq
      · rw [hc₁0 t (by linarith), zero_mul, zero_smul, add_zero]
      · rw [hc₂0 s (by linarith), mul_zero, zero_smul, add_zero]
  · intro t s ht hs
    show Γ (flat (t, s) + (c₁ t * c₂ s) • (Ψ (σ (t, s)) - flat (t, s))) = σ (t, s)
    rw [hc₁1 t ht, hc₂1 s hs, one_mul, one_smul, add_sub_cancel]
    exact hΓΨ _ (hmem t s (by linarith) (by linarith))

/-- **A strand of the picture in a cell is a strip of the cell.**  Let `Γ` be an injective
oriented coordinate ball of `ℝ³`, and `σ` a smooth map of the plane which is the image of the
flat strip for `2 ≤ |t| ≤ 3`, a little beyond the width `|s| ≤ 1`, and which on the rectangle
`[-3, 3] × [-1, 1]` has its values in the image of the standard ball and is an injective
immersion.  Then `σ = Γ ∘ S` on the rectangle, and a little beyond its width, for a strip `S` of
the standard ball. -/
theorem exists_isStripOn_of_picture {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΓ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ) (hinj : Function.Injective Γ)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ) (hσ : ContDiff ℝ ∞ σ)
    (hflat : ∀ t s, 2 ≤ |t| → |t| ≤ 3 → |s| ≤ 1 + δ → σ (t, s) = Γ !₂[t, s / 4, 0])
    (hmem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ Γ '' standardBall)
    (hσinj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ s' ∈ Icc (-1 : ℝ) 1, σ (t, s) = σ (t', s') → t = t' ∧ s = s')
    (hσd : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Function.Injective (fderiv ℝ σ (t, s)))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧ IsStripOn 1 S ℓ ∧
      ∀ t s, |t| ≤ 3 → |s| ≤ 1 + η → Γ (S (t, s)) = σ (t, s) := by
  have hopen : IsOpen (range Γ) := CoreTube.isOpen_range_of_preserves hΓ.1 hΓ.2.1
  -- the strand stays in the range of the cell near the rectangle
  have hK : IsCompact (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen (σ ⁻¹' range Γ) := hopen.preimage hσ.continuous
  have hKU : Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 ⊆ σ ⁻¹' range Γ := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    exact image_subset_range _ _ (hmem t ht s hs)
  obtain ⟨ε₀, hε₀, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  set ε : ℝ := min (min ε₀ δ) 1 with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hδ) one_pos
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hmem' : ∀ t s, |t| < 2 + ε → |s| < 1 + ε → σ (t, s) ∈ range Γ := by
    intro t s ht hs
    have ht' := abs_lt.1 ht
    have hs' := abs_lt.1 hs
    refine hthick (Metric.mem_thickening_iff.2 ⟨(t, max (-1) (min s 1)),
      ⟨⟨by linarith, by linarith⟩, ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩,
      ?_⟩)
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_lt hε₀ (lt_of_lt_of_le ?_ hεε₀)
    rw [abs_lt]
    constructor
    · rcases le_total s 1 with h | h
      · rw [min_eq_left h]
        rcases le_total (-1) s with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [min_eq_right h, max_eq_right (by norm_num)]
        linarith
    · rcases le_total s 1 with h | h
      · rw [min_eq_left h]
        rcases le_total (-1) s with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [min_eq_right h, max_eq_right (by norm_num)]
        linarith
  obtain ⟨S, hS, hSflat, hΓS⟩ := exists_contDiff_comp_eq hΓ hinj hε hσ.contDiffOn
    (fun t s h2 ht hs => hflat t s h2 (by linarith) (by linarith)) hmem'
  have hwide : ∀ t s, |t| ≤ 3 → |s| ≤ 1 + ε / 2 → Γ (S (t, s)) = σ (t, s) := by
    intro t s ht hs
    rcases le_total |t| 2 with h | h
    · exact hΓS t s (by linarith) hs
    · rw [hSflat t s h]
      exact (hflat t s h ht (by linarith)).symm
  have hrect : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, Γ (S (t, s)) = σ (t, s) :=
    fun t ht s hs => hwide t s (abs_le.2 ⟨ht.1, ht.2⟩)
      (by linarith [abs_le.2 ⟨hs.1, hs.2⟩])
  refine ⟨S, ε / 2, by positivity, ?_, hwide⟩
  refine
    { contDiff := hS
      flat := hSflat
      contDiff_loop := fun j => j.elim0
      loop_add_one := fun j => j.elim0
      mem := ?_
      inj := ?_
      injective_fderiv := ?_
      loop_mem := fun j => j.elim0
      loop_inj := fun j => j.elim0
      loop_injective_fderiv := fun j => j.elim0
      loop_ne := fun j => j.elim0 }
  · intro t ht s hs
    obtain ⟨p, hp, hpσ⟩ := hmem t ht s (abs_le.1 hs)
    rw [← hrect t ht s (abs_le.1 hs)] at hpσ
    rw [← hinj hpσ]
    exact hp
  · intro t ht t' ht' s s' hs hs' heq
    refine hσinj t ht t' ht' s (abs_le.1 hs) s' (abs_le.1 hs') ?_
    rw [← hrect t ht s (abs_le.1 hs), ← hrect t' ht' s' (abs_le.1 hs'), heq]
  · intro t ht s hs
    rcases lt_or_ge |t| (2 + ε / 2) with h | h
    · -- near the point the strip is the strand read in the cell
      have ho : IsOpen {q : ℝ × ℝ | |q.1| < 2 + ε / 2 ∧ |q.2| < 1 + ε / 2} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hev : (fun q => Γ (S q)) =ᶠ[𝓝 (t, s)] σ := by
        filter_upwards [ho.mem_nhds (show |t| < 2 + ε / 2 ∧ |s| < 1 + ε / 2 from
          ⟨h, by linarith⟩)] with q hq
        exact hΓS q.1 q.2 hq.1.le hq.2.le
      have hcomp : fderiv ℝ σ (t, s) = (fderiv ℝ Γ (S (t, s))).comp (fderiv ℝ S (t, s)) := by
        rw [← hev.fderiv_eq]
        exact fderiv_comp (t, s) ((contMDiff_iff_contDiff.1 hΓ.1).differentiable (by simp) _)
          (hS.differentiable (by simp) _)
      intro v w hvw
      refine hσd t ht s (abs_le.1 hs) ?_
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
    · -- beyond `|t| = 2` the strip is flat
      have ho : IsOpen {q : ℝ × ℝ | 2 < |q.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      have hev : S =ᶠ[𝓝 (t, s)] fun q : ℝ × ℝ =>
          (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
        filter_upwards [ho.mem_nhds (show 2 < |t| by linarith)] with q hq
        exact hSflat q.1 q.2 hq.le
      rw [hev.fderiv_eq]
      exact (isStripOn_flat ℓ).injective_fderiv t ht s hs

/-! ### Strands with a good plan -/

/-- **A strand of the cube with a good plan in a triangular cell.**  `σ` is a smooth strip in
the coordinates of the cube which
* is the flat strip of the cell `triangularChart R G` near its two ends (on `2 ≤ |t| ≤ 3`, and
  a little beyond the width `|s| ≤ 1`);
* lies in the cell, is injective and an immersion on the rectangle `[-3, 3] × [-1, 1]`;
* has a core whose plan is injective, never runs against the first axis of the cell, and has
  the plan of the transverse derivative on its left.
`vel` is stated at the point `q` of the plan of the cell over which the core passes; for an
axis cell `R (X, Y) = (ξ X, η Y)` with `ξ' > 0`, `η' > 0` it reads `0 < x' ∨ y' ≠ 0`. -/
structure IsPlanStrand (R : ℝ × ℝ → ℝ × ℝ) (G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (δ : ℝ) : Prop where
  pos : 0 < δ
  contDiff : ContDiff ℝ ∞ σ
  flat : ∀ t s, 2 ≤ |t| → |t| ≤ 3 → |s| ≤ 1 + δ →
    σ (t, s) = triangularChart R G !₂[t, s / 4, 0]
  mem : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    σ (t, s) ∈ triangularChart R G '' standardBall
  inj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    ∀ s' ∈ Icc (-1 : ℝ) 1, σ (t, s) = σ (t', s') → t = t' ∧ s = s'
  injective_fderiv : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    Function.Injective (fderiv ℝ σ (t, s))
  vel : ∀ t ∈ Icc (-2 : ℝ) 2, ∀ q : ℝ × ℝ, R q = (σ (t, 0) 0, σ (t, 0) 1) →
    0 < deriv (fun τ => σ (τ, 0) 0) t * (fderiv ℝ R q (0, 1)).2 -
        deriv (fun τ => σ (τ, 0) 1) t * (fderiv ℝ R q (0, 1)).1 ∨
      (fderiv ℝ R q (1, 0)).1 * deriv (fun τ => σ (τ, 0) 1) t -
        (fderiv ℝ R q (1, 0)).2 * deriv (fun τ => σ (τ, 0) 0) t ≠ 0
  left : ∀ t ∈ Icc (-2 : ℝ) 2,
    0 < deriv (fun τ => σ (τ, 0) 0) t * fderiv ℝ σ (t, 0) (0, 1) 1 -
      deriv (fun τ => σ (τ, 0) 1) t * fderiv ℝ σ (t, 0) (0, 1) 0
  plan_inj : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3,
    σ (t₁, 0) 0 = σ (t₂, 0) 0 → σ (t₁, 0) 1 = σ (t₂, 0) 1 → t₁ = t₂

variable {R : ℝ × ℝ → ℝ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A strand of the cube with a good plan in a triangular cell is, in the coordinates of the
cell, a strip of the standard ball: the cell carries the strip to the strand on the rectangle
`[-3, 3] × [-1, 1]` and a little beyond its width. -/
theorem IsPlanStrand.exists_isStripOn (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hGz : ∀ p, 0 < fderiv ℝ G p (EuclideanSpace.single 2 1))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hσ : IsPlanStrand R G σ δ)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ), 0 < η ∧ IsStripOn 1 S ℓ ∧
      ∀ t s, |t| ≤ 3 → |s| ≤ 1 + η → triangularChart R G (S (t, s)) = σ (t, s) :=
  let ⟨h1, h2⟩ := isOrientedBall_triangular hR hG hRinj hRdet hGz
  exists_isStripOn_of_picture h1 h2 hσ.pos hσ.contDiff hσ.flat hσ.mem hσ.inj
    hσ.injective_fderiv ℓ

end Skein.KCF
