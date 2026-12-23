/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Goldman.Diagram.Switch.Picture
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands
import Canon.Lemmas.SkeinStructure.Spanning.DiagramShadow
import Canon.Lemmas.SkeinStructure.Spanning.Framing

/-!
# Changing one crossing over a diagram

Two lifts of a diagram which differ in the order at one double point differ in the framed
HOMFLYPT skein of `F × ℝ` by `± z` times a lift of a diagram with fewer double points.  So a
submodule which contains all lifts of diagrams with fewer double points does not see the order.

The double point is shown by two crossing charts, at the scales `2a` and `a`: the heights are
first changed to multiples of the hill in the wide windows, then in the narrow ones, so that they
are `± hill` on the whole square of radius `4` of the narrow chart.

## Main results

* `SkeinStructure.Spanning.crossSign_swap`: the sign of a pair changes with the order.
* `SkeinStructure.Spanning.SpansLower S γ`: `S` contains the lifts with fewer double points.
* `SkeinStructure.Spanning.switch_mem_iff`: `S` does not see the change of one crossing.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Goldman Skein Skein.Fibred Homfly
open Skein.KauffmanSphere (zeroArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {o : Manifold.Orientation J F}

/-- The sign of a pair of independent vectors changes with their order. -/
theorem crossSign_swap (p : F) (hE : finrank ℝ E = 2) {v w : E}
    (hvw : LinearIndependent ℝ ![v, w]) : crossSign o p w v = -crossSign o p v w := by
  obtain ⟨b, hb0, hb1, hbo⟩ := exists_crossSign_basis o p hE hvw
  obtain ⟨b', hb0', hb1', hbo'⟩ :=
    exists_crossSign_basis o p hE (LinearIndependent.pair_symm_iff.1 hvw)
  set σ := crossSign o p v w
  set σ' := crossSign o p w v
  have hσ : σ = 1 ∨ σ = -1 := (abs_eq zero_le_one).1 (abs_crossSign o p v w)
  have hσ' : σ' = 1 ∨ σ' = -1 := (abs_eq zero_le_one).1 (abs_crossSign o p w v)
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hor : b.orientation = b'.orientation := by
    have h := hbo.symm.trans hbo'
    rw [Basis.orientation_reindex, Basis.orientation_reindex] at h
    exact (_root_.Orientation.reindex ℝ E (finCongr hE.symm)).injective h
  have hdet : 0 < b.det b' := (b.orientation_eq_iff_det_pos b').1 hor
  have e0 : b' 0 = σ • b 1 := by rw [hb0', hb1, smul_smul, hσσ, one_smul]
  have e1 : b' 1 = σ' • b 0 := by rw [hb1', hb0]
  have hval : b.det b' = -(σ * σ') := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, e0, e1, mul_comm σ']
  rw [hval] at hdet
  rcases hσ with h | h <;> rcases hσ' with h' | h' <;> rw [h, h'] at hdet ⊢ <;> linarith

variable [FiniteDimensional ℝ E] {R : Type*} [CommRing R] {a' z δ : R}

/-- The submodule contains the class of every lift of a diagram with fewer double points. -/
def SpansLower (S : Submodule R (FramedSkein (thickenedOrientation o) a' z δ)) {n : ℕ}
    (γ : Fin n → ℝ → F) : Prop :=
  ∀ (m : ℕ) (γ' : Fin m → ℝ → F) (g : Fin m → ℝ → ℝ) (r : ℝ) (hd : IsDiagram J γ')
    (hg : IsHeights γ' g) (hr : IsGap γ' g r),
    (crossingSet id γ').ncard < (crossingSet id γ).ncard →
      FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands hd hg.contDiff hg.periodic hr) ∈ S

variable [T2Space F]
  (S : Submodule R (FramedSkein (thickenedOrientation o) a' z δ))
  {n : ℕ} {γ : Fin n → ℝ → F}

/-- Heights with the same order give links which lie in the same submodules. -/
theorem mem_iff_of_sameOrder (h : IsDiagram J γ) {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g)
    (hg' : IsHeights γ g') (hord : SameOrder γ g g') {r r' : ℝ} (hr : IsGap γ g r)
    (hr' : IsGap γ g' r') :
    FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg.contDiff hg.periodic hr) ∈ S ↔
      FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') ∈ S := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily h hg hg' hr hr' hord
  exact Iff.of_eq (congrArg (· ∈ S) (FramedSkein.mk_congr _ a' z δ (Quotient.sound
    (Relation.EqvGen.rel _ _ ⟨B, Equiv.refl _, fun _ => 1, h1, h2, fun _ => abs_one, h3,
      fun i s t => by simp [h4]⟩))))

variable {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ Γ' : EuclideanSpace ℝ (Fin 2) → F}

omit [T2Space F] [FiniteDimensional ℝ E] in
/-- Outside the ball of a crossing chart the flat bands do not depend on the sign of the hills. -/
theorem flatBands_eq_of_notMem (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    (g : Fin n → ℝ → ℝ) {ε : ℝ} (hε : |ε| ≤ 1) (ε' r : ℝ) {i : Fin n} {t s : ℝ} (hs : |s| ≤ 1)
    (hout : flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, s) ∉
      crossingBall Γ '' standardBall) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε' r i (t, s) =
      flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, s) := by
  rcases eq_or_ne ((crossWindows i₁ t₁ i₂ t₂ σ a).lift (fun k x => windowSign k * hill x) i t) 0
    with hl | hl
  · simp [flatBands, crossBands, crossHeights, hl]
  · obtain ⟨k, x, -, hk, hk0⟩ := hΓ.isSeparated.exists_mem_of_lift_ne_zero hill_windows hl
    have hx : |x| < 1 := not_le.1 fun h' => hk0 (by rw [Skein.hill_of_one_le h', mul_zero])
    refine absurd ⟨_, fun l => ?_, (hΓ.flatBands_of_mem h g ε r (by linarith) hk s).symm⟩ hout
    have hhill : |ε * hill x| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg (Skein.hill_nonneg x)]
      linarith [mul_le_one₀ hε (Skein.hill_nonneg x) (Skein.hill_le_one x)]
    have hs4 : |s| / 4 ≤ 3 := by linarith
    fin_cases l <;> fin_cases k <;>
      simp [framePoint, windowSign, abs_div, abs_mul, hΓ.abs_sign] at hhill ⊢ <;> linarith

omit [T2Space F] in
/-- The ball over a crossing chart is a fibre chart over the inverse of the chart. -/
theorem exists_isFibreChart_crossingBall (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) :
    ∃ e, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e (crossingBall Γ) := by
  have hball := hΓ.isOrientedBall_chart
  have hloc := isLocalDiffeomorph_of_preserves hball.1 hball.2.1
  have hopen : IsOpenMap Γ := by
    intro U hU
    have hU' : IsOpen ((fun p : EuclideanSpace ℝ (Fin 3) =>
        (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))) ⁻¹' U) := hU.preimage (by fun_prop)
    have hev : Γ '' U = Prod.fst '' (crossingBall Γ ''
        ((fun p : EuclideanSpace ℝ (Fin 3) =>
          (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))) ⁻¹' U)) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hqq : (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = q := by
          ext k; fin_cases k <;> simp
        exact ⟨crossingBall Γ !₂[q 0, q 1, 0], ⟨!₂[q 0, q 1, 0], by simpa [hqq] using hq, rfl⟩,
          by simp [crossingBall, hqq]⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [hev]
    exact isOpenMap_fst _ (hloc.isOpenMap _ hU')
  have hemb : IsOpenEmbedding Γ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hΓ.contMDiff.continuous hΓ.injective hopen
  refine ⟨hemb.toOpenPartialHomeomorph.symm, ?_, hball.1, hball.2.1, hΓ.injective_crossingBall,
    fun q => isInteriorPoint_prod_real_iff.2 (hΓ.isInteriorPoint_apply _), fun q => ?_,
    fun x _ hx => ?_⟩
  · simp
  · simp [crossingBall]
  · simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      at hx
    obtain ⟨q, hq⟩ := hx
    exact ⟨!₂[q 0, q 1, x.2], Prod.ext (by
      show Γ _ = x.1
      rw [← hq]
      congr 1
      ext k; fin_cases k <;> simp) (by simp [crossingBall])⟩

variable (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ 1 (2 * a) Γ)
  (hΓ' : IsCrossingChart o γ i₁ t₁ i₂ t₂ 1 a Γ') (h : IsDiagram J γ) {g : Fin n → ℝ → ℝ}
  (hg : IsHeights γ g)

/-- The heights which are `ε hill` and `-ε hill` near the two branches. -/
def switchHeights (i₁ : Fin n) (t₁ : ℝ) (i₂ : Fin n) (t₂ a : ℝ) (g : Fin n → ℝ → ℝ) (ε : ℝ) :
    Fin n → ℝ → ℝ :=
  crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 a)
    (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) ε

omit [T2Space F] [FiniteDimensional ℝ E] in
include hΓ hΓ' h hg in
/-- The changed heights are heights. -/
theorem isHeights_switch {ε : ℝ} (hε : ε ≠ 0) :
    IsHeights γ (switchHeights i₁ t₁ i₂ t₂ a g ε) :=
  hΓ'.isHeights_cross h (hΓ.isHeights_cross h hg one_ne_zero) hε

omit [T2Space F] [FiniteDimensional ℝ E] in
include hΓ hΓ' h in
/-- Away from the double point the changed heights are the old ones; at the double point they
are `ε` and `-ε`. -/
theorem switchHeights_meeting (ε : ℝ) {i j : Fin n} {t t' : ℝ} (heq : γ i t = γ j t')
    (hne : ¬ SameParam i t j t') :
    (switchHeights i₁ t₁ i₂ t₂ a g ε i t = g i t ∧
      switchHeights i₁ t₁ i₂ t₂ a g ε j t' = g j t' ∧
      ¬ SameParam i₁ t₁ i t ∧ ¬ SameParam i₂ t₂ i t) ∨
    (SameParam i₁ t₁ i t ∧ SameParam i₂ t₂ j t' ∧
      switchHeights i₁ t₁ i₂ t₂ a g ε i t = ε ∧ switchHeights i₁ t₁ i₂ t₂ a g ε j t' = -ε) ∨
    (SameParam i₂ t₂ i t ∧ SameParam i₁ t₁ j t' ∧
      switchHeights i₁ t₁ i₂ t₂ a g ε i t = -ε ∧ switchHeights i₁ t₁ i₂ t₂ a g ε j t' = ε) := by
  rcases hΓ'.crossHeights_meeting h (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) ε
    heq hne with ⟨h1, h2, n1, n2⟩ | hc | hc
  · rcases hΓ.crossHeights_meeting h g 1 heq hne with ⟨h3, h4, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
    · exact Or.inl ⟨h1.trans h3, h2.trans h4, n1, n2⟩
    · exact absurd h3 n1
    · exact absurd h3 n2
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

omit [T2Space F] [FiniteDimensional ℝ E] in
include hΓ hΓ' in
/-- On the branches over the square of radius `4` of the narrow chart the heights are the hill. -/
theorem switchHeights_of_mem {k : Fin 2} {y : ℝ} {i : Fin n} {t : ℝ} (hy : |y| ≤ 4)
    (hk : (crossWindows i₁ t₁ i₂ t₂ 1 a).Mem k y i t) :
    switchHeights i₁ t₁ i₂ t₂ a g 1 i t = windowSign k * hill y := by
  have hk2 : (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)).Mem k (y / 2) i t := by
    have e : ∀ T : ℝ, T + 2 * a * (y / 2) = T + a * y := fun T => by ring
    fin_cases k <;> simpa [Windows.Mem, crossWindows, e] using hk
  have hy2 : |y / 2| ≤ 3 := by rw [abs_div, abs_two]; linarith
  rcases le_or_gt |y| 3 with hy3 | hy3
  · rw [switchHeights, hΓ'.crossHeights_of_mem _ 1 hy3 hk, one_mul]
  · rw [switchHeights, crossHeights, hΓ'.isSeparated.lift_of_mem cutoff_windows (by linarith) hk,
      hΓ'.isSeparated.lift_of_mem hill_windows (by linarith) hk, hΓ.crossHeights_of_mem g 1 hy2 hk2,
      Skein.hill_of_one_le (show 1 ≤ |y| by linarith),
      Skein.hill_of_one_le (show 1 ≤ |y / 2| by rw [abs_div, abs_two]; linarith)]
    ring

omit [T2Space F] in
include hΓ hΓ' in
/-- The cores over the changed heights are standard at the crossing. -/
theorem isStandardCores_switch {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e (crossingBall Γ')) :
    IsStandardCores (thickenedOrientation o) Prod.fst
      (fun i t => (γ i t, switchHeights i₁ t₁ i₂ t₂ a g 1 i t)) e (crossingBall Γ')
      i₁ i₂ t₁ a t₂ a := by
  have hv : ∀ x y z : ℝ, crossingBall Γ' !₂[x, y, z] = (Γ' !₂[x, y], z) := fun x y z => by
    simp [crossingBall]
  refine ⟨he, hΓ'.pos.ne', hΓ'.pos.ne', fun x hx => ?_, fun y hy => ?_,
    fun i t q h0 h1 hq => ?_⟩
  · have hx' := abs_le.2 hx
    rw [hv, switchHeights_of_mem hΓ hΓ' hx' (k := 0)
      (by simpa [Windows.Mem, crossWindows] using SameParam.refl i₁ (t₁ + a * x)),
      hΓ'.axis_fst x hx']
    simp [windowSign]
  · have hy' := abs_le.2 hy
    have hs := hΓ'.axis_snd y hy'
    rw [one_mul] at hs
    rw [hv, switchHeights_of_mem hΓ hΓ' hy' (k := 1)
      (by simpa [Windows.Mem, crossWindows] using SameParam.refl i₂ (t₂ + a * y)), hs]
    simp [windowSign]
  · have hq' : γ i t = Γ' !₂[q 0, q 1] := hq
    rcases hΓ'.box i t !₂[q 0, q 1] (fun k => by fin_cases k <;> simpa) hq' with
      ⟨hq1, hp⟩ | ⟨hq0, hp⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq1 hp
      refine Or.inl ⟨hq1, ?_⟩
      rw [hv, switchHeights_of_mem hΓ hΓ' h0 (k := 0) (i := i) (t := t)
        (by simpa [Windows.Mem, crossWindows] using hp), hq', hq1]
      simp [windowSign]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hp
      refine Or.inr ⟨hq0, ?_⟩
      rw [hv, switchHeights_of_mem hΓ hΓ' h1 (k := 1) (i := i) (t := t)
        (by simpa [Windows.Mem, crossWindows] using hp), hq', hq0]
      simp [windowSign]

variable {ρ : ℝ}

include hΓ hΓ' h in
/-- **Smoothing the crossing.**  The skein relation at the double point. -/
theorem exists_smoothing (hE : finrank ℝ E = 2)
    (hp : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ'
      (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) 1 ρ))
    (hm : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ'
      (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) (-1) ρ)) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz),
      (IsDiagram J fun i s => (bz i (s, 0)).1) ∧
      (crossingSet id fun i s => (bz i (s, 0)).1).ncard < (crossingSet id γ).ncard ∧
      FramedSkein.mk (thickenedOrientation o) a' z δ _ hp -
          FramedSkein.mk (thickenedOrientation o) a' z δ _ hm =
        z • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz := by
  set g₁ := crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1 with hg₁
  set bp := flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ' g₁ 1 ρ with hbp
  set bm := flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ' g₁ (-1) ρ with hbm
  set φ := crossingBall Γ' with hφ
  have hball : IsOrientedBall (thickenedOrientation o) φ := hΓ'.isOrientedBall_chart
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i₁ (t₁ + a * x, 1 * s) = φ (overStrip (x, s)) ∧
        bm i₁ (t₁ + a * x, 1 * s) = φ (oppositeUnderStrip (x, s)) := fun x hx s _ => by
    constructor
    · rw [hbp, hΓ'.flatBands_fst h g₁ 1 ρ (abs_le.2 hx), one_mul, one_mul]; rfl
    · rw [hbm, hΓ'.flatBands_fst h g₁ (-1) ρ (abs_le.2 hx), one_mul, neg_one_mul]; rfl
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i₂ (t₂ + a * y, -1 * s) = φ (underStrip (y, s)) ∧
        bm i₂ (t₂ + a * y, -1 * s) = φ (oppositeOverStrip (y, s)) := fun y hy s _ => by
    constructor
    · have := hΓ'.flatBands_snd h g₁ 1 ρ (abs_le.2 hy) (-1 * s)
      rw [one_mul] at this
      rw [hbp, this, hφ]
      congr 1
      simp [underStrip, neg_div]
    · have := hΓ'.flatBands_snd h g₁ (-1) ρ (abs_le.2 hy) (-1 * s)
      rw [one_mul] at this
      rw [hbm, this, hφ]
      congr 1
      simp [oppositeOverStrip, neg_div]
  have hinter : bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    rw [hbp, hΓ'.bandSet_flatBands_inter h g₁ 1 ρ, signedTangle_one]
  obtain ⟨m, bz, hz, hset, hcore, hr1, hr2⟩ := exists_bands_of_oriented_smoothing hp hball
    hΓ'.pos hΓ'.pos (fun x hx s hs => (hover x hx s hs).1)
    (fun y hy s hs => (hunder y hy s hs).1) hinter
  have htr : IsFramedSkeinTriple (thickenedOrientation o) bp bm bz := by
    refine ⟨φ, hball, hp, hm, hz, ⟨i₁, t₁, a, 1, hΓ'.pos, abs_one, hover⟩,
      ⟨i₂, t₂, a, -1, hΓ'.pos, by simp, hunder⟩, hinter,
      fun k s u hu hout => flatBands_eq_of_notMem hΓ' h g₁ (by simp) (-1) ρ hu hout, ?_, ?_,
      hr1, hr2⟩
    · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_left.2 (image_mono inter_subset_right)
    · rw [hset, union_sdiff_distrib, Set.sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  obtain ⟨e, he⟩ := exists_isFibreChart_crossingBall hΓ'
  have hcoreval : ∀ i t, bp i (t, 0) = (γ i t, switchHeights i₁ t₁ i₂ t₂ a g 1 i t) :=
    fun i t => hΓ'.flatBands_core h g₁ 1 ρ i t
  set c : Fin n → ℝ → F × ℝ := fun i t => (γ i t, switchHeights i₁ t₁ i₂ t₂ a g 1 i t) with hc
  have hcs : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) c := by
    have := isCoreSystem_of_isBandFamily hp
    rwa [show (fun i t => bp i (t, 0)) = c from funext fun i => funext fun t => hcoreval i t]
      at this
  have hreg : IsRegularOver (thickenedOrientation o) Prod.fst c univ :=
    isRegularOver_of_isDiagram hcs h
  have hst : IsStandardCores (thickenedOrientation o) Prod.fst c e φ i₁ i₂ t₁ a t₂ a :=
    isStandardCores_switch hΓ hΓ' he
  obtain ⟨m', b', hb', -, hcore', hloc'⟩ := exists_bands_of_smoothing hp hball.1 hball.2.2
    (fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall hball p).1)
    (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball p) hΓ'.pos.ne' hΓ'.pos.ne'
    abs_one (show |(-1 : ℝ)| = 1 by simp) (fun x hx s hs => (hover x hx s hs).1)
    (fun y hy s hs => (hunder y hy s hs).1) hinter
    (fun _ => by nlinarith [mul_pos hΓ'.pos hΓ'.pos])
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hreg', hlt⟩ := hst.isRegularOver_smoothing (isFibred_fst hE o) hcs hreg hcoreval
    (Or.inl rfl) hb' hcore' hloc'
  have hrange : (⋃ i, range fun s => b' i (s, 0)) = ⋃ j, range fun s => bz j (s, 0) := by
    ext x
    simp only [mem_iUnion, mem_range]
    rw [hcore' x, hcore x]
  obtain ⟨hdz, hsub⟩ := exists_shadow_reparam (isCoreSystem_of_isBandFamily hb')
    (isCoreSystem_of_isBandFamily hz) hrange
    (isDiagram_shadow hE (isCoreSystem_of_isBandFamily hb') hreg')
  refine ⟨m, bz, hz, hdz, lt_of_le_of_lt (ncard_le_ncard hsub ?_) hlt,
    FramedSkein.mk_triple hp hm hz htr⟩
  exact hreg'.finite_crossingSet (isFibred_fst hE o) (isCoreSystem_of_isBandFamily hb')

include hΓ hΓ' h hg in
/-- **A submodule with all lower lifts does not see the change of a crossing.** -/
theorem switch_mem_iff (hE : finrank ℝ E = 2) (ha : IsUnit a') (hS : SpansLower S γ) {r r' : ℝ}
    (hr : IsGap γ (switchHeights i₁ t₁ i₂ t₂ a g 1) r)
    (hr' : IsGap γ (switchHeights i₁ t₁ i₂ t₂ a g (-1)) r') :
    FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h (isHeights_switch hΓ hΓ' h hg one_ne_zero).contDiff
          (isHeights_switch hΓ hΓ' h hg one_ne_zero).periodic hr) ∈ S ↔
      FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h
          (isHeights_switch hΓ hΓ' h hg (neg_ne_zero.2 one_ne_zero)).contDiff
          (isHeights_switch hΓ hΓ' h hg (neg_ne_zero.2 one_ne_zero)).periodic hr') ∈ S := by
  have hE3 : finrank ℝ (E × ℝ) = 3 := by rw [finrank_prod, hE, finrank_self]
  set ρ := min (min r r') (1 / 4) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hr.1 hr'.1) (by norm_num)
  have hρ₁ : IsGap γ (switchHeights i₁ t₁ i₂ t₂ a g 1) ρ :=
    hr.mono hρpos ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : IsGap γ (switchHeights i₁ t₁ i₂ t₂ a g (-1)) ρ :=
    hr'.mono hρpos ((min_le_left _ _).trans (min_le_right _ _))
  have hg₁ := hΓ.isHeights_cross h hg one_ne_zero
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hp : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ'
      (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) 1 ρ) :=
    hΓ'.isBandFamily_crossBands h hg₁ abs_one hρ₁ hρ4 (right_mem_Icc.2 zero_le_one)
  have hm : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands (crossWindows i₁ t₁ i₂ t₂ 1 a) 1 γ Γ'
      (crossHeights (crossWindows i₁ t₁ i₂ t₂ 1 (2 * a)) g 1) (-1) ρ) :=
    hΓ'.isBandFamily_crossBands h hg₁ (by simp) hρ₂ hρ4 (right_mem_Icc.2 zero_le_one)
  refine (mk_mem_iff_of_core_eq S hE3 ha _ hp fun i s => ?plus).trans (Iff.trans ?middle
    (mk_mem_iff_of_core_eq S hE3 ha hm _ fun i s => ?minus))
  case plus =>
    exact (hΓ'.flatBands_core h _ 1 ρ i s).trans
      (Prod.ext rfl (by simp [liftBands_apply, switchHeights]))
  case minus =>
    rw [hΓ'.flatBands_core h _ (-1) ρ i s]
    simp [liftBands_apply, switchHeights]
  obtain ⟨m, bz, hz, hdz, hlt, hrel⟩ := exists_smoothing (a' := a') (z := z) (δ := δ)
    hΓ hΓ' h hE hp hm
  set gz : Fin m → ℝ → ℝ := fun i s => (bz i (s, 0)).2 with hgz
  have hgzh : IsHeights (fun i s => (bz i (s, 0)).1) gz := by
    refine ⟨fun i => ?_, fun i t => congrArg Prod.snd (hz.2.1 i t 0),
      fun i t j t' heq hne hh => ?_⟩
    · exact contMDiff_iff_contDiff.1 (contMDiff_snd.comp ((hz.1 i).comp
        (contDiff_id.prodMk contDiff_const).contMDiff))
    · obtain ⟨hij, -, hk⟩ := hz.2.2.2.1 i j t 0 t' 0 (by simp) (by simp) (Prod.ext heq hh)
      exact hne ⟨hij, hk⟩
  obtain ⟨rz, hrz⟩ := hgzh.exists_isGap hdz
  have hmem : FramedSkein.mk (thickenedOrientation o) a' z δ bz hz ∈ S :=
    (mk_mem_iff_of_core_eq S hE3 ha (isBandFamily_liftBands hdz hgzh.contDiff hgzh.periodic hrz)
      hz fun i s => by simp [liftBands_apply, hgz]).1 (hS m _ gz rz hdz hgzh hrz hlt)
  constructor
  · intro hpm
    have := S.sub_mem hpm (hrel ▸ S.smul_mem z hmem)
    rwa [sub_sub_cancel] at this
  · intro hmm
    have := S.add_mem hmm (hrel ▸ S.smul_mem z hmem)
    rwa [add_sub_cancel] at this

end SkeinStructure.Spanning
