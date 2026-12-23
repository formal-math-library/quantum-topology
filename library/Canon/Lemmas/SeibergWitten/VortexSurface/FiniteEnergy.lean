/-
Quadratic equations of Dirac type on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Smallness
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupSize

/-!
# Solutions with finite energy

Let `f` be a solution of an equation of Dirac type with a quadratic term on the product of the line
with a closed three-manifold, with coefficients that are bounded with all derivatives. If `f` and
its first derivatives are square integrable then all derivatives of `f` near the time `s` are
bounded by the mean square of `f` and the derivatives of the right side near this time, with
constants that do not depend on `s`.

## Main result

* `SeibergWitten.VortexSurface.exists_supSize_shift_le`: the estimate.
-/

open Filter Manifold MeasureTheory Module FurtherProofs FurtherProofs.MonopoleKnot Set
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The part of the product over the times with absolute value at most `L`. -/
def slab (Y : Type*) (L : ℝ) : Set (ℝ × Y) := Icc (-L) L ×ˢ univ

/-- A function of the time and the point, with the time measured from `s`. -/
def shift {Y V : Type*} (s : ℝ) (f : ℝ × Y → V) (p : ℝ × Y) : V := f (p.1 + s, p.2)

variable {Y : Type*}

theorem slab_mono {L L' : ℝ} (h : L ≤ L') : slab Y L ⊆ slab Y L' :=
  prod_mono_left (Icc_subset_Icc (neg_le_neg h) h)

variable [TopologicalSpace Y]

theorem isCompact_slab [CompactSpace Y] (L : ℝ) : IsCompact (slab Y L) :=
  isCompact_Icc.prod isCompact_univ

theorem slab_subset_interior {L L' : ℝ} (h : L < L') : slab Y L ⊆ interior (slab Y L') := by
  rw [slab, slab, interior_prod_eq, interior_Icc, interior_univ]
  exact prod_mono_left fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V W : Type*}

section Shift

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (s : ℝ) {f : ℝ × Y → V}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f)

include hf

/-- Derivatives and shifts of the time. -/
theorem frameDeriv_shift (i : Fin 4) :
    frameDeriv (cylinderFrame e) i (shift s f) = shift s (frameDeriv (cylinderFrame e) i f) :=
  funext fun p => frameDeriv_comp_add s hf i p

/-- The uniform norms after a shift of the time. -/
theorem supSize_shift_le [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K L : Set (ℝ × Y)}
    (hK : ∀ p ∈ K, (p.1 + s, p.2) ∈ L) (k : ℕ) :
    supSize (cylinderFrame e) K k (shift s f) ≤ supSize (cylinderFrame e) L k f := by
  induction k generalizing f with
  | zero => exact iSup₂_le fun p hp => le_biSup (fun p => ‖f p‖ₑ) (hK p hp)
  | succ k ih =>
    rw [supSize_succ, supSize_succ]
    refine add_le_add (ih hf) (Finset.sum_le_sum fun i _ => ?_)
    rw [frameDeriv_shift s hf]
    exact ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_cylinderFrame he) i) hf)

end Shift

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Functions with finite norms are small far out. -/
theorem tendsto_sobolevSize_shift {k : ℕ} {f : ℝ × Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f)
    (h : sobolevSize (cylinderFrame e) univ k f < ⊤) (L : ℝ) :
    Tendsto (fun s => sobolevSize (cylinderFrame e) (slab Y L) k (shift s f)) (cocompact ℝ)
      (𝓝 0) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := Manifold.metrizableSpace (𝓡 3) Y
  have hce := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume hce
  induction k generalizing f with
  | zero =>
    rw [sobolevSize_zero, Measure.restrict_univ] at h
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨g, hg, hfg, hgc, -⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
      (by simp) (⟨hf.continuous.aestronglyMeasurable, h⟩ : MemLp f 2 _) hε.ne'
    obtain ⟨R, hR⟩ := (hg.isCompact.image continuous_fst).isBounded.subset_closedBall 0
    filter_upwards [(isCompact_Icc (a := -(R + L)) (b := R + L)).compl_mem_cocompact] with s hs
    have h1 (p : ℝ × Y) (hp : p ∈ slab Y L) : g (p.1 + s, p.2) = 0 := by
      by_contra h0
      have h2 := hR ⟨_, subset_closure h0, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h2
      exact hs ⟨by linarith [h2.1, hp.1.2], by linarith [h2.2, hp.1.1]⟩
    have h2 : MeasurePreserving (fun p : ℝ × Y => (p.1 + s, p.2)) (frameVolume (cylinderFrame e))
        (frameVolume (cylinderFrame e)) := by
      have := isLocallyFiniteMeasure_frameVolume he
      rw [frameVolume_cylinderFrame he]
      exact (measurePreserving_add_right volume s).prod (MeasurePreserving.id _)
    calc _ = eLpNorm (shift s (f - g)) 2 ((frameVolume (cylinderFrame e)).restrict (slab Y L)) :=
          eLpNorm_congr_ae ((ae_restrict_iff' (isCompact_slab L).measurableSet).2
            (ae_of_all _ fun p hp => by simp [shift, h1 p hp]))
      _ ≤ eLpNorm (shift s (f - g)) 2 (frameVolume (cylinderFrame e)) :=
          eLpNorm_restrict_le _ _ _ _
      _ = eLpNorm (f - g) 2 (frameVolume (cylinderFrame e)) :=
          eLpNorm_comp_measurePreserving (hf.continuous.sub hgc).aestronglyMeasurable h2
      _ ≤ ε := hfg
  | succ k ih =>
    rw [sobolevSize_succ, ENNReal.add_lt_top, ENNReal.sum_lt_top] at h
    have h2 := (ih hf h.1).add (tendsto_finsetSum Finset.univ fun i _ => ih (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn hce i) hf) (h.2 i (Finset.mem_univ i)))
    simp only [Finset.sum_const_zero, add_zero] at h2
    exact h2.congr fun s => by simp only [sobolevSize_succ, frameDeriv_shift s hf]

/-- Functions with square integrable derivatives do not concentrate. -/
theorem isEquiSmall_shift {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f)
    (h : sobolevSize (cylinderFrame e) univ 1 f < ⊤) (L : ℝ) :
    IsEquiSmall (cylinderFrame e) (slab Y L) (range (shift · f)) := fun x hx ε hε => by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hce := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le V (by simp) hce (isCompact_slab (L + 1))
    (isCompact_slab (L + 2)) (slab_subset_interior (by linarith))
  have h1 := ENNReal.Tendsto.const_mul (tendsto_sobolevSize_shift he hf h (L + 2))
    (.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h1
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h1.eventually_le_const (ENNReal.coe_pos.2 hε))
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_slab (Y := Y) (L + 1))).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ × Y => shift q.1 f q.2) (hf.continuous.comp (by fun_prop)).continuousOn
  have hx0 : frameVolume (cylinderFrame e) {x} = 0 := by
    rw [frameVolume_cylinderFrame he, ← Prod.mk.eta (p := x), ← singleton_prod_singleton,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  obtain ⟨U, hU, hUM⟩ := exists_mem_nhds_eLpNorm_four_le hce (continuous_const (y := M)) hx0 hε
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hU
    (mem_interior_iff_mem_nhds.1 (slab_subset_interior (by linarith : L < L + 1) hx)))
  refine ⟨O, hOo.mem_nhds hxO, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases hs : s ∈ K
  · refine (eLpNorm_mono_ae ((ae_restrict_iff' hOo.measurableSet).2 (ae_of_all _ fun p hp =>
      (hM (s, p) ⟨hs, (hO hp).2⟩).trans (le_abs_self M)))).trans ((eLpNorm_mono_measure _ ?_).trans
        hUM)
    exact Measure.restrict_mono (hO.trans inter_subset_left) le_rfl
  · refine (eLpNorm_mono_measure _ ?_).trans ((hC _ (contMDiff_comp_add s hf)).trans (hKs hs))
    exact Measure.restrict_mono (hO.trans inter_subset_right) le_rfl

variable {γ : Fin 4 → V →L[ℝ] W} (hγ : PropertyP.IsDiracSymbol γ) {P : ℝ × Y → V →L[ℝ] W}
  (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V →L[ℝ] W) ∞ P)
  (hPb : ∀ k, supSize (cylinderFrame e) univ k P < ⊤) {q : Y → V →L[ℝ] V →L[ℝ] W}
  (hq : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ q) {f : ℝ × Y → V}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) {g : ℝ × Y → W}
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ g)
  (h : ∀ p, ∑ i, γ i (frameDeriv (cylinderFrame e) i f p) + P p (f p) + q p.2 (f p) (f p) = g p)

include hP hPb hf hg h

omit [FiniteDimensional ℝ V] in
/-- The terms of order zero go to the right side. -/
private theorem exists_sobolevSize_value_le (k : ℕ) (L : ℝ) : ∃ C : ℝ≥0, ∀ s : ℝ,
    sobolevSize (cylinderFrame e) (slab Y L) k (fun p => ∑ i, γ i (frameDeriv (cylinderFrame e) i
      (shift s f) p) + q p.2 (shift s f p) (shift s f p)) ≤
        sobolevSize (cylinderFrame e) (slab Y L) k (shift s g) +
          C * sobolevSize (cylinderFrame e) (slab Y L) k (shift s f) := by
  have hce := isLocalFrameOn_cylinderFrame he
  set B : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W := -ContinuousLinearMap.id ℝ (V →L[ℝ] W) with hB
  refine ⟨‖B‖₊ * (supSize (cylinderFrame e) univ k P).toNNReal, fun s => ?_⟩
  have h1 : (fun p => ∑ i, γ i (frameDeriv (cylinderFrame e) i (shift s f) p) +
      q p.2 (shift s f p) (shift s f p)) =
        fun p => shift s g p + B (shift s P p) (shift s f p) := funext fun p => by
    simp only [frameDeriv_shift s hf, shift, ← h, hB, _root_.neg_apply,
      ContinuousLinearMap.id_apply]
    abel
  rw [h1]
  refine (sobolevSize_add_le hce (contMDiff_comp_add s hg)
    (contMDiff_bilin B (contMDiff_comp_add s hP) (contMDiff_comp_add s hf))).trans
      (add_le_add le_rfl ((sobolevSize_bilin_le hce (isCompact_slab L) B (contMDiff_comp_add s hP)
        (contMDiff_comp_add s hf)).trans ?_))
  rw [← mul_assoc, ENNReal.coe_mul, ENNReal.coe_toNNReal (hPb k).ne]
  exact mul_le_mul' (mul_le_mul' le_rfl (supSize_shift_le s hP he (fun _ _ => mem_univ _) k)) le_rfl

variable (hgb : ∀ k, supSize (cylinderFrame e) univ k g < ⊤)
  (h1 : sobolevSize (cylinderFrame e) univ 1 f < ⊤)

include hγ hq hgb h1

/-- All derivatives are bounded. -/
private theorem exists_sobolevSize_shift_le_const (k : ℕ) (L : ℝ) : ∃ D : ℝ≥0, ∀ s : ℝ,
    sobolevSize (cylinderFrame e) (slab Y L) (k + 1) (shift s f) ≤ D := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hce := isLocalFrameOn_cylinderFrame he
  have hq' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ fun p : ℝ × Y => q p.2 :=
    hq.comp contMDiff_snd
  induction k generalizing L with
  | zero =>
    refine ⟨(sobolevSize (cylinderFrame e) univ 1 f).toNNReal, fun s => ?_⟩
    rw [ENNReal.coe_toNNReal h1.ne, ← sobolevSize_comp_add he s .univ 1 hf]
    exact sobolevSize_mono (subset_univ _)
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih (L + 1)
    obtain ⟨C, hC⟩ := exists_sobolevSize_value_le (q := q) he hP hPb hf hg h (k + 1) (L + 1)
    obtain ⟨B, hB⟩ := exists_sobolevSize_le hce (isCompact_slab (Y := Y) (L + 1)) (k + 1) W
    obtain ⟨N, hN⟩ := exists_sobolevSize_succ_le_of_quadratic (by simp) hce hγ (Z := fun _ => 0)
      contMDiff_const hq' (isCompact_slab L) (isCompact_slab (L + 1))
      (slab_subset_interior (by linarith)) (S := range (shift · f))
      (by rintro _ ⟨s, rfl⟩; exact contMDiff_comp_add s hf) (isEquiSmall_shift he hf h1 _) k
      (D := D + (B * (supSize (cylinderFrame e) univ (k + 1) g).toNNReal + C * D)) (by
        rintro _ ⟨s, rfl⟩
        refine ⟨(hD s).trans (ENNReal.coe_le_coe.2 le_self_add), ?_⟩
        simp only [_root_.zero_apply, add_zero]
        refine ((hC s).trans (add_le_add ((hB _ (contMDiff_comp_add s hg)).trans
          (mul_le_mul' le_rfl (supSize_shift_le s hg he (fun _ _ => mem_univ _) _)))
            (mul_le_mul' le_rfl (hD s)))).trans ?_
        rw [← ENNReal.coe_toNNReal (hgb (k + 1)).ne]
        norm_cast
        exact le_add_self)
    exact ⟨N, fun s => hN _ ⟨s, rfl⟩⟩

/-- The equation gains one derivative. -/
private theorem exists_sobolevSize_shift_succ_le (k : ℕ) (L : ℝ) : ∃ C : ℝ≥0, ∀ s : ℝ,
    sobolevSize (cylinderFrame e) (slab Y L) (k + 1) (shift s f) ≤
      C * (sobolevSize (cylinderFrame e) (slab Y (L + 1)) k (shift s f) +
        sobolevSize (cylinderFrame e) (slab Y (L + 1)) k (shift s g)) := by
  have hce := isLocalFrameOn_cylinderFrame he
  have hq' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ fun p : ℝ × Y => q p.2 :=
    hq.comp contMDiff_snd
  obtain ⟨D, hD⟩ := exists_sobolevSize_shift_le_const he hγ hP hPb hq hf hg h hgb h1 k (L + 1)
  obtain ⟨C, hC⟩ := exists_sobolevSize_value_le (q := q) he hP hPb hf hg h k (L + 1)
  obtain ⟨a, ha⟩ := exists_sobolevSize_apply_le hce (isCompact_slab (L + 1)) hq' (k + 1)
  obtain ⟨N, hN⟩ := exists_sobolevSize_succ_le (by simp) hce hγ (Z := fun _ => 0) contMDiff_const
    (.id ℝ (V →L[ℝ] W)) (isCompact_slab L) (isCompact_slab (L + 1))
    (slab_subset_interior (by linarith)) (S := (fun f p => q p.2 (f p)) '' range (shift · f)) (by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq' (contMDiff_comp_add s hf))
    ((isEquiSmall_shift he hf h1 _).apply hq'.continuous) k (D := a * D) (by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      refine (ha _ (contMDiff_comp_add s hf)).trans ?_
      rw [ENNReal.coe_mul]
      exact mul_le_mul' le_rfl (hD s))
  refine ⟨N * (1 + C), fun s => ?_⟩
  have h2 := hN _ ⟨_, ⟨s, rfl⟩, rfl⟩ (shift s f) (contMDiff_comp_add s hf)
  simp only [_root_.zero_apply, add_zero, ContinuousLinearMap.id_apply] at h2
  refine h2.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add le_rfl (hC s)).trans ((le_self_add
    (b := C * sobolevSize (cylinderFrame e) (slab Y (L + 1)) k (shift s g))).trans_eq ?_))
  push_cast
  ring

/-- All orders in mean square. -/
private theorem exists_sobolevSize_shift_le (k : ℕ) (L : ℝ) : ∃ C : ℝ≥0, ∀ s : ℝ,
    sobolevSize (cylinderFrame e) (slab Y L) k (shift s f) ≤
      C * (sobolevSize (cylinderFrame e) (slab Y (L + k)) 0 (shift s f) +
        sobolevSize (cylinderFrame e) (slab Y (L + k)) k (shift s g)) := by
  induction k generalizing L with
  | zero => exact ⟨1, fun s => by simp⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := exists_sobolevSize_shift_succ_le he hγ hP hPb hq hf hg h hgb h1 k L
    obtain ⟨D, hD⟩ := ih (L + 1)
    have hL : L + 1 + k = L + (k + 1 : ℕ) := by
      push_cast
      ring
    refine ⟨C * (D + 1), fun s => (hC s).trans ?_⟩
    have h2 := sobolevSize_mono (e := cylinderFrame e) (k := k) (f := shift s g)
      (slab_mono (Y := Y) (by simp : L + 1 ≤ L + 1 + k))
    rw [ENNReal.coe_mul, mul_assoc, ← hL]
    calc _ ≤ C * (D * (sobolevSize (cylinderFrame e) (slab Y (L + 1 + k)) 0 (shift s f) +
          sobolevSize (cylinderFrame e) (slab Y (L + 1 + k)) (k + 1) (shift s g)) +
          sobolevSize (cylinderFrame e) (slab Y (L + 1 + k)) (k + 1) (shift s g)) := by
          gcongr
          · exact (hD s).trans (by gcongr; exact sobolevSize_le_succ)
          · exact h2.trans sobolevSize_le_succ
      _ ≤ _ := by
          push_cast
          rw [add_mul, one_mul]
          gcongr
          exact le_add_self

/-- **Solutions with finite energy** are bounded with all derivatives by their mean square and the
right side, uniformly in the time. -/
theorem exists_supSize_shift_le (k : ℕ) : ∃ (C : ℝ≥0) (L : ℝ), ∀ s : ℝ,
    supSize (cylinderFrame e) (slab Y 0) k (shift s f) ≤
      C * (sobolevSize (cylinderFrame e) (slab Y L) 0 (shift s f) +
        supSize (cylinderFrame e) (slab Y L) (k + 4) (shift s g)) := by
  have hce := isLocalFrameOn_cylinderFrame he
  obtain ⟨A, hA⟩ := exists_supSize_le hce (isCompact_slab (Y := Y) 0)
    (slab_subset_interior (zero_lt_one)) k V
  obtain ⟨C, hC⟩ := exists_sobolevSize_shift_le he hγ hP hPb hq hf hg h hgb h1 (k + 4) 1
  obtain ⟨B, hB⟩ := exists_sobolevSize_le hce (isCompact_slab (Y := Y) (1 + (k + 4 : ℕ))) (k + 4) W
  refine ⟨A * C * (1 + B), 1 + (k + 4 : ℕ), fun s => ?_⟩
  have h2 := hA (shift s f) (contMDiff_comp_add s hf)
  have h3 : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  rw [h3] at h2
  calc _ ≤ A * (C * (sobolevSize (cylinderFrame e) (slab Y (1 + (k + 4 : ℕ))) 0 (shift s f) +
        B * supSize (cylinderFrame e) (slab Y (1 + (k + 4 : ℕ))) (k + 4) (shift s g))) :=
        h2.trans (mul_le_mul' le_rfl ((hC s).trans (mul_le_mul' le_rfl (add_le_add le_rfl
          (hB _ (contMDiff_comp_add s hg))))))
    _ ≤ _ := by
        push_cast
        rw [mul_assoc (A : ℝ≥0∞), mul_assoc (A : ℝ≥0∞), mul_assoc (C : ℝ≥0∞)]
        gcongr
        rw [add_mul, one_mul]
        gcongr
        · exact le_self_add
        · exact le_add_self

end SeibergWitten.VortexSurface
