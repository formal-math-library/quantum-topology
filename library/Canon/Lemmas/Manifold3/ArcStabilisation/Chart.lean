/-
A chart adapted to an unknotted arc of a handlebody.
-/
import Canon.Lemmas.Manifold.SurfaceThickening
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.ArcStabilisation.Squeeze
import Canon.Lemmas.Manifold3.ArcStabilisation.Straighten

/-!
# A chart adapted to an unknotted arc

An embedded half disc in a closed oriented three-manifold cuts an arc off the region `u ≥ 0`.  There
is a chart that reads the region as the upper half of space and the arc as the upper half of the
unit circle in a vertical plane.

## Main results

* `Manifold3.ArcStabilisation.exists_chart`: the chart.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.ArcStabilisation

/-- **A chart adapted to an unknotted arc.** -/
theorem exists_chart {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) {V : Set ℂ} {d : ℂ → M} (hV : IsOpen V)
    (hdV : halfDisc ⊆ V) (hd : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ d V) (hinj : InjOn d halfDisc)
    (himm : ∀ z ∈ halfDisc, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z))
    (hpos : ∀ z ∈ halfDisc, 0 < z.im → 0 < u (d z))
    (hzero : ∀ z ∈ halfDisc, z.im = 0 → u (d z) = 0)
    (hend : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 → 0 < fderiv ℝ (u ∘ d) z Complex.I) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧
      Function.Injective φ ∧ (∀ q, u (φ q) ≤ 0 ↔ q 2 ≤ 0) ∧ (∀ q, 0 ≤ u (φ q) ↔ 0 ≤ q 2) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), q 1 = 0 → 0 ≤ q 2 → q 0 ^ 2 + q 2 ^ 2 = 1 →
        φ q = d ⟨q 0, q 2⟩ := by
  -- the disc is thickened
  obtain ⟨T, hT0, hTs, hTo, -, -⟩ := Manifold.exists_thickening o finrank_euclideanSpace_fin
    (isCompact_univ (X := M)) fun x _ => BoundarylessManifold.isInteriorPoint
  have hdat : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ d z := fun z hz =>
    hd.contMDiffAt (hV.mem_nhds hz)
  let Φ : ℝ × ℂ → M := T d
  have hΦ0 : ∀ z, Φ (0, z) = d z := hT0 d
  have hΦs : ∀ p : ℝ × ℂ, p.2 ∈ V → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p := fun p hp =>
    hTs d p.2 (hdat _ hp) p.1
  have hV' : IsOpen {p : ℝ × ℂ | p.2 ∈ V} := hV.preimage continuous_snd
  have hΦl : ∀ z ∈ halfDisc, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ (0, z) := fun z hz =>
    (hTo d z (hdat z (hdV hz)) (himm z hz) (mem_univ _)).isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (mem_of_superset (hV'.mem_nhds (hdV hz)) hΦs)
  -- a neighbourhood of the disc on which the thickening is an embedding
  obtain ⟨O, hO, hDO, hOinj, hOl⟩ : ∃ O : Set (ℝ × ℂ), IsOpen O ∧
      (∀ z ∈ halfDisc, ((0 : ℝ), z) ∈ O) ∧ InjOn Φ O ∧
      ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p := by
    obtain ⟨O, hO, hDO, hOinj⟩ := InjOn.exists_isOpen_superset (f := Φ)
      (s := ({0} : Set ℝ) ×ˢ halfDisc)
      (by
        rintro ⟨_, z⟩ ⟨rfl, hz⟩ ⟨_, w⟩ ⟨rfl, hw⟩ h
        rw [hΦ0, hΦ0] at h
        exact Prod.ext rfl (hinj hz hw h))
      (isCompact_singleton.prod isCompact_halfDisc)
      (by
        rintro ⟨_, z⟩ ⟨rfl, hz⟩
        exact (hΦl z hz).contMDiffAt.continuousAt)
      (by
        rintro ⟨_, z⟩ ⟨rfl, hz⟩
        obtain ⟨Ψ, h1, h2⟩ := hΦl z hz
        exact ⟨Ψ.source, Ψ.open_source.mem_nhds h1, Ψ.toPartialEquiv.injOn.congr h2.symm⟩)
    have hl : IsOpen {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p} := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro p ⟨Ψ, h1, h2⟩
      exact mem_of_superset (Ψ.open_source.mem_nhds h1) fun q hq => ⟨Ψ, hq, h2⟩
    exact ⟨_, hO.inter hl, fun z hz => ⟨hDO ⟨rfl, hz⟩, hΦl z hz⟩, hOinj.mono inter_subset_left,
      fun p hp => hp.2⟩
  obtain ⟨R, hR, hR1, hRO⟩ := exists_straighten hO hDO (v := u ∘ Φ)
    (fun p hp => (contMDiffAt_iff_contDiffAt.1
      ((hu _).comp p (hOl p hp).contMDiffAt)).contDiffWithinAt)
    (fun z hz hi => by rw [comp_apply, hΦ0]; exact hpos z hz hi)
    (fun z hz hi => by rw [comp_apply, hΦ0]; exact hzero z hz hi)
    (fun z hz hi h => by
      refine hu0 (Φ (0, z)) (by rw [hΦ0]; exact hzero z hz hi) (ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨w, rfl⟩ := ((hΦl z hz).mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h1 := mfderiv_comp (0, z) ((hu _).mdifferentiableAt (by simp))
        ((hΦl z hz).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, h] at h1
      exact (DFunLike.congr_fun h1 w).symm)
    (fun z hz hi => by
      have hz' : z ∈ halfDisc := ⟨hz.le, hi.ge⟩
      have h1 : HasFDerivAt (u ∘ Φ) (fderiv ℝ (u ∘ Φ) (0, z)) (0, z) :=
        ((contMDiffAt_iff_contDiffAt.1 ((hu _).comp (0, z)
          (hΦl z hz').contMDiffAt)).differentiableAt (by simp)).hasFDerivAt
      have h2 : u ∘ d = (u ∘ Φ) ∘ fun w => ((0 : ℝ), w) := funext fun w => by
        rw [comp_apply, comp_apply, comp_apply, hΦ0]
      have h3 := hend z hz hi
      rw [h2, (h1.comp z (hasFDerivAt_prodMk_right (0 : ℝ) z)).fderiv] at h3
      exact h3)
  -- space is mapped to a neighbourhood of the half disc
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := (EuclideanSpace.proj 1).prod
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 2)))
  have hL : ∀ q, L q = (q 1, ⟨q 0, q 2⟩) := fun q => rfl
  have hnorm : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_mk, sq, sq]
  have hLb : Bijective L := by
    refine ⟨fun p q h => ?_, fun p => ⟨!₂[p.2.re, p.1, p.2.im], rfl⟩⟩
    rw [hL, hL, Prod.mk.injEq, Complex.mk.injEq] at h
    ext i
    fin_cases i
    exacts [h.2.1, h.1, h.2.2]
  let P : ℝ × ℂ → Prop := fun p => R p ∈ O ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ R p ∧
      SignType.sign ((u ∘ Φ) (R p)) = SignType.sign p.2.im
  obtain ⟨s, hs, hsinj, hsW, hs0, hs0', hs1⟩ := exists_squeeze
    (W := L ⁻¹' {p | ∀ᶠ q in 𝓝 p, P q}) (isOpen_setOfPred_eventually_nhds.preimage L.continuous)
    fun q h1 h2 h3 => by
      have hq : (⟨q 0, q 2⟩ : ℂ) ∈ halfDisc := by
        refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, h2⟩
        rwa [hnorm]
      have h4 := hRO _ hq
      rw [← h1] at h4
      exact h4
  have hP : ∀ q, P (L (s q)) := fun q => (hsW (mem_range_self q)).self_of_nhds
  refine ⟨fun q => Φ (R (L (s q))), fun q => ?_, fun p q h => ?_, fun q => ?_, fun q => ?_,
    fun q h1 h2 h3 => ?_⟩
  · exact ((hs q).comp _ _ (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => L.contDiff.contDiffAt) L.hasFDerivAt hLb)).comp _ _
        ((hP q).2.1.comp _ _ (hOl _ (hP q).1))
  · exact hsinj (hLb.1 (hR (hOinj (hP p).1 (hP q).1 h)))
  · rw [← hs0, ← sign_nonpos_iff, ← sign_nonpos_iff (a := s q 2)]
    exact iff_of_eq (congrArg (· ≤ 0) (hP q).2.2)
  · rw [← hs0', ← sign_nonneg_iff, ← sign_nonneg_iff (a := s q 2)]
    exact iff_of_eq (congrArg (0 ≤ ·) (hP q).2.2)
  · have hq : ‖(⟨q 0, q 2⟩ : ℂ)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((hnorm _ _).trans h3)
    simp only
    rw [hs1 q h1 h2 h3, hL, h1, hR1 _ ⟨hq.le, h2⟩ hq, hΦ0]

end Manifold3.ArcStabilisation
