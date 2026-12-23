/-
Bands in a manifold placed onto the thickening of a plane region, from framed links over the region.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Bands
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.OrientedSides

/-!
# Bands through the framed points of a link

An oriented manifold without boundary is placed onto the thickening of a plane region.  Then framed
closed curves over the region are given by bands in the manifold, and bands through the same framed
points have one class.

## Main definitions and results

* `SkeinStructure.PlacedSkein.IsBandsOf j b T`: the placed bands run through the framed points of
  the curves `T`.
* `SkeinStructure.PlacedSkein.exists_bands`: framed closed curves over the region have bands.
* `SkeinStructure.PlacedSkein.mk_eq_of_isBandsOf`: bands of one link have one class.
-/

open Set Function Filter Homfly Skein SkeinStructure.BandBridge ComparisonTheorems.AnnulusClosure
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3} {n m : ℕ}

/-- The placed bands `b` run through the framed points of the curves `T`. -/
def IsBandsOf (j : M → R3) (b : Fin n → ℝ × ℝ → M) (T : FramedCurves) : Prop :=
  (closedCurves (level (fun i p => j (b i p)) 0) (side (fun i p => j (b i p)) 0)).points = T.points

section Lift

variable [FiniteDimensional ℝ E] [I.Boundaryless] (hj : IsPlacement F o j)
include hj

/-- A map to a placed manifold is smooth if the placed map is. -/
theorem contMDiff_of_placed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → M}
    (h : ContDiff ℝ ∞ fun p => j (f p)) : ContMDiff 𝓘(ℝ, P) I ∞ f := fun p => by
  obtain ⟨Ψ, hp, he⟩ := hj.preserves.isLocalDiffeomorph hj.smooth (f p)
  have ht : j (f p) ∈ Ψ.target := by rw [he hp]; exact Ψ.map_source hp
  refine ((Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds ht)).comp p
    h.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h.continuous.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds ht)] with q hq
  exact hj.injective ((he (Ψ.map_target hq)).trans (Ψ.right_inv hq)).symm

/-- An oriented cube over the region, shrunk by a map of space into the standard cube, is a chart of
the placed manifold. -/
theorem exists_placedChart (hF : thickening F ⊆ range j) {φ S : R3 → R3}
    (hφ : IsChartIn (thickening F) φ) (hS : ContDiff ℝ ∞ S) (hSi : Injective S)
    (hSo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) S)
    (hSb : ∀ q, S q ∈ standardBall) : ∃ ψ : R3 → M, ContMDiff (𝓡 3) I ∞ ψ ∧ Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ ∀ q, j (ψ q) = φ (S q) := by
  choose ψ hψ using fun q => hF (hφ.2 ⟨S q, hSb q, rfl⟩)
  have hφs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.1.1
  have hψs : ContMDiff (𝓡 3) I ∞ ψ :=
    contMDiff_of_placed hj (by rw [funext hψ]; exact hφs.comp hS)
  refine ⟨ψ, hψs, fun p q e => hSi (hφ.1.2.2 (hSb p) (hSb q) ?_), fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hj.preserves (ψ x)) ?_
      (hj.smooth.mdifferentiable (by simp) _) (hψs.mdifferentiable (by simp) x), hψ⟩
  · rw [← hψ, ← hψ, e]
  · rw [show j ∘ ψ = φ ∘ S from funext hψ]
    exact (hφ.1.2.1 (S x)).comp (hSo x) (hφ.1.1.mdifferentiable (by simp) _)
      (hS.contMDiff.mdifferentiable (by simp) x)

end Lift

/-- The framed points of closed curves. -/
theorem mem_points_closedCurves {c v : Fin n → ℝ → R3} {q : R3 × R3 × R3} :
    q ∈ (closedCurves c v).points ↔ ∃ (i : Fin n) (t a e d : ℝ), 0 < a ∧ 0 < e ∧
      q = (c i t, a • deriv (c i) t, e • v i t + d • deriv (c i) t) := by
  simp [points_closedCurves, framedPointsOn]

/-- **Every framed link over the region has bands**, with the curves of the link as centre lines. -/
theorem exists_bands [FiniteDimensional ℝ E] [I.Boundaryless] (hj : IsPlacement F o j)
    (hF : thickening F ⊆ range j) {γ f : Fin n → ℝ → R3} (h : IsCurvesIn F γ f) :
    ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ (∀ i s, j (b i (s, 0)) = γ i s) ∧
      IsBandsOf j b (closedCurves γ f) := by
  obtain ⟨r, hB, hr, -⟩ := exists_isBandsIn h
  obtain ⟨b, hb, hbB⟩ := hB.1.exists_lift hj.injective
    (by simp [ModelWithCorners.interior_eq_univ])
    (fun w _ => hj.preserves.isLocalDiffeomorph hj.smooth w) fun i s t ht => by
      obtain ⟨q, hq⟩ := hF (hB.2 ⟨i, s, t, ht, rfl⟩)
      exact ⟨q, BoundarylessManifold.isInteriorPoint, hq⟩
  have hlevel : level (fun i p => j (b i p)) 0 = γ := by
    rw [← level_thinBand_fieldBand (γ := γ) (f := f) r]
    exact funext fun i => funext fun s => hbB i s 0 abs_zero_le_one
  have hnear : ∀ i s, (fun p => j (b i p)) =ᶠ[𝓝 (s, (0 : ℝ))] thinBand r (fieldBand γ f) i :=
    fun i s => by
      filter_upwards [(continuous_snd.abs.tendsto (s, (0 : ℝ))).eventually
        (Iic_mem_nhds (by simp : |(0 : ℝ)| < 1))] with p hp
      exact hbB i p.1 p.2 hp
  have hside : side (fun i p => j (b i p)) 0 = fun i s => r • f i s := by
    funext i s
    rw [side, (hnear i s).fderiv_eq, ← side_thinBand_fieldBand h r i s, side]
  refine ⟨b, hb, fun i s => congrFun (congrFun hlevel i) s, ?_⟩
  rw [IsBandsOf, hlevel, hside, points_closedCurves, points_closedCurves]
  exact iUnion_congr fun i => framedPointsOn_smul_field _ _ (fun _ => hr) univ

/-- Bands with the framed points of one link have one class. -/
theorem mk_eq_of_isBandsOf [T2Space M] (hj : IsPlacement F o j) (hE : Module.finrank ℝ E = 3)
    {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {T : FramedCurves} (h : IsBandsOf j b T) (h' : IsBandsOf j b' T) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' := by
  have hB := (hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one
  have hB' := (hj.isBandsIn hb').isCurvesIn_level abs_zero_le_one
  have key : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M},
      IsBandsOf j b T → IsBandsOf j b' T → ∀ k s', ∃ (i : Fin n) (s a e d : ℝ), 0 < a ∧ 0 < e ∧
        j (b' k (s', 0)) = j (b i (s, 0)) ∧
        deriv (level (fun i p => j (b' i p)) 0 k) s' =
          a • deriv (level (fun i p => j (b i p)) 0 i) s ∧
        side (fun i p => j (b' i p)) 0 k s' = e • side (fun i p => j (b i p)) 0 i s +
          d • deriv (level (fun i p => j (b i p)) 0 i) s := by
    intro n m b b' h h' k s'
    have hq : (level (fun i p => j (b' i p)) 0 k s', deriv (level (fun i p => j (b' i p)) 0 k) s',
        side (fun i p => j (b' i p)) 0 k s') ∈ T.points := by
      rw [← h', mem_points_closedCurves]
      exact ⟨k, s', 1, 1, 0, one_pos, one_pos, by simp⟩
    rw [← h, mem_points_closedCurves] at hq
    obtain ⟨i, s, a, e, d, ha, he, hq⟩ := hq
    obtain ⟨h1, h2, h3⟩ := by simpa only [Prod.mk.injEq] using hq
    exact ⟨i, s, a, e, d, ha, he, h1, h2, h3⟩
  refine OrientedLinkClass.mk_eq_of_sides o hE hb hb' ?_ fun i k s s' e => ?_
  · ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, rfl⟩
      obtain ⟨k, s', -, -, -, -, -, e, -⟩ := key h' h i s
      exact ⟨k, s', (hj.injective e).symm⟩
    · rintro ⟨k, s', rfl⟩
      obtain ⟨i, s, -, -, -, -, -, e, -⟩ := key h h' k s'
      exact ⟨i, s, (hj.injective e).symm⟩
  · obtain ⟨i₁, s₁, a, c, d, ha, -, e1, h1, h2⟩ := key h h' k s'
    obtain ⟨rfl, z, hz⟩ := hB.1.inj i i₁ s s₁ ((congrArg j e).trans e1)
    obtain rfl : s = s₁ + z := by linarith
    have hper {g : ℝ → R3} (hg : Periodic g 1) : g (s₁ + z) = g s₁ := by
      simpa using hg.int_mul z s₁
    rw [← hper (hB.1.periodic_deriv i)] at h1 h2
    rw [← hper (hB.1.periodic_field i)] at h2
    rw [(hj.isBandsIn hb').deriv_level, (hj.isBandsIn hb).deriv_level] at h1
    rw [(hj.isBandsIn hb).deriv_level] at h2
    have hD (i : Fin n) (s : ℝ) (v : ℝ × ℝ) : (mfderiv I (𝓡 3) j (b i (s, 0)) : E →L[ℝ] R3)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) v) = fderiv ℝ (fun p => j (b i p)) (s, 0) v := by
      have h3 := mfderiv_comp (s, (0 : ℝ)) (hj.smooth.mdifferentiable (by simp) (b i (s, 0)))
        ((hb.1 i).mdifferentiable (by simp) (s, 0))
      rw [mfderiv_eq_fderiv] at h3
      exact (congrArg (fun A : ℝ × ℝ →L[ℝ] R3 => A v) h3).symm
    have hD' (v : ℝ × ℝ) : (mfderiv I (𝓡 3) j (b i (s₁ + z, 0)) : E →L[ℝ] R3)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' k) (s', 0) v) = fderiv ℝ (fun p => j (b' k p)) (s', 0) v := by
      have h3 := mfderiv_comp (s', (0 : ℝ)) (hj.smooth.mdifferentiable (by simp) (b' k (s', 0)))
        ((hb'.1 k).mdifferentiable (by simp) (s', 0))
      rw [mfderiv_eq_fderiv] at h3
      rw [e]
      exact (congrArg (fun A : ℝ × ℝ →L[ℝ] R3 => A v) h3).symm
    have hinj : Injective (mfderiv I (𝓡 3) j (b i (s₁ + z, 0)) : E →L[ℝ] R3) :=
      injective_mfderiv_of_preserves hj.preserves _
    refine ⟨a, d, c, ha, hinj ?_, hinj ?_⟩
    · exact (hD' _).trans (h1.trans
        ((congrArg (a • ·) (hD i _ _).symm).trans (map_smul _ a _).symm))
    · refine (hD' _).trans (h2.trans ((add_comm _ _).trans ?_))
      rw [map_add, map_smul, map_smul]
      exact (congrArg₂ (d • · + c • ·) (hD i _ _) (hD i _ _)).symm

end SkeinStructure.PlacedSkein
