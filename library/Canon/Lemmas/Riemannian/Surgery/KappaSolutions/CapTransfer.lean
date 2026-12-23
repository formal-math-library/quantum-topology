/-
Caps pass along pointed limits.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Image
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Necks.PointedNecks
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Caps along pointed limits

A cap about the base point of a pointed limit, closed off by the middle sphere of a neck and of
positive scalar curvature, is carried by the maps to caps of every worse quality about the base
points, with one constant.

* `Riemannian.IsPointedLimit.eventually_isCapPoint_of_bounds`, `eventually_isCapPoint`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian

open Coord (Space)

variable {ι : Type*} {H : Type*} [MetricSpace H] [ProperSpace H] [ChartedSpace (Space 3) H]
  [IsManifold (𝓡 3) ∞ H] {M : ι → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (Space 3) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M i => TangentSpace (𝓡 3) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **Caps pass to the approximants.** A cap about the base point of a pointed limit, of
constant `C₀` and bounded by a neck of quality `ε₀`, is carried by the maps eventually to caps of
constant `4 C₀` and every worse quality about the base points. -/
theorem IsPointedLimit.eventually_isCapPoint_of_bounds (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    {K : Set H} (hK : IsCompact K) {ε₀ ε Q C₀ : ℝ} {ψ : Space 3 → H}
    (hψ : Surgery.IsNeck h ε₀ Q ψ) (hε : ε₀ < ε) (hp : p ∈ interior K)
    (htop : NecksCaps.IsBallWith (Space 3) K (ψ '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K (ψ '' sphere 0 1))
    (hin : ψ '' {y ∈ Surgery.shell 3 ε₀⁻¹ | ‖y‖ ≤ 1} ⊆ K)
    (hout : Disjoint (ψ '' {y ∈ Surgery.shell 3 ε₀⁻¹ | 1 < ‖y‖}) K) (hC₀ : 0 < C₀)
    (hbd : ∀ z ∈ K, Q ≤ C₀ * Global.scal h z ∧ Global.scal h z ≤ C₀ * Q ∧
      dist p z < C₀ / √Q) :
    ∀ᶠ i in l, Surgery.IsCapPoint (g i) ε (4 * C₀) (x i) := by
  have hQ : 0 < Q := hψ.scale_pos
  have hinv : ε⁻¹ < ε₀⁻¹ := inv_strictAnti₀ hψ.quality_pos hε
  have hD : 0 < C₀ / √Q := div_pos hC₀ (Real.sqrt_pos.2 hQ)
  have hKD : K ⊆ closedBall p (C₀ / √Q) := fun z hz => mem_closedBall'.2 (hbd z hz).2.2.le
  -- the compact part of the neck that matters
  set L : Set (Space 3) := {z | Real.exp (-ε⁻¹) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ε⁻¹}
  have hL : IsCompact L :=
    (isCompact_closedBall (0 : Space 3) (Real.exp ε⁻¹)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hLsub : L ⊆ Surgery.shell 3 ε₀⁻¹ := fun z hz =>
    ⟨(Real.exp_lt_exp.2 (neg_lt_neg hinv)).trans_le hz.1,
      hz.2.trans_lt (Real.exp_lt_exp.2 hinv)⟩
  have hS : Surgery.shell 3 ε⁻¹ ⊆ L := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hT := hK.union (hL.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hLsub))
  obtain ⟨O, hO, hKO, hOc, hev⟩ := hF.eventually_exists_openPartialHomeomorph
    ((isCompact_closedBall p (C₀ / √Q + 1)).union hT)
  filter_upwards [hev, hψ.eventually_comp hF hε, hF.base,
    hF.eventually_abs_scal_sub_lt hK (show 0 < Q / C₀ / 2 by positivity),
    hF.eventually_abs_comapForm_sub_le hOc (show (0 : ℝ) < 3 by norm_num)]
    with i ⟨Φ, hΦs, hΦF, hΦ⟩ hneck hbase hscal hform
  have hTs : K ∪ ψ '' L ⊆ Φ.source := fun z hz => hΦs ▸ hKO (Or.inr hz)
  have hKs : K ⊆ Φ.source := subset_union_left.trans hTs
  have hinj : InjOn (F i) (K ∪ ψ '' L) := hΦF ▸ Φ.injOn.mono hTs
  have hcK : ContinuousOn (F i) K := hΦF ▸ Φ.continuousOn.mono hKs
  have hiK : InjOn (F i) K := hinj.mono subset_union_left
  have himg : (fun w => F i (ψ w)) '' sphere 0 1 = F i '' (ψ '' sphere 0 1) :=
    (image_image (F i) ψ _).symm
  refine ⟨F i '' K, Q, fun w => F i (ψ w), hneck, ?_, ?_, ?_, ?_, ?_⟩
  · have hop : IsOpen (F i '' interior K) :=
      hΦF ▸ Φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hKs)
    exact interior_maximal (image_mono interior_subset) hop ⟨p, hp, hbase⟩
  · rw [himg]
    exact htop.imp (fun h => h.image hcK hiK) fun h => h.image hcK hiK
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem _ (hin (mem_image_of_mem ψ ⟨hLsub (hS hy.1), hy.2⟩))
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨k, hk, hky⟩
    have hkeq : k = ψ y := hinj (Or.inl hk) (Or.inr ⟨y, hS hy.1, rfl⟩) hky
    exact disjoint_left.1 hout ⟨y, ⟨hLsub (hS hy.1), hy.2⟩, rfl⟩ (hkeq ▸ hk)
  rintro _ ⟨z, hz, rfl⟩
  have hz' := abs_lt.1 (hscal z hz)
  obtain ⟨hQz, hzQ, hzd⟩ := hbd z hz
  have hlow : Q / C₀ ≤ Global.scal h z := (div_le_iff₀' hC₀).2 hQz
  refine ⟨?_, ?_, ?_⟩
  · calc Q ≤ C₀ * (2 * Global.scal (g i) (F i z)) :=
        hQz.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀.le)
      _ ≤ 4 * C₀ * Global.scal (g i) (F i z) := by
        nlinarith [mul_nonneg hC₀.le (show 0 ≤ Global.scal (g i) (F i z) by
          linarith [div_pos hQ hC₀])]
  · nlinarith [mul_pos hC₀ hQ]
  -- the distance from the base point
  have h1 := riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) (p := p)
    (R := ENNReal.ofReal (C₀ / √Q + 1)) (q := z) hΦ (show (0 : ℝ) ≤ 2 by norm_num)
    (fun w hw v => by
      have h2 := (abs_le.1 (hform w (subset_closure (hΦs ▸ hw)) v)).2
      show comapForm (Φ : H → M i) (g i) w v v ≤ 2 ^ 2 * h.inner w v v
      rw [hΦF]
      linarith)
    (fun w hw => by
      rw [hd] at hw
      exact hΦs ▸ hKO (Or.inl (mem_closedBall'.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1.le)))
    (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  rw [hd, hΦF, hbase, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)] at h1
  refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_)
  calc 2 * dist p z < 2 * (C₀ / √Q) := by linarith
    _ ≤ 4 * C₀ / √Q := by rw [mul_div_assoc']; gcongr; linarith

/-- **Caps of the limit give caps.** Let a compact ball or punctured projective space of positive
scalar curvature contain the base point of a pointed limit in its interior and be bounded by the
middle sphere of a neck, on the inner side. Then for one constant the base points are eventually
in caps of every worse quality. -/
theorem IsPointedLimit.eventually_isCapPoint (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    {K : Set H} (hK : IsCompact K) {ε₀ ε Q : ℝ} {ψ : Space 3 → H}
    (hψ : Surgery.IsNeck h ε₀ Q ψ) (hε : ε₀ < ε) (hp : p ∈ interior K)
    (htop : NecksCaps.IsBallWith (Space 3) K (ψ '' sphere 0 1) ∨
      NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K (ψ '' sphere 0 1))
    (hin : ψ '' {y ∈ Surgery.shell 3 ε₀⁻¹ | ‖y‖ ≤ 1} ⊆ K)
    (hout : Disjoint (ψ '' {y ∈ Surgery.shell 3 ε₀⁻¹ | 1 < ‖y‖}) K)
    (hpos : ∀ z ∈ K, 0 < Global.scal h z) :
    ∃ C, ∀ᶠ i in l, Surgery.IsCapPoint (g i) ε C (x i) := by
  have hQ : 0 < Q := hψ.scale_pos
  have hcont : Continuous (Global.scal h) := (Global.contMDiff_scal h).continuous
  obtain ⟨a, haK, ha⟩ := hK.exists_isMinOn ⟨p, interior_subset hp⟩ hcont.continuousOn
  obtain ⟨b, -, hb⟩ := hK.exists_isMaxOn ⟨p, interior_subset hp⟩ hcont.continuousOn
  obtain ⟨D, hKD⟩ := hK.isBounded.subset_closedBall p
  set m := Global.scal h a
  have hm : 0 < m := hpos a haK
  set B := Global.scal h b
  have hB : 0 < B := hm.trans_le (hb haK)
  have h₁ : 0 ≤ Q / m := (div_pos hQ hm).le
  have h₂ : 0 ≤ B / Q := (div_pos hB hQ).le
  have h₃ : 0 < (|D| + 1) * √Q := mul_pos (by positivity) (Real.sqrt_pos.2 hQ)
  refine ⟨_, hF.eventually_isCapPoint_of_bounds hd hK hψ hε hp htop hin hout
    (C₀ := Q / m + B / Q + (|D| + 1) * √Q) (by linarith) fun z hz => ⟨?_, ?_, ?_⟩⟩
  · calc Q = Q / m * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul (by linarith) (ha hz) hm.le (by linarith)
  · calc Global.scal h z ≤ B / Q * Q := (hb hz).trans_eq (div_mul_cancel₀ _ hQ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hQ.le
  · have hzD : dist p z < |D| + 1 :=
      ((mem_closedBall'.1 (hKD hz)).trans (le_abs_self D)).trans_lt (lt_add_one _)
    rw [lt_div_iff₀ (Real.sqrt_pos.2 hQ)]
    calc dist p z * √Q < (|D| + 1) * √Q := mul_lt_mul_of_pos_right hzD (Real.sqrt_pos.2 hQ)
      _ ≤ _ := by linarith

end Riemannian
