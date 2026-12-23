/-
The part of a manifold discarded by a surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Image
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.CanonicalComponent
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.PostManifold
import Canon.Lemmas.Riemannian.Surgery.Existence.TwoCaps
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CoverSolution
import Canon.Lemmas.Riemannian.Surgery.Necks.Inversion
import Canon.Lemmas.Riemannian.Surgery.Necks.Limit

/-!
# The discarded part of a surgery

Let a closed three-manifold be cut along the middle spheres of sufficiently good necks, and let
every point of the inner part `D` have a canonical neighbourhood.  The completion of `D` by caps is
then covered by necks and caps, or is a component of positive Ricci curvature: a neighbourhood
which crosses a sphere is contained in a band of bounded width about it, and the bands become caps.

* `Riemannian.Surgery.exists_isSphericalSpaceForm_of_discarded`: the components of the completion
  with finite fundamental group, and the irreducible ones, are spherical space forms.
-/

open scoped Manifold ContDiff Topology
open Topology (IsInducing IsOpenEmbedding)
open Bundle Set Filter Function TopologicalSpace
open Metric (closedBall sphere)
open EuclideanGeometry (inversion)

noncomputable section

set_option maxSynthPendingDepth 6

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- What a point of the inner part of a cut manifold has: it is in the band of width `S` about one
of the spheres, or its neck, or its cap with the neck, or its whole component of positive Ricci
curvature lies in the inner part. -/
private theorem exists_band_or_inside {L : ℝ} (hL : 0 < L) :
    ∃ ε₀ > 0, ∀ (ε C : ℝ), 0 < ε → ε ≤ ε₀ → ∃ S > 0, ∃ δ₀ > 0, ∀ {M : Type u}
      [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ι : Type} {φ : ι → Space 3 → M} {Q : ι → ℝ} {δ : ℝ}, δ ≤ δ₀ →
      (∀ a, IsNeck g δ (Q a) (φ a)) → ∀ {K D : Set M}, IsOpen K → IsOpen D → Disjoint K D →
      K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ → ∀ x ∈ D,
      (IsNeckCentre g ε x ∨ IsCapPoint g ε C x ∨ IsPositiveComponentPoint g C x) →
      (∃ a, ∃ u : Space 3, u ≠ 0 ∧ |Real.log ‖u‖| ≤ S ∧ φ a u = x) ∨
      (∃ Q' ψ, IsNeck g ε Q' ψ ∧ ψ '' shell 3 L ⊆ D ∧ ∃ y, ‖y‖ = 1 ∧ ψ y = x) ∨
      (∃ K' Q' ψ, IsNeck g ε Q' ψ ∧ x ∈ interior K' ∧
        (NecksCaps.IsBallWith (Space 3) K' (ψ '' sphere 0 1) ∨
          NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) K' (ψ '' sphere 0 1)) ∧
        Disjoint (ψ '' {y ∈ shell 3 ε⁻¹ | 1 < ‖y‖}) K' ∧ K' ∪ ψ '' shell 3 L ⊆ D ∧
        IsPreconnected (K' ∪ ψ '' shell 3 L)) ∨
      (connectedComponent x ⊆ D ∧
        ∀ z ∈ connectedComponent x, ∀ v : TangentSpace (𝓡 3) z, v ≠ 0 →
          0 < ricciTensor g z v v) := by
  obtain ⟨εb, hεb, hov⟩ := exists_band_overlap.{u} hL.le one_pos
  obtain ⟨εs, hεs, hscal⟩ := exists_scal_near_neck (η := 1 / 2) (by norm_num)
  refine ⟨min εb (L + 1)⁻¹, lt_min hεb (by positivity), ?_⟩
  intro ε C hε hεε
  have hLε : L < ε⁻¹ := by
    have h := hεε.trans (min_le_right _ _)
    rw [le_inv_comm₀ hε (by positivity)] at h
    linarith
  set Λ := |C| * √(2 * |C|) + 1
  have hΛ : 0 < Λ := by positivity
  set S := 5 * L + 1 + Λ
  have hS : 0 < S := by positivity
  refine ⟨S, hS, min (min ε εs) (min 1 (S + 1)⁻¹),
    lt_min (lt_min hε hεs) (lt_min one_pos (by positivity)), ?_⟩
  intro M _ _ _ _ g ι φ Q δ hδ hφ K D hK hD hKD hu x hx hcan
  have hδε : δ ≤ ε := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδs : δ ≤ εs := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- the spheres
  set Sph : Set M := ⋃ a, φ a '' sphere 0 1
  have hxS : x ∉ Sph := hu.subset (mem_union_right K hx)
  have hinD : ∀ {T : Set M}, IsPreconnected T → x ∈ T → Disjoint T Sph → T ⊆ D := fun hT hxT hd =>
    hT.subset_left_of_subset_union hD hK hKD.symm
      (fun z hz => by rw [union_comm, hu]; exact disjoint_left.1 hd hz) ⟨x, hxT, hx⟩
  have hroom : ∀ (a : ι) {u : Space 3}, |Real.log ‖u‖| ≤ 5 * L + 1 →
      |Real.log ‖u‖| + Λ < δ⁻¹ := fun a u hu => by
    have h := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_inv_comm₀ (hφ a).quality_pos (by positivity)] at h
    linarith
  -- a ball which reaches a band is in a wider band
  have hnear : ∀ (a : ι) {u : Space 3} {Q' : ℝ}, u ≠ 0 → |Real.log ‖u‖| ≤ 5 * L + 1 →
      Global.scal g (φ a u) ≤ C * Q' → φ a u ∈ ball g x (C / √Q') →
      ∃ a, ∃ u : Space 3, u ≠ 0 ∧ |Real.log ‖u‖| ≤ S ∧ φ a u = x := by
    intro a u Q' hu0 hu hRQ hball
    have hush : u ∈ shell 3 δ⁻¹ :=
      mem_shell_of_abs_log_lt hu0 (by linarith [hroom a hu])
    have hQa := (hφ a).scale_pos
    have hR := (abs_le.1 (hscal g (hφ a) hδs u hush)).1
    have hpos : 0 < C / √Q' := by
      by_contra hle
      let _ : RiemannianBundle (fun z : M => TangentSpace (𝓡 3) z) := ⟨g.toRiemannianMetric⟩
      have h0 : Manifold.riemannianEDist (𝓡 3) x (φ a u) < ENNReal.ofReal (C / √Q') := hball
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hle)] at h0
      exact ENNReal.not_lt_zero h0
    have hQ' : 0 < Q' := by
      by_contra hle
      rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hle), div_zero] at hpos
      exact lt_irrefl _ hpos
    have hC : 0 < C := (div_pos_iff_of_pos_right (Real.sqrt_pos.2 hQ')).1 hpos
    have hrad : C / √Q' ≤ Λ / √(Q a) := by
      have hs : √(Q a) ≤ √(2 * C) * √Q' := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hQ') (Real.sqrt_pos.2 hQa)]
      calc C * √(Q a) ≤ C * (√(2 * C) * √Q') := mul_le_mul_of_nonneg_left hs hC.le
        _ ≤ Λ * √Q' := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by simp [Λ, abs_of_pos hC]) (Real.sqrt_nonneg _)
    have hball' : x ∈ ball g (φ a u) (Λ / √(Q a)) := by
      refine ball_subset_ball hrad ?_
      let _ : RiemannianBundle (fun z : M => TangentSpace (𝓡 3) z) := ⟨g.toRiemannianMetric⟩
      show Manifold.riemannianEDist (𝓡 3) (φ a u) x < ENNReal.ofReal (C / √Q')
      rw [Manifold.riemannianEDist_comm]
      exact hball
    obtain ⟨b, hb, hbx, hlog⟩ :=
      (hφ a).exists_abs_log_le_of_mem_ball hδ1 hu0 (hroom a hu) hball'
    refine ⟨a, b, ne_zero_of_mem_shell hb, ?_, hbx⟩
    have := abs_sub_abs_le_abs_sub (Real.log ‖b‖) (Real.log ‖u‖)
    linarith
  have hmid : ∀ {p : M}, p ∈ Sph → ∃ a, ∃ u : Space 3, u ≠ 0 ∧ |Real.log ‖u‖| ≤ 5 * L + 1 ∧
      φ a u = p := fun {p} hp => by
    obtain ⟨a, u, hu, hup⟩ := mem_iUnion.1 hp
    rw [mem_sphere_zero_iff_norm] at hu
    exact ⟨a, u, norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero),
      by rw [hu, Real.log_one, abs_zero]; positivity, hup⟩
  -- a neck which crosses a sphere has its middle in a band
  have hcross : ∀ {Q' : ℝ} {ψ : Space 3 → M}, IsNeck g ε Q' ψ →
      ¬Disjoint (ψ '' shell 3 L) Sph → ∀ p ∈ ψ '' sphere 0 1,
      ∃ a, ∃ u : Space 3, u ≠ 0 ∧ |Real.log ‖u‖| ≤ 5 * L + 1 ∧ φ a u = p := by
    intro Q' ψ hψ hnd p hp
    obtain ⟨_, ⟨b, hb, rfl⟩, hbS⟩ := not_disjoint_iff.1 hnd
    obtain ⟨a, z, hz, hzb⟩ := mem_iUnion.1 hbS
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨-, -, hgr⟩ := hov g ε (Q a) Q' (φ a) ψ (hεε.trans (min_le_left _ _))
      ((hφ a).mono hδε) hψ z b (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
      (ne_zero_of_mem_shell hb) (by rw [hz, Real.log_one, abs_zero]; exact hL.le)
      (abs_log_lt_of_mem_shell hb).le hzb
    obtain ⟨w, -, hw, -, hrange⟩ := hgr 1 one_pos (by rw [Real.log_one, abs_zero]; exact hL.le)
    obtain ⟨θ, hθ⟩ := hrange.superset hp
    refine ⟨a, Real.exp (w θ) • (θ : Space 3),
      smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere θ), ?_, hθ⟩
    rw [norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
    exact hw θ
  have hconn : ∀ {Q' : ℝ} {ψ : Space 3 → M}, IsNeck g ε Q' ψ →
      IsPreconnected (ψ '' shell 3 L) := fun {Q' ψ} hψ => by
    refine IsPreconnected.image ?_ ψ (hψ.contMDiffOn.continuousOn.mono (shell_mono hLε.le))
    simpa [shell] using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
      (b := Real.exp L) (Real.exp_pos (-L)).le
  rcases hcan with ⟨Q', ψ, hψ, y, hy, hyx⟩ | ⟨K', Q', ψ, hψ, hxK, htop, hinn, hout, hcap⟩ | hpos
  · by_cases hd : Disjoint (ψ '' shell 3 L) Sph
    · exact .inr (.inl ⟨Q', ψ, hψ, hinD (hconn hψ)
        ⟨y, mem_shell_of_norm_eq_one hL hy, hyx⟩ hd, y, hy, hyx⟩)
    · obtain ⟨a, u, hu0, hu, hux⟩ := hcross hψ hd x ⟨y, mem_sphere_zero_iff_norm.2 hy, hyx⟩
      exact .inl ⟨a, u, hu0, hu.trans (by linarith), hux⟩
  · obtain ⟨-, hKc, -⟩ := isCap_topology hψ htop hinn
    have hrim : ψ '' sphere 0 1 ⊆ K' := htop.elim (·.rim_subset) (·.rim_subset)
    by_cases hd : Disjoint (K' ∪ ψ '' shell 3 L) Sph
    · obtain ⟨e, he⟩ := exists_norm_eq (Space 3) zero_le_one
      have hcon : IsPreconnected (K' ∪ ψ '' shell 3 L) :=
        hKc.union (ψ e) (hrim (mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 he)))
          (mem_image_of_mem ψ (mem_shell_of_norm_eq_one hL he)) (hconn hψ)
      exact .inr (.inr (.inl ⟨K', Q', ψ, hψ, hxK, htop, hout,
        hinD hcon (.inl (interior_subset hxK)) hd, hcon⟩))
    · obtain ⟨p, hp, hpa⟩ : ∃ p ∈ K', ∃ a, ∃ u : Space 3, u ≠ 0 ∧
          |Real.log ‖u‖| ≤ 5 * L + 1 ∧ φ a u = p := by
        obtain ⟨p, hp | hp, hpS⟩ := not_disjoint_iff.1 hd
        · exact ⟨p, hp, hmid hpS⟩
        · obtain ⟨e, he⟩ := exists_norm_eq (Space 3) zero_le_one
          have hpe := mem_image_of_mem ψ (mem_sphere_zero_iff_norm.2 he)
          exact ⟨ψ e, hrim hpe, hcross hψ (not_disjoint_iff.2 ⟨p, hp, hpS⟩) _ hpe⟩
      obtain ⟨a, u, hu0, hu, rfl⟩ := hpa
      exact .inl (hnear a hu0 hu (hcap _ hp).2.1 (hcap _ hp).2.2)
  · by_cases hd : Disjoint (connectedComponent x) Sph
    · exact .inr (.inr (.inr ⟨hinD isPreconnected_connectedComponent mem_connectedComponent hd,
        fun z hz => (hpos z hz).1⟩))
    · obtain ⟨p, hp, hpS⟩ := not_disjoint_iff.1 hd
      obtain ⟨a, u, hu0, hu, rfl⟩ := hmid hpS
      exact .inl (hnear a hu0 hu (hpos _ hp).2.2.1 (hpos _ hp).2.2.2)

/-- **The discarded part of a surgery consists of spherical space forms**, as far as its components
have finite fundamental group or are irreducible: let `C'` complete by caps the inner part `D` of
a closed three-manifold cut along the middle spheres of sufficiently good necks; if all points of `D` have
canonical neighbourhoods, every component of `C'` which is irreducible or has finite fundamental
group is one. -/
theorem exists_isSphericalSpaceForm_of_discarded :
    ∃ ε₀ > 0, ∀ (ε C : ℝ), 0 < ε → ε ≤ ε₀ → ∃ δ₀ > 0, ∀ {M : Type u} [TopologicalSpace M]
      [T2Space M] [CompactSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ι : Type} [Finite ι] {φ : ι → Space 3 → M} {Q : ι → ℝ} {δ : ℝ}, δ ≤ δ₀ →
      (∀ a, IsNeck g δ (Q a) (φ a)) → ∀ {K D : Set M}, IsOpen K → IsOpen D → Disjoint K D →
      K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ → (∀ a, ∀ z ∈ shell 3 δ⁻¹, 1 < ‖z‖ → φ a z ∈ K) →
      (∀ x ∈ D, IsCanonicalAt g ε C x) →
      ∀ {C' : Type u} [TopologicalSpace C'] [T2Space C'] [CompactSpace C']
        [ChartedSpace (Space 3) C'] [IsManifold (𝓡 3) ∞ C'] {j : C' → M}
        {ψ : ι → Space 3 → C'},
        IsCapped (Real.exp δ⁻¹) (fun a z => φ a (inversion 0 1 z)) D j ψ →
        ∀ W : Opens C', IsClosed (W : Set C') → IsConnected (W : Set C') →
          ∀ q : W, Finite (FundamentalGroup W q) ∨ Manifold3.IsIrreducible W →
            IsSphericalSpaceForm 3 W := by
  classical
  obtain ⟨εA, hεA, hlift⟩ := exists_isSphericalSpaceForm_of_lifted_necks.{u}
  set ε₁ := min εA (1 / 2)
  have hε₁ : 0 < ε₁ := lt_min hεA (by norm_num)
  have hε₁2 : ε₁ < 2 := by linarith [min_le_right εA (1 / 2)]
  set L := ε₁⁻¹
  have hL : 1 < L := (one_lt_inv₀ hε₁).2 (by linarith [min_le_right εA (1 / 2)])
  obtain ⟨εc, hεc, hclass⟩ := exists_band_or_inside.{u} (one_pos.trans hL)
  refine ⟨min εc ε₁, lt_min hεc hε₁, ?_⟩
  intro ε C hε hεε
  obtain ⟨S, hS, δc, hδc, hband⟩ := hclass ε C hε (hεε.trans (min_le_left _ _))
  set s := S + L + 1 with hs
  obtain ⟨δi, hδi, hinv⟩ := exists_isNeck_inversion.{u} (ε' := (L + s)⁻¹) (by positivity)
  refine ⟨min (min δc δi) (L + s + 1)⁻¹, lt_min (lt_min hδc hδi) (by positivity), ?_⟩
  intro M _ _ _ _ _ g ι _ φ Q δ hδ hφ K D hK hD hKD hu houtK hcan C' _ _ _ _ _ j ψ hC W hW hW' m hm
  have hLε : ε ≤ ε₁ := hεε.trans (min_le_right _ _)
  set R := Real.exp δ⁻¹
  set T : Set C' := (⋃ a, ψ a '' closedBall 0 1)ᶜ
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 hW'
  have : Nonempty C' := ⟨m⟩
  have hsR : ∀ a : ι, s + L < δ⁻¹ := fun a => by
    have h := hδ.trans (min_le_right _ _)
    rw [le_inv_comm₀ (hφ a).quality_pos (by positivity)] at h
    linarith
  have hR : ∀ a : ι, 1 < R := fun a =>
    Real.one_lt_exp_iff.2 (inv_pos.2 (hφ a).quality_pos)
  have hTo : IsOpen T := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
    · simp [T]
    · exact (hC.isClosed_caps (hR a)).isOpen_compl
  set inv : M → C' := invFunOn j T
  have hinvT : ∀ y ∈ D, inv y ∈ T ∧ j (inv y) = y := fun y hy =>
    have h : y ∈ j '' T := hC.image_eq.superset hy
    ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hinvC : ContinuousOn inv D := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hC.image_eq.superset hy
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hTo hC.injOn hz
      (hC.isLocalDiffeomorphOn ⟨z, hz⟩)).contMDiffAt.continuousAt.continuousWithinAt
  -- the part of `M` which goes into `W`, as a map to `W`
  let q : M → W := fun y => if h : inv y ∈ W then ⟨_, h⟩ else m
  have hpart : ∀ {E : Set M}, IsPreconnected E → E ⊆ D → (∃ y ∈ E, inv y ∈ W) →
      (∀ y ∈ E, (q y : C') = inv y ∧ j (q y) = y ∧ (q y : C') ∈ T) ∧ ContinuousOn q E ∧
        InjOn q E := by
    intro E hE hED hne
    obtain ⟨y₀, hy₀, hy₀W⟩ := hne
    have hmem : ∀ y ∈ E, (q y : C') = inv y := fun y hy => by
      have h : inv y ∈ W := (hE.image inv (hinvC.mono hED)).subset_isClopen ⟨hW, W.2⟩
        ⟨_, mem_image_of_mem inv hy₀, hy₀W⟩ (mem_image_of_mem inv hy)
      simp only [q, dif_pos h]
    refine ⟨fun y hy => ⟨hmem y hy, ?_, ?_⟩,
      IsInducing.subtypeVal.continuousOn_iff.2 ((hinvC.mono hED).congr hmem),
      fun y hy y' hy' h => ?_⟩
    · rw [hmem y hy]; exact (hinvT y (hED hy)).2
    · rw [hmem y hy]; exact (hinvT y (hED hy)).1
    · rw [← (hinvT y (hED hy)).2, ← (hinvT y' (hED hy')).2, ← hmem y hy, ← hmem y' hy', h]
  -- neck charts inside `D` go to charts of `W`
  have hchart : ∀ {Q' : ℝ} {χ : Space 3 → M} {E : Set M}, IsNeck g ε₁ Q' χ →
      IsPreconnected E → E ⊆ D → χ '' shell 3 L ⊆ E → (∃ y ∈ E, inv y ∈ W) →
      IsOpenEmbedding (fun p => q (neckChart ε₁ 0 χ p)) ∧
        ∀ p, q (neckChart ε₁ 0 χ p) ∈ (Subtype.val ⁻¹' T : Set W) ∧
          j (q (neckChart ε₁ 0 χ p)) = neckChart ε₁ 0 χ p := by
    intro Q' χ E hχ hE hED hsub hne
    obtain ⟨hq, hqc, hqi⟩ := hpart hE hED hne
    have hc := hχ.isOpenEmbedding_neckChart hε₁2 0
    have hcE : ∀ p, neckChart ε₁ 0 χ p ∈ E := fun p =>
      hsub ((hχ.range_neckChart 0).subset (mem_range_self p))
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hqc.comp_continuous hc.continuous hcE)
      (fun p p' h => hc.injective (hqi (hcE p) (hcE p') h)) fun V hV => ?_,
      fun p => ⟨(hq _ (hcE p)).2.2, (hq _ (hcE p)).2.1⟩⟩
    have he : (fun p => q (neckChart ε₁ 0 χ p)) '' V =
        Subtype.val ⁻¹' (T ∩ j ⁻¹' (neckChart ε₁ 0 χ '' V)) := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hq _ (hcE p)).2.2, p, hp, (hq _ (hcE p)).2.1.symm⟩
      · rintro ⟨hwT, p, hp, hpw⟩
        exact ⟨p, hp, Subtype.ext (hC.injOn (hq _ (hcE p)).2.2 hwT
          ((hq _ (hcE p)).2.1.trans hpw))⟩
    rw [he]
    refine (ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) hTo
      (hc.isOpenMap V hV)).preimage continuous_subtype_val
    exact (hC.isLocalDiffeomorphOn ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  by_cases hpos : ∃ w : W, (w : C') ∈ T ∧ connectedComponent (j w) ⊆ D ∧
      ∀ z ∈ connectedComponent (j w), ∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor g z v v
  · -- a component of positive Ricci curvature
    obtain ⟨w, hwT, hwD, hric⟩ := hpos
    set U := connectedComponent (j w)
    have := ChartedSpace.locallyPathConnectedSpace (Space 3) M
    have hUo : IsOpen U := isOpen_connectedComponent
    have hinU : inv (j w) = w := hC.injOn.leftInvOn_invFunOn hwT
    have hclo : IsClopen (inv '' U) := by
      refine ⟨((isClosed_connectedComponent.isCompact).image_of_continuousOn
        (hinvC.mono hwD)).isClosed, ?_⟩
      have he : inv '' U = T ∩ j ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(hinvT y (hwD hy)).1, by rw [mem_preimage, (hinvT y (hwD hy)).2]; exact hy⟩
        · rintro ⟨hzT, hz⟩
          exact ⟨j z, hz, hC.injOn.leftInvOn_invFunOn hzT⟩
      rw [he]
      exact ContinuousOn.isOpen_inter_preimage (fun z hz =>
        (hC.isLocalDiffeomorphOn ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt) hTo hUo
    have hall : ∀ v : W, (v : C') ∈ T ∧ j v ∈ U := fun v => by
      obtain ⟨y, hy, hyv⟩ := hW'.isPreconnected.subset_isClopen hclo
        ⟨w, w.2, j w, mem_connectedComponent, hinU⟩ v.2
      rw [← hyv, (hinvT y (hwD hy)).2]
      exact ⟨(hinvT y (hwD hy)).1, hy⟩
    let p : W → M := fun v => j v
    have hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p := fun v =>
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) W v).comp (𝓡 3) M
        (hC.isLocalDiffeomorphOn ⟨v.1, (hall v).1⟩)
    have hinj : ∀ v, Injective (mfderiv (𝓡 3) (𝓡 3) p v) := fun v =>
      ((hp v).bijective_mfderiv (by simp)).injective
    obtain ⟨g₀, hg₀⟩ := exists_metric_comap g hp.contMDiff hinj
    have hg : HasPositiveRicciCurvature g₀ := fun z v hv => by
      rw [IsPullbackMetric.ricciTensor_eq (g := g) (p := p) ⟨hp, hg₀⟩ z v v]
      exact hric _ (hall z).2 _ fun h => hv (hinj z (h.trans (map_zero _).symm))
    obtain ⟨g', κ, hκ, hg'⟩ := exists_constantPositiveCurvature_of_positiveRicci_proved g₀ hg
    exact SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature (by norm_num) hκ hg'
  refine hlift g ε₁ hε₁ (min_le_left _ _) (Subtype.val ⁻¹' T) (fun v => j v)
    (fun v hv v' hv' h => Subtype.ext (hC.injOn hv hv' h)) (fun z => ?_) m hm
  -- the cap at a shell
  have hcapcase : ∀ a, ∀ w : Space 3, ‖w‖ ≤ Real.exp S → ψ a w = z →
      ∃ (Q' : ℝ) (χ : Space 3 → M) (c : sphere (0 : Space 3) 1 × ℝ → W),
        IsNeck g ε₁ Q' χ ∧ IsOpenEmbedding c ∧
        (∀ p, c p ∈ (Subtype.val ⁻¹' T : Set W) ∧ j (c p) = neckChart ε₁ 0 χ p) ∧
        (z ∈ c '' univ ×ˢ Ioo (-1) 1 ∨ ∃ body, ∃ t ∈ ({-1, 1} : Set ℝ),
          z ∈ body \ (range fun v => c (v, t)) ∧
          (NecksCaps.IsBallWith (Space 3) body (range fun v => c (v, t)) ∨
            NecksCaps.IsPuncturedWith (FinRealProjectiveSpace 3) (Space 3) body
              (range fun v => c (v, t)))) := by
    intro a w hw hwz
    have hsR := hsR a
    have hs0 : 0 < s := by positivity
    set c₀ := Real.exp s with hc₀
    let χ : Space 3 → M := fun z => φ a (inversion 0 1 (c₀ • z))
    have hχ : IsNeck g ε₁ (Q a) χ := by
      refine (hinv g (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) (hφ a)).dilate
        (Real.exp_pos s) hε₁ ?_
      rw [inv_inv, Real.log_exp, abs_of_pos hs0]
    -- the outer points of the cap
    have hcapR : ∀ y ∈ shell 3 L, 1 < ‖c₀ • y‖ ∧ ‖c₀ • y‖ < R := fun y hy => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
      constructor
      · calc (1 : ℝ) ≤ c₀ * Real.exp (-L) := by
              rw [hc₀, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
          _ < c₀ * ‖y‖ := mul_lt_mul_of_pos_left hy.1 (Real.exp_pos s)
      · calc c₀ * ‖y‖ < c₀ * Real.exp L := mul_lt_mul_of_pos_left hy.2 (Real.exp_pos s)
          _ ≤ R := by rw [hc₀, ← Real.exp_add]; exact Real.exp_le_exp.2 hsR.le
    have hjψ : ∀ y ∈ shell 3 L, j (ψ a (c₀ • y)) = χ y ∧ ψ a (c₀ • y) ∈ T := fun y hy =>
      ⟨hC.apply_cap a _ (hcapR y hy).1 (hcapR y hy).2,
        hC.apply_notMem (hR a) (hcapR y hy).1 (hcapR y hy).2⟩
    have hED : χ '' shell 3 L ⊆ D := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← (hjψ y hy).1]
      exact hC.image_eq.subset (mem_image_of_mem j (hjψ y hy).2)
    have hE : IsPreconnected (χ '' shell 3 L) := by
      refine IsPreconnected.image ?_ χ hχ.contMDiffOn.continuousOn
      simpa [shell] using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
        (b := Real.exp L) (Real.exp_pos (-L)).le
    -- the ball is in `W`
    have hwR : w ∈ Metric.ball (0 : Space 3) R :=
      mem_ball_zero_iff.2 (hw.trans_lt (Real.exp_lt_exp.2 (by linarith)))
    have hball : ∀ y ∈ Metric.ball (0 : Space 3) R, ψ a y ∈ W := fun y hy =>
      (((convex_ball _ _).isPreconnected.image (ψ a) fun y hy =>
        (hC.isLocalDiffeomorphOn_cap a ⟨y, hy⟩).contMDiffAt.continuousAt.continuousWithinAt))
        |>.subset_isClopen ⟨hW, W.2⟩ ⟨_, ⟨w, hwR, hwz⟩, z.2⟩ (mem_image_of_mem _ hy)
    have hinvχ : ∀ y ∈ shell 3 L, inv (χ y) = ψ a (c₀ • y) := fun y hy => by
      rw [← (hjψ y hy).1]
      exact hC.injOn.leftInvOn_invFunOn (hjψ y hy).2
    obtain ⟨e, he⟩ := exists_norm_eq (Space 3) zero_le_one
    have hesh : e ∈ shell 3 L := mem_shell_of_norm_eq_one (one_pos.trans hL) he
    have hne : ∃ y ∈ χ '' shell 3 L, inv y ∈ W :=
      ⟨_, mem_image_of_mem χ hesh, by
        rw [hinvχ e hesh]; exact hball _ (mem_ball_zero_iff.2 (hcapR e hesh).2)⟩
    obtain ⟨hc, hcT⟩ := hchart hχ hE hED subset_rfl hne
    obtain ⟨hq, -, -⟩ := hpart hE hED hne
    refine ⟨Q a, χ, _, hχ, hc, hcT, .inr ?_⟩
    -- the ball up to the slice at height `-1`
    set h := neckHeight ε₁ 0 (-1) with hh
    have hh1 : |h| ≤ 1 := (abs_neckHeight_le hε₁ 0 (-1)).trans (by norm_num)
    set r := Real.exp (s + h) with hr
    have hwr : ‖w‖ < r := hw.trans_lt (Real.exp_lt_exp.2 (by linarith [(abs_le.1 hh1).1]))
    have hrR : r < R := Real.exp_lt_exp.2 (by linarith [(abs_le.1 hh1).2])
    have hr0 : 0 < r := Real.exp_pos _
    have hrball : ∀ y ∈ closedBall (0 : Space 3) 1, r • y ∈ Metric.ball (0 : Space 3) R :=
      fun y hy => by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hy)).trans_lt hrR
    let b : closedBall (0 : Space 3) 1 → W := fun y => ⟨ψ a (r • y.1), hball _ (hrball _ y.2)⟩
    have : CompactSpace (closedBall (0 : Space 3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hbi : Injective b := fun y y' hyy => by
      have h := hC.injOn_cap (x₁ := (a, r • y.1)) (x₂ := (a, r • y'.1))
        ⟨trivial, hrball _ y.2⟩ ⟨trivial, hrball _ y'.2⟩ (congrArg Subtype.val hyy)
      exact Subtype.ext (smul_right_injective (Space 3) hr0.ne' (Prod.mk.inj h).2)
    have hbc : Continuous b :=
      ((show ContinuousOn (ψ a) (Metric.ball 0 R) from fun y hy =>
        (hC.isLocalDiffeomorphOn_cap a ⟨y, hy⟩).contMDiffAt.continuousAt.continuousWithinAt)
        |>.comp_continuous (continuous_subtype_val.const_smul r) fun y => hrball _ y.2).subtype_mk _
    have hrim : (range fun θ : sphere (0 : Space 3) 1 =>
        b ⟨θ, Metric.sphere_subset_closedBall θ.2⟩) =
        range fun v => q (neckChart ε₁ 0 χ (v, -1)) := by
      congr 1
      ext v
      have hvsh : Real.exp h • (v : Space 3) ∈ shell 3 L :=
        exp_neckHeight_smul_mem_shell hε₁ 0 (-1) v
      show ψ a (r • (v : Space 3)) = (q (χ (Real.exp h • (v : Space 3))) : C')
      rw [(hq _ (mem_image_of_mem χ hvsh)).1, hinvχ _ hvsh, hc₀, smul_smul, ← Real.exp_add]
    refine ⟨range b, -1, Or.inl rfl, ⟨⟨⟨r⁻¹ • w, ?_⟩, ?_⟩, ?_⟩,
      Or.inl ⟨b, (hbc.isClosedEmbedding hbi).isEmbedding, rfl, hrim⟩⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
        inv_mul_le_iff₀ hr0, mul_one]
      exact hwr.le
    · exact Subtype.ext (by simp [b, smul_smul, hr0.ne', hwz])
    · rw [← hrim]
      rintro ⟨θ, hθ⟩
      have hval : ψ a (r • (θ : Space 3)) = ψ a w := by
        rw [hwz]; exact congrArg Subtype.val hθ
      have h := (Prod.mk.inj (hC.injOn_cap (x₁ := (a, r • (θ : Space 3))) (x₂ := (a, w))
        ⟨trivial, hrball _ (Metric.sphere_subset_closedBall θ.2)⟩ ⟨trivial, hwR⟩ hval)).2
      rw [← h, norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one,
        Real.norm_of_nonneg hr0.le] at hwr
      exact lt_irrefl _ hwr
  by_cases hzT : (z : C') ∈ T
  swap
  · obtain ⟨a, w, hw, hwz⟩ := mem_iUnion.1 (not_notMem.1 hzT)
    exact hcapcase a w ((mem_closedBall_zero_iff.1 hw).trans (Real.one_le_exp hS.le)) hwz
  have hzD : j z ∈ D := hC.image_eq.subset (mem_image_of_mem j hzT)
  have hinz : inv (j z) = z := hC.injOn.leftInvOn_invFunOn hzT
  rcases hband g (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))) hφ hK hD hKD hu (j z) hzD
      (hcan _ hzD).1 with ⟨a, u, hu0, hu', hux⟩ | ⟨Q', χ, hχ, hχD, y, hy, hyx⟩ |
      ⟨K', Q', χ, hχ, hzK, htop, hout, hKD', hcon⟩ | ⟨hU, hric⟩
  · -- in a band: the inversion of `u` is in the cap
    have hush : u ∈ shell 3 δ⁻¹ :=
      mem_shell_of_abs_log_lt hu0 (hu'.trans_lt (by linarith [hsR a]))
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hu1 : ‖u‖ < 1 := by
      refine (not_le.1 fun h => ?_)
      rcases h.eq_or_lt with h | h
      · exact (hu.subset (mem_union_right K hzD)) (hux ▸
          mem_iUnion.2 ⟨a, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h.symm)⟩)
      · exact disjoint_left.1 hKD (hux ▸ houtK a u hush h) hzD
    set w := inversion (0 : Space 3) 1 u with hwdef
    have hwn : ‖w‖ = ‖u‖⁻¹ := by
      simpa using EuclideanGeometry.dist_inversion_center (0 : Space 3) u 1
    have hw1 : 1 < ‖w‖ := hwn ▸ (one_lt_inv₀ hn).2 hu1
    have hwS : ‖w‖ ≤ Real.exp S := by
      rw [hwn, inv_le_comm₀ hn (Real.exp_pos _), ← Real.exp_neg]
      exact (Real.le_log_iff_exp_le hn).1 (abs_le.1 hu').1
    have hwR : ‖w‖ < R := hwS.trans_lt (Real.exp_lt_exp.2 (by linarith [hsR a]))
    refine hcapcase a w hwS (hC.injOn (hC.apply_notMem (hR a) hw1 hwR) hzT ?_)
    rw [hC.apply_cap a w hw1 hwR, hwdef, EuclideanGeometry.inversion_inversion _ one_ne_zero, hux]
  · -- the middle of a neck
    have hχ₁ := hχ.mono hLε
    have hyL : y ∈ shell 3 L := mem_shell_of_norm_eq_one (one_pos.trans hL) hy
    have hE : IsPreconnected (χ '' shell 3 L) := by
      refine IsPreconnected.image ?_ χ hχ₁.contMDiffOn.continuousOn
      simpa [shell] using Manifold.isPreconnected_norm_sub_mem_Ioo one_lt_rank_space (0 : Space 3)
        (b := Real.exp L) (Real.exp_pos (-L)).le
    have hne : ∃ p ∈ χ '' shell 3 L, inv p ∈ W :=
      ⟨_, mem_image_of_mem χ hyL, by rw [hyx, hinz]; exact z.2⟩
    obtain ⟨hc, hcT⟩ := hchart hχ₁ hE hχD subset_rfl hne
    refine ⟨Q', χ, _, hχ₁, hc, hcT, .inl ⟨(⟨y, mem_sphere_zero_iff_norm.2 hy⟩, 0),
      ⟨trivial, by norm_num⟩, Subtype.ext ?_⟩⟩
    obtain ⟨hq, -, -⟩ := hpart hE hχD hne
    show (q (neckChart ε₁ 0 χ (⟨y, _⟩, 0)) : C') = z
    simp only [neckChart, neckHeight, sub_zero, zero_div, Real.arctan_zero, mul_zero,
      Real.exp_zero, one_smul]
    rw [(hq _ (mem_image_of_mem χ hyL)).1, hyx, hinz]
  · -- inside a cap
    have hχ₁ := hχ.mono hLε
    have hne : ∃ p ∈ K' ∪ χ '' shell 3 L, inv p ∈ W :=
      ⟨j z, .inl (interior_subset hzK), by rw [hinz]; exact z.2⟩
    obtain ⟨hc, hcT⟩ := hchart hχ₁ hcon hKD' subset_union_right hne
    obtain ⟨hq, hqc, hqi⟩ := hpart hcon hKD' hne
    refine ⟨Q', χ, _, hχ₁, hc, hcT, .inr ?_⟩
    obtain ⟨hP, hi, hnot⟩ := collar_of_cap hχ₁ hε₁2
      (hout.mono_left (image_mono fun p hp =>
        show p ∈ shell 3 ε⁻¹ ∧ _ from ⟨shell_mono (inv_anti₀ hε hLε) hp.1, hp.2⟩))
      (htop.elim (·.rim_subset) (·.rim_subset))
    have hsub : K' ∪ neckChart ε₁ 0 χ '' univ ×ˢ Icc 0 1 ⊆ K' ∪ χ '' shell 3 L :=
      union_subset_union_right _ ((image_subset_range _ _).trans (hχ₁.range_neckChart 0).subset)
    refine ⟨q '' (K' ∪ neckChart ε₁ 0 χ '' univ ×ˢ Icc 0 1), 1, Or.inr rfl,
      ⟨⟨j z, .inl (interior_subset hzK), Subtype.ext ?_⟩, ?_⟩, ?_⟩
    · rw [(hq _ (.inl (interior_subset hzK))).1, hinz]
    · rintro ⟨v, hv⟩
      refine hnot v ?_
      rw [← (hcT (v, 1)).2]
      show j (q (neckChart ε₁ 0 χ (v, 1))) ∈ K'
      rw [show q (neckChart ε₁ 0 χ (v, 1)) = z from hv]
      exact interior_subset hzK
    · have he : (range fun v => q (neckChart ε₁ 0 χ (v, 1))) =
          q '' range fun v => neckChart ε₁ 0 χ (v, 1) := range_comp q _
      rw [he]
      exact htop.imp
        (fun h => (h.union_product hP hi).image (hqc.mono hsub) (hqi.mono hsub))
        (fun h => (h.union_product hP hi).image (hqc.mono hsub) (hqi.mono hsub))
  · exact absurd ⟨z, hzT, hU, hric⟩ hpos

end Riemannian.Surgery

end
