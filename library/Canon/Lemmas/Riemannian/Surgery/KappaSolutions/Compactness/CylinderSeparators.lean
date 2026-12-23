/-
Separators from cylinder limits.
-/
import Canon.Lemmas.Covering.BandSeparation
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ProjectiveCap

/-!
# Separators from cylinder limits

If simply connected pointed manifolds converge to a round cylinder, then near the base points the
images of a band of spheres eventually separate, with points far from the band on both sides.

* `Riemannian.Surgery.isPreconnected_shell`: shells are connected.
* `Riemannian.Surgery.IsCylinderMap.eventually_exists_separators`: the separators.
-/

open Bundle Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- The shells of dimension three are connected. -/
theorem isPreconnected_shell (L : ℝ) : IsPreconnected (shell 3 L) := by
  have him : shell 3 L = (fun q : Space 3 × ℝ => q.2 • q.1) ''
      (sphere (0 : Space 3) 1 ×ˢ Ioo (Real.exp (-L)) (Real.exp L)) := by
    ext x
    constructor
    · intro hx
      have h0 : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hx)
      exact ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨by simp [norm_smul, h0.ne'], hx⟩, by simp [smul_smul, h0.ne']⟩
    · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      have h1 : ‖t • v‖ = t := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_eq_abs,
          abs_of_pos ((Real.exp_pos _).trans ht.1)]
      show Real.exp (-L) < ‖t • v‖ ∧ ‖t • v‖ < Real.exp L
      rw [h1]
      exact ht
  rw [him]
  refine ((isPreconnected_sphere ?_ 0 1).prod isPreconnected_Ioo).image _
    (continuous_snd.smul continuous_fst).continuousOn
  simp [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]

variable {ι : Type*} {l : Filter ι}
  {H : Type*} [MetricSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H] [ProperSpace H]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (Space 3) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M i => TangentSpace (𝓡 3) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
  {p : H} {F : ∀ i, H → M i} {D : ∀ i, M i → M i → ℝ} {Q : ℝ} {ρ : Space 3 → H}

/-- **Separators from a cylinder limit.** Let simply connected manifolds with the distances `D i`
converge to a manifold parametrised bijectively by the round cylinder.  Then eventually a set
within `C` of the base point separates, with points beyond `4 C` on both sides. -/
theorem IsCylinderMap.eventually_exists_separators [∀ i, SimplyConnectedSpace (M i)]
    (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    (hD : ∀ i, letI : RiemannianBundle (fun x : M i => TangentSpace (𝓡 3) x) :=
        ⟨(g i).toRiemannianMetric⟩
      ∀ a b : M i, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (D i a b))
    (hρ : IsCylinderMap h Q ρ) (hsurj : ρ '' {0}ᶜ = univ) (hinj : InjOn ρ {0}ᶜ) :
    ∃ C > 0, ∀ᶠ i in l, ∃ S A B : Set (M i), IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧
      x i ∈ S ∧ (∀ a ∈ S, D i (x i) a ≤ C) ∧ (∃ a ∈ A, 4 * C ≤ D i (x i) a) ∧
      ∃ b ∈ B, 4 * C ≤ D i (x i) b := by
  have : ∀ i, LocallyPathConnectedSpace (M i) := fun i =>
    ChartedSpace.locallyPathConnectedSpace (Space 3) (M i)
  have : Nonempty H := ⟨p⟩
  obtain ⟨z₀, hz₀, hp⟩ := hsurj.ge (mem_univ p)
  have hz₀' : (z₀ : Space 3) ≠ 0 := hz₀
  set f : Space 3 → ℝ := fun y => Real.log ‖y‖
  set ℓ := f z₀
  -- closed shells
  let A : ℝ → Set (Space 3) := fun L => {y | Real.exp (-L) ≤ ‖y‖ ∧ ‖y‖ ≤ Real.exp L}
  have hA : ∀ L, IsCompact (A L) := fun L => (isCompact_closedBall (0 : Space 3)
    (Real.exp L)).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun y hy => mem_closedBall_zero_iff.2 hy.2
  have hA0 : ∀ L, A L ⊆ {0}ᶜ := fun L y hy => norm_pos_iff.1 ((Real.exp_pos _).trans_le hy.1)
  have hmemA : ∀ {L : ℝ} {y : Space 3}, y ≠ 0 → |f y| ≤ L → y ∈ A L := fun {L y} hy hL => by
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [abs_le] at hL
    exact ⟨(Real.exp_le_exp.2 hL.1).trans_eq (Real.exp_log h0),
      (Real.exp_log h0).ge.trans (Real.exp_le_exp.2 hL.2)⟩
  have hmem : ∀ {L : ℝ} {y : Space 3}, y ≠ 0 → |f y| < L → y ∈ shell 3 L := fun {L y} hy hL => by
    have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [abs_lt] at hL
    exact ⟨(Real.exp_lt_exp.2 hL.1).trans_eq (Real.exp_log h0),
      (Real.exp_log h0).ge.trans_lt (Real.exp_lt_exp.2 hL.2)⟩
  have hρc : ContinuousOn ρ {0}ᶜ := fun y hy =>
    (hρ.contMDiffAt y hy).continuousAt.continuousWithinAt
  -- the band and its width in the limit
  set band : Set (Space 3) := {y | y ≠ 0 ∧ f y ∈ Icc (ℓ - 1) (ℓ + 1)}
  have hbandA : band ⊆ A (|ℓ| + 1) := fun y hy => hmemA hy.1 (abs_le.2
    ⟨by linarith [hy.2.1, neg_abs_le ℓ], by linarith [hy.2.2, le_abs_self ℓ]⟩)
  obtain ⟨D₀, hD₀, hwidth⟩ : ∃ D₀, 1 ≤ D₀ ∧ ∀ y ∈ band, dist p (ρ y) ≤ D₀ := by
    obtain ⟨R, hR⟩ := ((hA (|ℓ| + 1)).image_of_continuousOn
      (hρc.mono (hA0 _))).isBounded.subset_closedBall p
    exact ⟨max 1 R, le_max_left _ _, fun y hy =>
      (mem_closedBall'.1 (hR (mem_image_of_mem ρ (hbandA hy)))).trans (le_max_right _ _)⟩
  -- large balls are covered by shells
  obtain ⟨n, hn⟩ : ∃ n : ℕ, closedBall p (16 * D₀) ⊆ ρ '' shell 3 n := by
    refine (isCompact_closedBall p (16 * D₀)).elim_directed_cover (fun n : ℕ => ρ '' shell 3 n)
      (fun n => isOpen_iff_mem_nhds.2 ?_) (fun q _ => ?_)
      (directed_of_isDirected_le fun a b hab => image_mono (shell_mono (Nat.cast_le.2 hab)))
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hρ.map_nhds (ne_zero_of_mem_shell hy)]
      exact image_mem_map ((isOpen_shell 3 n).mem_nhds hy)
    · obtain ⟨y, hy, rfl⟩ := hsurj.ge (mem_univ q)
      obtain ⟨n, hn⟩ := exists_nat_gt |f y|
      exact mem_iUnion.2 ⟨n, mem_image_of_mem ρ (hmem hy hn)⟩
  set N : ℝ := n + |ℓ| + 2
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  -- far points on both sides
  have hfar : ∀ s, |s| = N → ∃ y : Space 3, y ≠ 0 ∧ f y = s ∧ 16 * D₀ < dist p (ρ y) := by
    intro s hs
    have h0 : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀'
    set y : Space 3 := (Real.exp s / ‖z₀‖) • z₀
    have hy : ‖y‖ = Real.exp s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ h0.ne']
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ Real.exp_pos s)
    have hfy : f y = s := by simp only [f, hy, Real.log_exp]
    refine ⟨y, hy0, hfy, lt_of_not_ge fun hle => ?_⟩
    obtain ⟨w, hw, he⟩ := hn (mem_closedBall'.2 hle)
    obtain rfl := hinj (ne_zero_of_mem_shell hw) hy0 he
    obtain ⟨h1, h2⟩ := hw
    rw [hy, Real.exp_lt_exp] at h1 h2
    have h3 : |s| < n := abs_lt.2 ⟨h1, h2⟩
    linarith [abs_nonneg ℓ]
  obtain ⟨ya, hya0, hya, hyad⟩ := hfar (-N)
    (by rw [abs_neg, abs_of_nonneg (by positivity)])
  obtain ⟨yb, hyb0, hyb, hybd⟩ := hfar N (abs_of_nonneg (by positivity))
  have hne : ∀ y, 16 * D₀ < dist p (ρ y) → p ≠ ρ y := fun y hy he => by
    rw [← he, dist_self] at hy
    linarith
  set K := A (N + 1)
  have hK : IsCompact (ρ '' K) := (hA _).image_of_continuousOn (hρc.mono (hA0 _))
  refine ⟨2 * D₀, by linarith, ?_⟩
  filter_upwards [hF.base, hF.smooth _ hK, hF.injOn _ hK, hF.eventually_bijective_mfderiv hK,
    hF.eventually_dist_map_le hd hD p (D₀ + 1) (C := 2) (by norm_num),
    hF.eventually_le_dist_map hd hD p (ρ ya) (c := 1 / 2) (by norm_num) (by norm_num),
    hF.eventually_le_dist_map hd hD p (ρ yb) (c := 1 / 2) (by norm_num) (by norm_num)]
    with i hbase hsm hinjF hbij hup hloa hlob
  have : Nonempty (M i) := ⟨x i⟩
  -- the open embedding of a large shell
  obtain ⟨Φ, hΦs, hΦF, -⟩ := exists_openPartialHomeomorph_interior (n := 3) (f := F i ∘ ρ) (L := K)
    (fun a ha b hb hab => hinj (hA0 _ ha) (hA0 _ hb)
      (hinjF (mem_image_of_mem ρ ha) (mem_image_of_mem ρ hb) hab))
    (fun y hy => (hsm _ (mem_image_of_mem ρ hy)).comp y (hρ.contMDiffAt y (hA0 _ hy)))
    (fun y hy => by
      rw [mfderiv_comp y ((hsm _ (mem_image_of_mem ρ hy)).mdifferentiableAt (by simp))
        ((hρ.contMDiffAt y (hA0 _ hy)).mdifferentiableAt (by simp))]
      exact (hbij _ (mem_image_of_mem ρ hy)).comp (hρ.bijective_mfderiv (hA0 _ hy)))
  set U := shell 3 (N + 1)
  have hUK : U ⊆ interior K :=
    interior_maximal (fun y hy => ⟨hy.1.le, hy.2.le⟩) (isOpen_shell 3 _)
  set Ψ := Φ.restrOpen U (isOpen_shell 3 _)
  have hΨs : Ψ.source = U := by
    show Φ.source ∩ U = U
    rw [hΦs]
    exact inter_eq_right.2 hUK
  have hΨF : ∀ y, Ψ y = F i (ρ y) := fun y => congrFun hΦF y
  have hfc : ContinuousOn f Ψ.source := by
    rw [hΨs]
    exact continuous_norm.continuousOn.log fun y hy =>
      (norm_pos_iff.2 (ne_zero_of_mem_shell hy)).ne'
  have hinU : ∀ {y : Space 3}, y ≠ 0 → |f y| ≤ N → y ∈ Ψ.source := fun {y} hy hle => by
    rw [hΨs]
    exact hmem hy (hle.trans_lt (lt_add_one N))
  have hband : Ψ.source ∩ f ⁻¹' Icc (ℓ - 1) (ℓ + 1) = band := by
    ext y
    refine ⟨fun hy => ⟨ne_zero_of_mem_shell (hΨs ▸ hy.1), hy.2⟩, fun hy => ⟨hinU hy.1 ?_, hy.2⟩⟩
    exact abs_le.2 ⟨by linarith [hy.2.1, neg_abs_le ℓ], by linarith [hy.2.2, le_abs_self ℓ]⟩
  have hcpt : IsCompact band := by
    refine (hA (|ℓ| + 1)).of_isClosed_subset ?_ hbandA
    have hcl := (continuous_norm.continuousOn.log fun y (hy : y ∈ A (|ℓ| + 1)) =>
      (norm_pos_iff.2 (hA0 _ hy)).ne').preimage_isClosed_of_isClosed (hA _).isClosed
        (isClosed_Icc (a := ℓ - 1) (b := ℓ + 1))
    have heq : band = A (|ℓ| + 1) ∩ f ⁻¹' Icc (ℓ - 1) (ℓ + 1) :=
      Subset.antisymm (fun y hy => ⟨hbandA hy, hy.2⟩) fun y hy => ⟨hA0 _ hy.1, hy.2⟩
    rw [heq]
    exact hcl
  obtain ⟨A', B', hA', hB', hAB, hcov, ha', hb'⟩ := Ψ.exists_separation_of_band
    ⟨⟨z₀, hinU hz₀' (by linarith)⟩, hΨs ▸ isPreconnected_shell _⟩ hfc
    (show ℓ - 1 < ℓ + 1 by linarith) (hband ▸ hcpt)
  have hx : Ψ z₀ = x i := by rw [hΨF, hp, hbase]
  refine ⟨_, A', B', hA', hB', hAB, hcov, ⟨z₀, ?_, hx⟩, ?_, ⟨Ψ ya, ha' ⟨ya, ⟨hinU hya0 ?_, ?_⟩,
    rfl⟩, ?_⟩, Ψ yb, hb' ⟨yb, ⟨hinU hyb0 ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [hband]
    exact ⟨hz₀', by linarith, by linarith⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hband] at hy
    rw [hΨF, ← hbase]
    have h1 := hup (ρ y) ((hwidth y hy).trans_lt (lt_add_one D₀))
    linarith [hwidth y hy]
  · rw [hya, abs_neg, abs_of_nonneg (by positivity)]
  · show f ya < ℓ - 1
    linarith [neg_abs_le ℓ]
  · rw [hΨF, ← hbase]
    linarith [hloa.resolve_right (hne ya hyad)]
  · rw [hyb, abs_of_nonneg (by positivity)]
  · show ℓ + 1 < f yb
    linarith [le_abs_self ℓ]
  · rw [hΨF, ← hbase]
    linarith [hlob.resolve_right (hne yb hybd)]

end Riemannian.Surgery

end
