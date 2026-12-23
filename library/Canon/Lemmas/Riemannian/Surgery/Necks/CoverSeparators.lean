/-
Separators in the coverings of limits of necks.
-/
import Canon.Lemmas.Covering.BandSeparation
import Canon.Lemmas.Port.Topology.GaugeSlab
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Riemannian.Geometrisation.MetricCover
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric

/-!
# Separators in the coverings of limits of necks

Let pointed manifolds converge and let necks lie within `C / √Q` of the images of a point `q v`,
where `R ≤ C Q`.  One band of such a neck, carried back to the limit and lifted to a simply
connected covering `q`, separates it: at `v` there is a separating set of size `c / √R` with points
deep on both sides.  This is what bounds the curvature of a limit at earlier times.

* `Riemannian.Surgery.simplyConnectedSpace_shell`: shells are simply connected.
* `Riemannian.Surgery.exists_separators_of_frequently_isNeck`: the separators.

Route: no limit of the necks is taken; for one index the map to the approximant is nearly an
isometry on a large ball, the band lifts as shells are simply connected, and
`exists_separation_of_band` gives the two sides.
-/

open Bundle Set Filter Function Metric Topology
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u v w z

namespace Riemannian.Surgery

open Coord (Space)

/-- The shells of dimension three are simply connected. -/
theorem simplyConnectedSpace_shell {L : ℝ} (hL : 0 < L) :
    SimplyConnectedSpace (shell 3 L) := by
  have : SimplyConnectedSpace (sphere (0 : Space 3) 1) :=
    Port.simplyConnectedSpace_sphere (by simp)
  have : ContractibleSpace (Ioo (-L) L) :=
    (convex_Ioo _ _).contractibleSpace ⟨0, by linarith, hL⟩
  have : SimplyConnectedSpace (sphere (0 : Space 3) 1 × Ioo (-L) L) :=
    Port.simplyConnectedSpace_prod
  let e : shell 3 L ≃ₜ sphere (0 : Space 3) 1 × Ioo (-L) L :=
    { toFun := fun x => (⟨‖x.1‖⁻¹ • x.1, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne_zero_of_mem_shell x.2))])⟩,
        ⟨Real.log ‖x.1‖, abs_lt.1 (abs_log_lt_of_mem_shell x.2)⟩)
      invFun := fun p => ⟨Real.exp p.2.1 • p.1.1, by
        have h1 : ‖Real.exp p.2.1 • p.1.1‖ = Real.exp p.2.1 := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        exact ⟨by rw [h1]; exact Real.exp_lt_exp.2 p.2.2.1,
          by rw [h1]; exact Real.exp_lt_exp.2 p.2.2.2⟩⟩
      left_inv := fun x => Subtype.ext (by
        show Real.exp (Real.log ‖x.1‖) • ‖x.1‖⁻¹ • x.1 = x.1
        rw [Real.exp_log (norm_pos_iff.2 (ne_zero_of_mem_shell x.2)), smul_inv_smul₀
          (norm_ne_zero_iff.2 (ne_zero_of_mem_shell x.2))])
      right_inv := fun p => by
        have h1 : ‖Real.exp p.2.1 • p.1.1‖ = Real.exp p.2.1 := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show ‖Real.exp p.2.1 • p.1.1‖⁻¹ • Real.exp p.2.1 • p.1.1 = p.1.1
          rw [h1, inv_smul_smul₀ (Real.exp_pos _).ne']
        · show Real.log ‖Real.exp p.2.1 • p.1.1‖ = p.2.1
          rw [h1, Real.log_exp]
      continuous_toFun := by
        have hne : ∀ x : shell 3 L, ‖(x : Space 3)‖ ≠ 0 := fun x =>
          norm_ne_zero_iff.2 (ne_zero_of_mem_shell x.2)
        fun_prop (disch := exact hne)
      continuous_invFun := by fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **Separators from necks along a limit.** Necks of quality at most `ε₀` within `C / √Q` of the
images of `q v`, with `R ≤ C Q` there, give at `v` a separating set in the simply connected
covering, of size `c / √R` and with points deeper than twice its width on both sides. -/
theorem exists_separators_of_frequently_isNeck :
    ∃ ε₀ > (0 : ℝ), ∀ C ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ {ι : Type v} {l : Filter ι} {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)} {x : ∀ i, M i}
      {H : Type w} [MetricSpace H] [ProperSpace H] [ChartedSpace (Space 3) H]
      [IsManifold (𝓡 3) ∞ H]
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {p : H} {F : ∀ i, H → M i}, IsPointedLimit l g x h p F →
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) →
      ∀ {Y : Type z} [TopologicalSpace Y] [T2Space Y] [SimplyConnectedSpace Y]
        [ChartedSpace (Space 3) Y] [IsManifold (𝓡 3) ∞ Y]
        {hY : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : Y => TangentSpace (𝓡 3) x)}
        {q : Y → H}, IsPullbackMetric h hY q → IsCoveringMap q → ∀ {ε : ℝ}, ε ≤ ε₀ → ∀ (y : Y),
        0 < Global.scal h (q y) →
        (∃ᶠ i in l, ∃ (Q : ℝ) (φ : Space 3 → M i) (a : Space 3), IsNeck (g i) ε Q φ ∧ ‖a‖ = 1 ∧
          φ a ∈ Riemannian.ball (g i) (F i (q y)) (C / √Q) ∧
          Global.scal (g i) (F i (q y)) ≤ C * Q) →
        ∃ (S A B : Set Y) (δ : ℝ), IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧
          δ ≤ c / √(Global.scal h (q y)) ∧
          (∀ s ∈ S, ∀ s' ∈ S, s' ∈ Riemannian.ball hY s δ) ∧
          (∃ s ∈ S, y ∈ Riemannian.ball hY s (c / √(Global.scal h (q y)))) ∧
          (∃ a ∈ A, ∀ s ∈ S, a ∉ Riemannian.ball hY s (2 * δ)) ∧
          ∃ b ∈ B, ∀ s ∈ S, b ∉ Riemannian.ball hY s (2 * δ) := by
  refine ⟨1 / 1000, by norm_num, fun C hC => ⟨(2 * C + 45) * √(2 * C), by positivity, ?_⟩⟩
  intro ι l M _ _ _ _ g x H _ _ _ _ h p F hF hd Y _ _ _ _ _ hY q hq hqc ε hε y hR hfreq
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Y => TangentSpace (𝓡 3) x) := ⟨hY.toRiemannianMetric⟩
  let _ : ∀ i, RiemannianBundle (fun x : M i => TangentSpace (𝓡 3) x) := fun i =>
    ⟨(g i).toRiemannianMetric⟩
  set R := Global.scal h (q y)
  set Λ := √(2 * C / R)
  have hΛ : 0 < Λ := Real.sqrt_pos.2 (by positivity)
  set ρ := 4 * (C + 1100) * Λ
  have hρ : 0 < ρ := by positivity
  -- one index at which the map is nearly an isometry on a large ball
  obtain ⟨O, hO, hKO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_closedBall (q y) ρ)
  obtain ⟨i, ⟨Q, φ, a, hφ, ha, haball, hscalQ⟩, ⟨Φ, hΦs, hΦF, hΦ⟩, hform, hscal⟩ :=
    (hfreq.and_eventually (hev.and
      ((hF.eventually_abs_comapForm_sub_le hOc (show (0 : ℝ) < 1 / 2 by norm_num)).and
        (hF.eventually_abs_scal_sub_lt (isCompact_singleton (x := q y)) (half_pos hR))))).exists
  have hQ : 0 < Q := hφ.scale_pos
  have hε0 : 0 < ε := hφ.quality_pos
  have hε1 : ε ≤ 1 := hε.trans (by norm_num)
  have hεi : 1000 ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε0).2 (hε.trans (by norm_num))
  set w := 1 / √Q with hw_def
  have hw : 0 < w := by positivity
  have hdivw : ∀ r : ℝ, r / √Q = r * w := fun r => by rw [hw_def, mul_one_div]
  have hQR : R ≤ 2 * C * Q := by
    have := (abs_lt.1 (hscal _ rfl)).1
    linarith
  have hwR : w ≤ √(2 * C) / √R := by
    rw [hw_def, div_le_div_iff₀ (Real.sqrt_pos.2 hQ) (Real.sqrt_pos.2 hR), one_mul,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hQR
  have hwΛ : w ≤ Λ := hwR.trans_eq (Real.sqrt_div' _ hR.le).symm
  have hle : ∀ u ∈ Φ.source, ∀ v,
      comapForm (Φ : H → M i) (g i) u v v ≤ 2 ^ 2 * h.inner u v v ∧
      (1 / 2 : ℝ) ^ 2 * h.inner u v v ≤ comapForm (Φ : H → M i) (g i) u v v := fun u hu v => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hform u (subset_closure (hΦs ▸ hu)) v)
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have := h.pos u v hv
    rw [hΦF]
    constructor <;> linarith
  have hball : closedBall (q y) ρ ⊆ Φ.source := hΦs ▸ hKO
  -- distances below are read back in the limit, those in the limit below
  have hback : ∀ (b : H) (r : ℝ), dist (q y) b + r ≤ ρ → ∀ m : M i,
      Manifold.riemannianEDist (𝓡 3) (Φ b) m < ENNReal.ofReal (r / 2) →
      ∃ u, dist b u < r ∧ u ∈ Φ.source ∧ Φ u = m := by
    intro b r hbr m hm
    obtain ⟨u, hu, hum⟩ := exists_preimage_of_riemannianEDist_lt (g := h) (h := g i) (Φ := Φ)
      (p := b) (R := ENNReal.ofReal r) (K := closedBall (q y) ρ) hΦ one_half_pos
      (fun u hu v => (hle u hu v).2) (isCompact_closedBall _ _) hball
      (fun u hu => by
        rw [hd, ENNReal.ofReal_lt_ofReal_iff'] at hu
        exact mem_closedBall'.2 ((dist_triangle _ b u).trans (by linarith [hu.1])))
      (hm.trans_eq (by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring))
    rw [hd, ENNReal.ofReal_lt_ofReal_iff'] at hu
    exact ⟨u, hu.1, hball (mem_closedBall'.2 ((dist_triangle _ b u).trans (by linarith [hu.1]))),
      hum⟩
  have hfwd : ∀ (b u : H) (r : ℝ), dist (q y) b + r ≤ ρ → dist b u < r →
      Manifold.riemannianEDist (𝓡 3) (Φ b) (Φ u) ≤ ENNReal.ofReal (2 * dist b u) := by
    intro b u r hbr hbu
    have h1 := riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) (p := b) (q := u)
      (R := ENNReal.ofReal r) hΦ zero_le_two (fun u hu v => (hle u hu v).1)
      (fun u hu => by
        rw [hd, ENNReal.ofReal_lt_ofReal_iff'] at hu
        exact hball (mem_closedBall'.2 ((dist_triangle _ b u).trans (by linarith [hu.1]))))
      (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hbu)).2 hbu)
    rwa [hd, ← ENNReal.ofReal_mul zero_le_two] at h1
  -- the neck around its middle point `a` and that point in the limit
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
  have hla : Real.log ‖a‖ = 0 := by rw [ha, Real.log_one]
  have haball' : Manifold.riemannianEDist (𝓡 3) (Φ (q y)) (φ a) < ENNReal.ofReal (C * w) := by
    rw [hΦF]
    exact hdivw C ▸ haball
  have hCw : C * w ≤ C * Λ := mul_le_mul_of_nonneg_left hwΛ (by linarith)
  obtain ⟨χa, hχa, hχas, hχaF⟩ := hback (q y) (2 * C * w)
    (by rw [dist_self, zero_add]; simp only [ρ]; nlinarith) (φ a)
    (by rwa [show 2 * C * w / 2 = C * w by ring])
  have hroom : ∀ r : ℝ, r ≤ 2100 → dist (q y) χa + r * w ≤ ρ := fun r hr => by
    have := mul_le_mul_of_nonneg_left hwΛ (show (0 : ℝ) ≤ 2100 by norm_num)
    simp only [ρ]
    nlinarith [hχa]
  -- points of the shell of width `500`, seen in the limit
  have hsub : shell 3 (500 : ℝ) ⊆ shell 3 ε⁻¹ := shell_mono (by linarith)
  have hlog : ∀ b ∈ shell 3 (500 : ℝ), |Real.log ‖b‖| + 1 < ε⁻¹ := fun b hb => by
    linarith [abs_log_lt_of_mem_shell hb]
  have hnear : ∀ b ∈ shell 3 (500 : ℝ), ∀ r : ℝ, r ≤ 2100 → 4 * |Real.log ‖b‖| + 16 < r →
      ∃ u, dist χa u < r * w ∧ u ∈ Φ.source ∧ Φ u = φ b := by
    intro b hb r hr hbr
    refine hback χa (r * w) (hroom r hr) (φ b) ?_
    rw [hχaF]
    refine (hφ.riemannianEDist_le_abs_log_add hε1 ha0 (ne_zero_of_mem_shell hb)
      (by rw [hla, abs_zero]; linarith) (hlog b hb)).trans_lt ?_
    rw [hla, sub_zero, hdivw]
    exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith [abs_nonneg (Real.log ‖b‖)])).2
      (by nlinarith)
  set χ : shell 3 (500 : ℝ) → H := fun b => Φ.symm (φ b)
  have htgt : ∀ b : shell 3 (500 : ℝ), φ b ∈ Φ.target := fun b => by
    obtain ⟨u, -, hu, huF⟩ := hnear b b.2 2100 le_rfl
      (by linarith [abs_log_lt_of_mem_shell b.2])
    exact huF ▸ Φ.map_source hu
  have hχu : ∀ (b : shell 3 (500 : ℝ)) {u : H}, u ∈ Φ.source → Φ u = φ b → χ b = u :=
    fun b u hu huF => by simp only [χ]; rw [← huF, Φ.left_inv hu]
  -- `χ` is an open embedding
  have hχ : IsLocalHomeomorph χ := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun b =>
      ⟨univ, univ_mem, ?_⟩
    have hc : ContinuousOn φ (shell 3 (500 : ℝ)) := hφ.contMDiffOn.continuousOn.mono hsub
    have h1 : IsOpenEmbedding ((shell 3 (500 : ℝ)).domRestrict φ) := by
      refine .of_continuous_injective_isOpenMap hc.domRestrict
        (fun s t hst => Subtype.ext (hφ.injOn (hsub s.2) (hsub t.2) hst))
        (isOpenMap_iff_nhds_le.2 fun s => ?_)
      rw [show (shell 3 (500 : ℝ)).domRestrict φ = φ ∘ Subtype.val from rfl, ← Filter.map_map,
        (isOpen_shell 3 _).isOpenEmbedding_subtypeVal.map_nhds_eq s,
        hφ.map_nhds (by linarith) (hsub s.2)]
      exact le_rfl
    have h2 : IsOpenEmbedding χ := by
      refine .of_continuous_injective_isOpenMap
        (Φ.continuousOn_symm.comp_continuous hc.domRestrict htgt)
        (fun s t hst => h1.injective (Φ.symm.injOn (htgt s) (htgt t) hst))
        fun U hU => ?_
      rw [show χ '' U = Φ.symm '' ((shell 3 (500 : ℝ)).domRestrict φ '' U) from
        (image_image _ _ _).symm]
      exact Φ.symm.isOpen_image_of_subset_source (h1.isOpenMap U hU)
        (image_subset_iff.2 fun s _ => htgt s)
    exact h2.comp (Homeomorph.Set.univ _).isOpenEmbedding
  -- the lift through a point near `y`
  have : SimplyConnectedSpace (shell 3 (500 : ℝ)) := simplyConnectedSpace_shell (by norm_num)
  have : LocallyPathConnectedSpace (shell 3 (500 : ℝ)) :=
    (isOpen_shell 3 _).locallyPathConnectedSpace
  set a' : shell 3 (500 : ℝ) := ⟨a, mem_shell_of_norm_eq_one (by norm_num) ha⟩
  have hχa' : χ a' = χa := hχu a' hχas hχaF
  obtain ⟨y', hy'q, hy'⟩ := hq.exists_lift_riemannianEDist_lt hqc
    (r := ENNReal.ofReal (2 * C * w)) (a := y) (y := χa)
    (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hχa)).2 hχa)
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (Space 3) Y
  obtain ⟨ℓ, ⟨hℓa, hℓ⟩, -⟩ := hqc.existsUnique_continuousMap_lifts
    ⟨χ, hχ.continuous⟩ a' y' (by simp [hy'q, hχa'])
  have hℓq : ∀ b, q (ℓ b) = χ b := fun b => congrFun hℓ b
  have hℓh : IsLocalHomeomorph ℓ :=
    IsLocalHomeomorph.of_comp (g := q) (by rw [hℓ]; exact hχ) hqc.isLocalHomeomorph ℓ.continuous
  have hℓi : Injective ℓ := fun s t hst => by
    have h1 : χ s = χ t := by rw [← hℓq, ← hℓq, hst]
    exact Subtype.ext (hφ.injOn (hsub s.2) (hsub t.2) (Φ.symm.injOn (htgt s) (htgt t) h1))
  have : Nonempty (shell 3 (500 : ℝ)) := ⟨a'⟩
  set Ψ := (hℓh.isOpenEmbedding_of_injective hℓi).toOpenPartialHomeomorph
  have hΨs : Ψ.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hΨ : ∀ b, Ψ b = ℓ b := fun b =>
    congrFun (IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _) b
  -- the band and the two sides
  set f : shell 3 (500 : ℝ) → ℝ := fun b => Real.log ‖(b : Space 3)‖
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun b => ?_
    exact ((continuous_norm.comp continuous_subtype_val).continuousAt).log
      (norm_ne_zero_iff.2 (ne_zero_of_mem_shell b.2))
  have hband : IsCompact (f ⁻¹' Icc (-1) 1) := by
    rw [Subtype.isCompact_iff]
    have hA : IsCompact {b : Space 3 | Real.exp (-1) ≤ ‖b‖ ∧ ‖b‖ ≤ Real.exp 1} :=
      (isCompact_closedBall (0 : Space 3) (Real.exp 1)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun b hb => mem_closedBall_zero_iff.2 hb.2
    convert hA using 1
    ext b
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      have hs : 0 < ‖(s : Space 3)‖ := norm_pos_iff.2 (ne_zero_of_mem_shell s.2)
      exact ⟨(Real.le_log_iff_exp_le hs).1 h1, (Real.log_le_iff_le_exp hs).1 h2⟩
    · rintro ⟨h1, h2⟩
      have hb : 0 < ‖b‖ := (Real.exp_pos _).trans_le h1
      have h3 : -1 ≤ Real.log ‖b‖ := (Real.le_log_iff_exp_le hb).2 h1
      have h4 : Real.log ‖b‖ ≤ 1 := (Real.log_le_iff_le_exp hb).2 h2
      exact ⟨⟨b, mem_shell_of_abs_log_lt (norm_pos_iff.1 hb)
        ((abs_le.2 ⟨h3, h4⟩).trans_lt (by norm_num))⟩, ⟨h3, h4⟩, rfl⟩
  obtain ⟨A, B, hA, hB, hAB, hcov, hlow, hhigh⟩ := Ψ.exists_separation_of_band
    (by rw [hΨs]; exact isConnected_univ) hf.continuousOn (show (-1 : ℝ) < 1 by norm_num)
    (by rw [hΨs, univ_inter]; exact hband)
  -- the band is short: short paths from `χa` lift with it
  have hS : ∀ b : shell 3 (500 : ℝ), |f b| ≤ 1 →
      Manifold.riemannianEDist (𝓡 3) y' (ℓ b) < ENNReal.ofReal (22 * w) := by
    intro b hb
    obtain ⟨u, hu, hus, huF⟩ := hnear b b.2 22 (by norm_num) (by simp only [f] at hb; linarith)
    have hlt : Manifold.riemannianEDist (𝓡 3) χa u < ENNReal.ofReal (22 * w) := by
      rw [hd]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hu
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
    obtain ⟨Γ, hΓ0, hΓ, heq, hlenΓ⟩ := hq.exists_lift_path hqc hγ (hy'q.trans hγ0.symm)
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range χ := by
      intro t ht
      have hdt : dist χa (γ t) < 22 * w := by
        have h1 := (Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2))
          hγ0 rfl ht.1).trans_lt ((Manifold.pathELength_mono le_rfl ht.2).trans_lt hlen)
        rw [hd] at h1
        exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
      have h2 := hfwd χa (γ t) (22 * w) (hroom 22 (by norm_num)) hdt
      rw [hχaF] at h2
      obtain ⟨s, hs, hsF, hsl⟩ := hφ.exists_abs_log_le_of_mem_ball hε1 ha0 (L := 45)
        (z := Φ (γ t)) (by rw [hla, abs_zero]; linarith)
        (h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (by rw [hdivw]; linarith)))
      rw [hla, sub_zero] at hsl
      refine ⟨⟨s, mem_shell_of_abs_log_lt (ne_zero_of_mem_shell hs) (by linarith)⟩,
        hχu _ ?_ hsF.symm⟩
      exact hball (mem_closedBall'.2 ((dist_triangle _ χa _).trans
        (by linarith [hroom 22 (by norm_num)])))
    set T := Icc (0 : ℝ) 1
    have hχe : IsOpenEmbedding χ := hχ.isOpenEmbedding_of_injective fun s t hst => Subtype.ext
      (hφ.injOn (hsub s.2) (hsub t.2) (Φ.symm.injOn (htgt s) (htgt t) hst))
    choose σ hσ using hin
    let σ' : T → shell 3 (500 : ℝ) := fun t => σ t t.2
    have hσc : Continuous σ' := hχe.isEmbedding.continuous_iff.2 (by
      refine (hγ.continuousOn.domRestrict).congr fun t => (hσ t t.2).symm)
    have h01 : (0 : ℝ) ∈ T := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ T := right_mem_Icc.2 zero_le_one
    have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
    have hσ0 : σ' ⟨0, h01⟩ = a' :=
      hχe.injective ((hσ 0 h01).trans (hγ0.trans hχa'.symm))
    have hlift : ℓ ∘ σ' = fun t : T => Γ t := hqc.eq_of_comp_eq (ℓ.continuous.comp hσc)
      hΓ.continuousOn.domRestrict (funext fun t => ((hℓq _).trans (hσ t t.2)).trans (heq t.2).symm)
      ⟨0, h01⟩ (by rw [comp_apply, hσ0, hℓa, hΓ0])
    have hσ1 : σ' ⟨1, h11⟩ = b := hχe.injective ((hσ 1 h11).trans (hγ1.trans (hχu b hus huF).symm))
    have hend : Γ 1 = ℓ b := by
      rw [← congrFun hlift ⟨1, h11⟩, comp_apply, hσ1]
    exact (Manifold.riemannianEDist_le_pathELength hΓ hΓ0 hend zero_le_one).trans_lt
      (hlenΓ ▸ hlen)
  -- deep points
  have hdeep : ∀ b : shell 3 (500 : ℝ), 300 ≤ |f b| →
      ∀ s : shell 3 (500 : ℝ), |f s| ≤ 1 → ℓ b ∉ Riemannian.ball hY (ℓ s) (90 * w) := by
    intro b hb s hs hmem
    have h1 : Manifold.riemannianEDist (𝓡 3) y' (ℓ b) < ENNReal.ofReal (112 * w) := by
      refine (Manifold.riemannianEDist_triangle (y := ℓ s)).trans_lt ?_
      rw [show (112 : ℝ) * w = 22 * w + 90 * w by ring, ENNReal.ofReal_add (by positivity)
        (by positivity)]
      exact ENNReal.add_lt_add (hS s hs) hmem
    have h2 := (hq.riemannianEDist_map_le y' (ℓ b)).trans_lt h1
    rw [hy'q, hℓq, hd, ENNReal.ofReal_lt_ofReal_iff'] at h2
    have h3 := hfwd χa (χ b) (112 * w) (hroom 112 (by norm_num)) h2.1
    rw [hχaF, show Φ (χ b) = φ b from Φ.right_inv (htgt b)] at h3
    obtain ⟨s', hs', hs'F, hs'l⟩ := hφ.exists_abs_log_le_of_mem_ball hε1 ha0 (L := 230)
      (z := φ b) (by rw [hla, abs_zero]; linarith)
      (h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (by rw [hdivw]; linarith [h2.1])))
    rw [hla, sub_zero, hφ.injOn hs' (hsub b.2) hs'F] at hs'l
    simp only [f] at hb
    linarith
  have hpt : ∀ k : ℝ, |k| < 500 → ∃ b : shell 3 (500 : ℝ), f b = k := fun k hk => by
    have h1 : ‖Real.exp k • a‖ = Real.exp k := by
      rw [norm_smul, ha, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact ⟨⟨Real.exp k • a, mem_shell_of_abs_log_lt (smul_ne_zero (Real.exp_pos _).ne' ha0)
      (by rwa [h1, Real.log_exp])⟩, by simp only [f, h1, Real.log_exp]⟩
  obtain ⟨bA, hbA⟩ := hpt (-300) (by norm_num)
  obtain ⟨bB, hbB⟩ := hpt 300 (by norm_num)
  have hmemS : ∀ s ∈ Ψ '' (Ψ.source ∩ f ⁻¹' Icc (-1) 1), ∃ b, |f b| ≤ 1 ∧ ℓ b = s := by
    rintro _ ⟨b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, abs_le.2 hb, (hΨ b).symm⟩
  have hcw : ∀ K : ℝ, 0 ≤ K → K ≤ 2 * C + 45 → K * w ≤ (2 * C + 45) * √(2 * C) / √R :=
    fun K hK hKc => by
      rw [mul_div_assoc]
      exact mul_le_mul hKc hwR hw.le (by linarith)
  refine ⟨_, A, B, 45 * w, hA, hB, hAB, hcov, hcw 45 (by norm_num) (by linarith), ?_, ?_, ?_, ?_⟩
  · intro s hs s' hs'
    obtain ⟨b, hb, rfl⟩ := hmemS s hs
    obtain ⟨b', hb', rfl⟩ := hmemS s' hs'
    refine Manifold.riemannianEDist_triangle.trans_lt (lt_of_lt_of_le (ENNReal.add_lt_add
      (by rw [Manifold.riemannianEDist_comm]; exact hS b hb) (hS b' hb')) ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨Ψ a', mem_image_of_mem Ψ ⟨hΨs ▸ mem_univ _, ?_⟩, ?_⟩
    · show Real.log ‖a‖ ∈ Icc (-1 : ℝ) 1
      rw [hla]
      norm_num
    · rw [hΨ, hℓa]
      show Manifold.riemannianEDist (𝓡 3) y' y < _
      rw [Manifold.riemannianEDist_comm]
      exact hy'.trans_le (ENNReal.ofReal_le_ofReal (hcw (2 * C) (by linarith) (by linarith)))
  · refine ⟨Ψ bA, hlow (mem_image_of_mem Ψ ⟨hΨs ▸ mem_univ _, ?_⟩), fun s hs => ?_⟩
    · show f bA < -1
      linarith
    · obtain ⟨b, hb, rfl⟩ := hmemS s hs
      rw [hΨ, show 2 * (45 * w) = 90 * w by ring]
      exact hdeep bA (by rw [hbA]; norm_num) b hb
  · refine ⟨Ψ bB, hhigh (mem_image_of_mem Ψ ⟨hΨs ▸ mem_univ _, ?_⟩), fun s hs => ?_⟩
    · show 1 < f bB
      linarith
    · obtain ⟨b, hb, rfl⟩ := hmemS s hs
      rw [hΨ, show 2 * (45 * w) = 90 * w by ring]
      exact hdeep bB (by rw [hbB]; norm_num) b hb

end Riemannian.Surgery

end
