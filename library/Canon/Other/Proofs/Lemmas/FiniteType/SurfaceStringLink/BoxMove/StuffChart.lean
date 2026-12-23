import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LevelDiffeomorph
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.RayArrange
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.StuffGraphs

/-!
# Arcs in tubes round obstacles made straight

In a chart, the arcs of a tangle in narrow tubes round the slots of the obstacles become, near a
regular height and after a level-preserving change of the chart inside the tubes, vertical
segments over points to the right of the obstacles.

## Main results

* `Canon.SlabTangle.exists_straight_stuff`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology
open Real (smoothTransition)

namespace Canon.SlabTangle

open PlaneMotion (point shadow slotPoint)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h m : ℕ}

/-- A smooth change of the height that is the identity near `c` and lands in an interval about
it, together with the homotopy to the constant height. -/
private theorem exists_heightCutOff (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, τ x ∈ Ioo (c - 3 * η) (c + 3 * η)) ∧
      (∀ z, τ (0, z) = c) ∧ (∀ s z, z ∉ Ioo (c - 2 * η) (c + 2 * η) → τ (s, z) = c) ∧
      ∀ z ∈ Icc (c - η) (c + η), τ (1, z) = z := by
  set χ : ℝ → ℝ := fun z =>
    smoothTransition ((z - (c - 2 * η)) / η) * smoothTransition ((c + 2 * η - z) / η) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have h0 : ∀ z, z ∉ Ioo (c - 2 * η) (c + 2 * η) → χ z = 0 := fun z hz => by
    rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
    · simp [χ, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hη.le)]
    · simp [χ, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hη.le)]
  have h1 : ∀ z, |χ z| ≤ 1 := fun z => by
    rw [hχ, abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
    exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)
  refine ⟨fun x => c + smoothTransition x.1 * (χ x.2 * (x.2 - c)),
    contDiff_const.add ((smoothTransition.contDiff.comp contDiff_fst).mul
      ((hχs.comp contDiff_snd).mul (contDiff_snd.sub contDiff_const))), fun x => ?_,
    fun z => by simp [smoothTransition.zero_of_nonpos le_rfl],
    fun s z hz => by simp [h0 z hz], fun z hz => ?_⟩
  · have hb : |χ x.2 * (x.2 - c)| ≤ 2 * η := by
      by_cases hz : x.2 ∈ Ioo (c - 2 * η) (c + 2 * η)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h1 _)).trans
          (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      · simp [h0 _ hz, hη.le]
    have hs : |smoothTransition x.1 * (χ x.2 * (x.2 - c))| ≤ 2 * η := by
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans hb
    constructor <;> linarith [abs_le.1 hs]
  · have e1 : (1 : ℝ) ≤ (z - (c - 2 * η)) / η := (one_le_div hη).2 (by linarith [hz.1])
    have e2 : (1 : ℝ) ≤ (c + 2 * η - z) / η := (one_le_div hη).2 (by linarith [hz.2])
    simp [χ, smoothTransition.one_of_one_le e1, smoothTransition.one_of_one_le e2,
      smoothTransition.one]

/-- In narrow tubes round the obstacles, near some height, a tangle becomes vertical segments over
points to the right of the obstacles after a level-preserving change of the chart in the tubes. -/
theorem exists_straight_stuff (γ : SlabTangle n h) {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (obst : Finset (Fin m)) {r : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 1 / 2) {a b : ℝ} (hab : a < b) (h0a : 0 ≤ a) (hb1 : b ≤ 1)
    (hslab : ∀ p ∈ obst, ∀ v, ‖v - slotPoint p‖ ≤ r → ∀ z ∈ Icc a b,
      e (point v z) 2 ∈ Ioo (0 : ℝ) 1)
    (hcentre : ∀ p ∈ obst, ∀ z ∈ Icc a b, e (point (slotPoint p) z) ∉ γ.image)
    (hedge : ∀ p ∈ obst, ∀ v, ‖v - slotPoint p‖ = r → ∀ z ∈ Icc a b,
      e (point v z) ∉ γ.image) :
    ∃ z₀ η, 0 < η ∧ Icc (z₀ - η) (z₀ + η) ⊆ Ioo a b ∧
      ∃ (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (S : Finset ℂ), (∀ y, Φ y 2 = y 2) ∧
        (∀ y, (∀ p ∈ obst, shadow y = slotPoint p ∨ r ≤ ‖shadow y - slotPoint p‖) → Φ y = y) ∧
        (∀ s ∈ S, ∃ p ∈ obst, ∃ ρ ∈ Ioo 0 r, s = slotPoint p + (ρ : ℝ)) ∧
        ∀ v z, z ∈ Icc (z₀ - η) (z₀ + η) → (∃ p ∈ obst, ‖v - slotPoint p‖ < r) →
          (e (Φ (point v z)) ∈ γ.image ↔ v ∈ S) := by
  classical
  let c : obst → ℂ := fun p => slotPoint (p : Fin m)
  have hsep : ∀ i j : obst, i ≠ j → 2 * r ≤ ‖c i - c j‖ := fun i j hij => by
    have hne : ((i : Fin m) : ℕ) ≠ ((j : Fin m) : ℕ) := fun e => hij (Subtype.ext (Fin.ext e))
    have hd : (1 : ℝ) ≤ |((i : Fin m) : ℕ) - (((j : Fin m) : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : (((i : Fin m) : ℕ) : ℝ) + 1 ≤ ((j : Fin m) : ℕ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (((j : Fin m) : ℕ) : ℝ) + 1 ≤ ((i : Fin m) : ℕ) := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]
        linarith
    have h2 := Complex.abs_re_le_norm (c i - c j)
    simp [c, slotPoint] at h2 ⊢
    linarith
  -- the closed tubes, and in them the part of the plane that the tangle reaches
  let T : Set ℂ := ⋃ p : obst, closedBall (c p) r
  have hT : IsCompact T := isCompact_iUnion fun p => isCompact_closedBall _ _
  let U : Set ℂ := (⋃ p : obst, ball (c p) r) \ range c
  have hU : IsOpen U := (isOpen_iUnion fun p => isOpen_ball).sdiff (finite_range c).isClosed
  have hγ : IsCompact γ.image :=
    isCompact_iUnion fun i => isCompact_Icc.image (γ.smooth i).continuous
  let C : Set ℂ :=
    Prod.fst '' ((T ×ˢ Icc a b) ∩ (fun q : ℂ × ℝ => e (point q.1 q.2)) ⁻¹' γ.image)
  have hC : IsCompact C := ((hT.prod isCompact_Icc).inter_right (hγ.isClosed.preimage
    (he.1.continuous.comp PlaneMotion.contDiff_point.continuous))).image continuous_fst
  have hCU : C ⊆ U := by
    rintro v ⟨⟨v, z⟩, ⟨⟨hv, hz⟩, hm⟩, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hv
    rw [mem_closedBall, dist_eq_norm] at hp
    refine ⟨mem_iUnion.2 ⟨p, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_ne hp fun e' => hedge p p.2 v e' z hz hm
    · rintro ⟨q, rfl⟩
      exact hcentre q q.2 z hz hm
  have hCT : C ⊆ T := by
    rintro v ⟨⟨v, z⟩, ⟨⟨hv, -⟩, -⟩, rfl⟩
    exact hv
  obtain ⟨z₀, hz₀, η', hη', W, g, hg, hginj, hgim, hgall⟩ :=
    γ.exists_graphs_near_level he hC hab fun v hv z hz => by
      obtain ⟨p, hp⟩ := mem_iUnion.1 (hCT hv)
      exact hslab p p.2 v (by rwa [mem_closedBall, dist_eq_norm] at hp) z (Ioo_subset_Icc_self hz)
  -- a window in which the graphs stay in the punctured tubes
  obtain ⟨η, hη, hηab, hηwin, hgU⟩ : ∃ η > (0 : ℝ),
      Icc (z₀ - 3 * η) (z₀ + 3 * η) ⊆ Ioo a b ∧
      Icc (z₀ - 3 * η) (z₀ + 3 * η) ⊆ Ioo (z₀ - η') (z₀ + η') ∧
      ∀ w ∈ W, ∀ z ∈ Icc (z₀ - 3 * η) (z₀ + 3 * η), g w z ∈ U := by
    have hwin : Ioo (z₀ - η') (z₀ + η') ∈ 𝓝 z₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hev : ∀ᶠ z in 𝓝 z₀, z ∈ Ioo a b ∧ z ∈ Ioo (z₀ - η') (z₀ + η') ∧
        ∀ w ∈ W, g w z ∈ U := by
      refine Eventually.and (Ioo_mem_nhds hz₀.1 hz₀.2) (Eventually.and hwin
        ((Finset.eventually_all W).2 fun w hw => ?_))
      obtain ⟨hwC, hw0, hws⟩ := hg w hw
      exact (hws.contDiffAt hwin).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hw0.symm ▸ hCU hwC))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hd : ∀ z ∈ Icc (z₀ - 3 * (η / 4)) (z₀ + 3 * (η / 4)), dist z z₀ < η := fun z hz => by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    exact ⟨η / 4, by linarith, fun z hz => (hball (hd z hz)).1,
      fun z hz => (hball (hd z hz)).2.1, fun w hw z hz => (hball (hd z hz)).2.2 w hw⟩
  obtain ⟨τ, hτs, hτmem, hτ0, hτout, hτ1⟩ := exists_heightCutOff z₀ hη
  have hτwin : ∀ x, τ x ∈ Icc (z₀ - 3 * η) (z₀ + 3 * η) := fun x => Ioo_subset_Icc_self (hτmem x)
  let C' : Set ℂ := ⋃ w ∈ W, g w '' Icc (z₀ - 3 * η) (z₀ + 3 * η)
  have hC' : IsCompact C' := W.finite_toSet.isCompact_biUnion fun w hw =>
    isCompact_Icc.image_of_continuousOn ((hg w hw).2.2.continuousOn.mono hηwin)
  have hC'U : C' ⊆ U := iUnion₂_subset fun w hw => image_subset_iff.2 fun z hz => hgU w hw z hz
  have hWC' : ↑W ⊆ C' := fun w hw => mem_iUnion₂.2 ⟨w, hw, z₀,
    ⟨by linarith, by linarith⟩, (hg w hw).2.1⟩
  -- the graphs are brought to vertical segments
  have hgs : ∀ w ∈ W, ContDiff ℝ ∞ fun x : ℝ × ℝ => g w (τ x) := fun w hw =>
    (hg w hw).2.2.comp_contDiff hτs fun x => hηwin (hτwin x)
  have hhom : PlaneMotion.Homotopic C' ↑W (fun w _ => w) fun w z => g w (τ (1, z)) := by
    refine .single ⟨fun s w z => g w (τ (s, z)), hgs, fun s => ?_, fun w hw => ?_, fun w _ => rfl⟩
    · refine ⟨fun w hw => (hgs w hw).comp (contDiff_const.prodMk contDiff_id),
        fun w hw z hz => ?_, fun w hw z => mem_iUnion₂.2 ⟨w, hw, _, hτwin _, rfl⟩,
        fun w hw w' hw' z e' => hginj w hw w' hw' _ (hηwin (hτwin _)) e'⟩
      show g w (τ (s, z)) = w
      rw [hτout s z fun hm => hz ?_, (hg w hw).2.1]
      have h1 := hηab ⟨(by linarith [hm.1] : z₀ - 3 * η ≤ z), by linarith [hm.2]⟩
      exact ⟨h0a.trans_lt h1.1, h1.2.trans_le hb1⟩
    · funext z
      show g w (τ (0, z)) = w
      rw [hτ0, (hg w hw).2.1]
  obtain ⟨Φ, hΦ2, hΦout, hΦW⟩ := PlaneMotion.exists_diffeomorph_of_homotopic W.finite_toSet hC' hU
    hC'U hhom
  obtain ⟨F, hF, hFc, hFW⟩ := PlaneMotion.exists_motion_onto_rays (c := c) hr hsep W fun w hw => by
    obtain ⟨hb, hnc⟩ := hC'U (hWC' hw)
    obtain ⟨p, hp⟩ := mem_iUnion.1 hb
    exact ⟨p, fun e' => hnc ⟨p, e'.symm⟩, by rwa [mem_ball, dist_eq_norm] at hp⟩
  let Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V :=
    { toFun := fun y => point (F.invFun 1 (shadow y)) (y 2)
      invFun := fun y => point (F.toFun 1 (shadow y)) (y 2)
      left_inv := fun y => by simp [F.right_inv]
      right_inv := fun y => by simp [F.left_inv]
      contMDiff_toFun := (PlaneMotion.contDiff_point.comp ((F.contDiff_invFun_comp le_rfl
        contDiff_const PlaneMotion.contDiff_shadow).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff
      contMDiff_invFun := (PlaneMotion.contDiff_point.comp ((F.contDiff_toFun_comp le_rfl
        contDiff_const PlaneMotion.contDiff_shadow).prodMk
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contMDiff }
  have hΨ : ∀ y, Ψ y = point (F.invFun 1 (shadow y)) (y 2) := fun _ => rfl
  have hfix : ∀ y, (∀ p ∈ obst, shadow y = slotPoint p ∨ r ≤ ‖shadow y - slotPoint p‖) →
      Φ (Ψ y) = y := fun y hy => by
    have hFy : F.invFun 1 (shadow y) = shadow y := by
      apply F.injective 1
      rw [F.right_inv]
      by_cases hb : shadow y ∈ ⋃ p, ball (c p) r
      · obtain ⟨p, hp⟩ := mem_iUnion.1 hb
        rw [mem_ball, dist_eq_norm] at hp
        rw [(hy p p.2).resolve_right (not_le.2 hp)]
        exact (hFc 1 p).symm
      · exact (hF 1 _ hb).symm
    rw [hΨ, hFy, PlaneMotion.point_shadow]
    refine hΦout y (Or.inl ?_)
    rintro ⟨hb, hnc⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hb
    rw [mem_ball, dist_eq_norm] at hp
    exact hnc ⟨p, ((hy p p.2).resolve_right (not_le.2 hp)).symm⟩
  have hin : Icc (z₀ - η) (z₀ + η) ⊆ Icc (z₀ - 3 * η) (z₀ + 3 * η) :=
    Icc_subset_Icc (by linarith) (by linarith)
  -- on the window the change takes the vertical segment over the image of `w` to its graph
  have hmove : ∀ w ∈ W, ∀ z ∈ Icc (z₀ - η) (z₀ + η),
      Φ (Ψ (point (F.toFun 1 w) z)) = point (g w z) z := fun w hw z hz => by
    rw [hΨ, PlaneMotion.shadow_point, PlaneMotion.point_two, F.left_inv, hΦW w hw z, hτ1 z hz]
  refine ⟨z₀, η, hη, hin.trans hηab, Ψ.trans Φ, W.image (F.toFun 1),
    fun y => by simp [hΦ2, hΨ], fun y hy => hfix y hy, fun s hs => ?_,
    fun v z hz hv => ⟨fun hm => ?_, fun hv' => ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨p, ρ, hρ, hwρ⟩ := hFW w hw
    exact ⟨p, p.2, ρ, hρ, hwρ⟩
  · set v' := shadow (Φ (Ψ (point v z))) with hv'
    have hpt : Φ (Ψ (point v z)) = point v' z := by
      have h2 : Φ (Ψ (point v z)) 2 = z := by simp [hΦ2, hΨ]
      rw [hv']
      exact (PlaneMotion.point_shadow _).symm.trans (by rw [h2])
    have hT' : v' ∈ T := by
      by_contra hn
      have hfar : ∀ p ∈ obst, v' = slotPoint p ∨ r ≤ ‖v' - slotPoint p‖ := fun p hp => by
        refine Or.inr (le_of_lt (not_le.1 fun hle => hn (mem_iUnion.2 ⟨⟨p, hp⟩, ?_⟩)))
        rwa [mem_closedBall, dist_eq_norm]
      have h1 := hfix (point v' z) (by simpa using hfar)
      have hvv : v' = v := (PlaneMotion.point_inj.1
        (Ψ.injective (Φ.injective (h1.trans hpt.symm)))).1
      obtain ⟨p, hp, hvp⟩ := hv
      refine hn (mem_iUnion.2 ⟨⟨p, hp⟩, ?_⟩)
      rw [mem_closedBall, dist_eq_norm, hvv]
      exact hvp.le
    change e (Φ (Ψ (point v z))) ∈ γ.image at hm
    rw [hpt] at hm
    have hzab := hηab (hin hz)
    obtain ⟨w, hw, he'⟩ := hgall v' ⟨(v', z), ⟨⟨hT', Ioo_subset_Icc_self hzab⟩, hm⟩, rfl⟩ z
      (hηwin (hin hz)) hm
    have h1 : Φ (Ψ (point v z)) = Φ (Ψ (point (F.toFun 1 w) z)) := by
      rw [hpt, hmove w hw z hz, he']
    have h2 := congrArg shadow (Ψ.injective (Φ.injective h1))
    simp only [PlaneMotion.shadow_point] at h2
    exact Finset.mem_image.2 ⟨w, hw, h2.symm⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
    show e (Φ (Ψ _)) ∈ _
    rw [hmove w hw z hz]
    exact hgim w hw z (hηwin (hin hz))

end Canon.SlabTangle
