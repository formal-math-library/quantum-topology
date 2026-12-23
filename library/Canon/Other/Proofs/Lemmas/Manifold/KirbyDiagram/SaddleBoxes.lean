import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Wedge
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandOrbits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.GeneralPosition

/-!
# Boxes at the saddles of index two

Linear coordinates at saddles of index two, scaled down, are disjoint boxes of the flow whose
cocores are the ascending discs. With the points coming from the zeros of index at most one these
discs make up the complement of the high orbits of a handle order.

## Main definitions

* `Canon.SaddleData.box`: scaled coordinates as a box.

## Main results

* `Canon.exists_forall_isFlowBox`: small boxes are boxes of the flow and disjoint;
* `Canon.exists_forall_box_side`: narrow boxes have their sides passing a level off a closed set;
* `Canon.exists_forall_box_side_injective`: an orbit meets such sides only once;
* `Canon.IsHandleOrder.compl_highOrbits`, `Canon.IsHandleOrder.lowOrbits_union_cocores`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

open FlowHandle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}

namespace SaddleData

/-- The coordinates scaled by `α` in the first plane and by `β` in the second. -/
def box (S : SaddleData f X) (α β : ℝ) (q : ℂ × ℂ) : M := S.embed (α • q.1, β • q.2)

/-- The centre of a box is the saddle. -/
theorem box_zero (S : SaddleData f X) (α β : ℝ) : S.box α β 0 = S.point := by
  rw [box, Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero, Prod.mk_zero_zero, S.embed_zero]

variable (S : SaddleData f X) {α β : ℝ}

/-- A scaled box, its sides included, lies within the coordinates. -/
theorem norm_scale_le_radius (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαr : 2 * α ≤ S.radius)
    (hβr : 2 * β ≤ S.radius) {q : ℂ × ℂ} (h₁ : ‖q.1‖ ≤ 2) (h₂ : ‖q.2‖ ≤ 2) :
    ‖((α • q.1, β • q.2) : ℂ × ℂ)‖ ≤ S.radius := by
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hα]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hα]
  · rw [norm_smul, Real.norm_of_nonneg hβ]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hβ]

/-- The saddle flow in scaled coordinates is the flow of a box. -/
theorem saddleFlow_scale (α β t : ℝ) (q : ℂ × ℂ) :
    saddleFlow t (α • q.1, β • q.2) = (α • (boxFlow t q).1, β • (boxFlow t q).2) := by
  simp only [saddleFlow, boxFlow_apply, smul_comm α, smul_comm β]

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {φ : ℝ → M → M}

/-- Small scaled coordinates are a box of the flow. -/
theorem isFlowBox_box (h : IsGradientLike f X) (hφ : IsFlowOf φ X) (hα : 0 < α) (hβ : 0 < β)
    (hαr : 2 * α ≤ S.radius) (hβr : 2 * β ≤ S.radius) : IsFlowBox φ (S.box α β) where
  isLocalDiffeomorphAt q hq := by
    have ht := S.equiv_mem_target (S.norm_scale_le_radius hα.le hβ.le hαr hβr hq.1.le hq.2.le)
    let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 α hα.ne')).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 β hβ.ne'))).trans S.equiv
    exact (L.toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := S.coords.symm)
      (hg := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas S.isLinearChart.mem_atlas ht)
  injOn q hq q' hq' he := by
    have e := S.injOn_embed (S.norm_scale_le_radius hα.le hβ.le hαr hβr hq.1.le hq.2.le)
      (S.norm_scale_le_radius hα.le hβ.le hαr hβr hq'.1.le hq'.2.le) he
    exact Prod.ext (smul_right_injective ℂ hα.ne' (congrArg Prod.fst e))
      (smul_right_injective ℂ hβ.ne' (congrArg Prod.snd e))
  flow_eq q hq t ht := by
    rw [box, box, S.flow_embed h hφ (S.norm_scale_le_radius hα.le hβ.le hαr hβr hq.1.le hq.2.le)
      (by
        rw [saddleFlow_scale]
        exact S.norm_scale_le_radius hα.le hβ.le hαr hβr ht.1.le ht.2.le), saddleFlow_scale]

/-- The cocore of a box, moved along the flow, is the ascending disc of its saddle. -/
theorem range_boxExtend_box (h : IsGradientLike f X) (hφ : IsFlowOf φ X) (hα : 0 < α) (hβ : 0 < β)
    (hαr : 2 * α ≤ S.radius) (hβr : 2 * β ≤ S.radius) :
    range (fun y : ℂ => boxExtend φ (S.box α β) (0, y)) =
      {x | Tendsto (fun t => φ t x) atBot (𝓝 S.point)} := by
  have hB := S.isFlowBox_box h hφ hα hβ hαr hβr
  have horb : ∀ y : ℂ, ((0, y) : ℂ × ℂ) ∈ boxOrbits := fun y => by simp [boxOrbits]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    set s := boxShift ((0, y) : ℂ × ℂ)
    have hv : ‖β • exp (-s) • y‖ ≤ S.radius := by
      rw [norm_smul, Real.norm_of_nonneg hβ.le]
      nlinarith [(norm_boxShift (horb y)).2]
    have h1 := (S.tendsto_embed_atBot h hφ hv).comp
      (tendsto_atBot_add_const_right atBot s tendsto_id)
    refine h1.congr fun t => ?_
    simp only [comp_apply, id_eq, boxExtend, ← hφ.map_add, box, boxFlow_apply, smul_zero]
    rfl
  · obtain ⟨t, v, hv, -, hx⟩ := S.exists_embed_snd h hφ hx hβ
    refine ⟨exp (-t) • β⁻¹ • v, ?_⟩
    have hd : ((0 : ℂ), β⁻¹ • v) ∈ boxDomain := by
      refine ⟨by simp, ?_⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hβ.le, inv_mul_lt_iff₀ hβ]
      linarith
    have e : boxExtend φ (S.box α β) (0, β⁻¹ • v) = φ t x := by
      rw [hB.boxExtend_of_mem hφ (horb _) hd, hx, box, smul_zero, smul_inv_smul₀ hβ.ne']
    show boxExtend φ (S.box α β) (0, exp (-t) • β⁻¹ • v) = x
    rw [show ((0 : ℂ), exp (-t) • β⁻¹ • v) = boxFlow (-t) (0, β⁻¹ • v) by simp,
      ← hB.flow_boxExtend hφ (horb _), e, hφ.neg_apply]

end SaddleData

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {φ : ℝ → M → M}

/-- Small boxes at finitely many different saddles are boxes of the flow with disjoint images. -/
theorem exists_forall_isFlowBox (h : IsGradientLike f X) (hφ : IsFlowOf φ X) {ι : Type*}
    [Finite ι] (S : ι → SaddleData f X) (hinj : Injective fun i => (S i).point) :
    ∃ ε₀, 0 < ε₀ ∧ (∀ i, 2 * ε₀ ≤ (S i).radius) ∧
      ∀ α β, 0 < α → 0 < β → α ≤ ε₀ → β ≤ ε₀ →
        (∀ i, IsFlowBox φ ((S i).box α β)) ∧ Pairwise fun i j =>
          Disjoint ((S i).box α β '' boxDomain) ((S j).box α β '' boxDomain) := by
  obtain ⟨U, hU, hd⟩ := (finite_range fun i => (S i).point).t2_separation
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 2 * ε ≤ (S i).radius ∧
      (∀ q : ℂ × ℂ, ‖q‖ ≤ 2 * ε → (S i).embed q ∈ U (S i).point) := by
    refine eventually_all.2 fun i => ?_
    have hc : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ), (S i).embed q ∈ U (S i).point := by
      have hat : ContinuousAt (S i).embed 0 := ((S i).contMDiffOn_embed.continuousOn).continuousAt
        (((S i).coords.open_target.preimage (S i).equiv.continuous).mem_nhds
          ((S i).equiv_mem_target (by simpa using (S i).radius_pos.le)))
      exact hat.eventually ((hU (S i).point).2.mem_nhds (by
        rw [(S i).embed_zero]; exact (hU _).1))
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hc
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (S i).radius_pos)),
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr))] with ε h1 h2
    rw [mem_Iio] at h1 h2
    exact ⟨by linarith, fun q hq => hball (mem_closedBall_zero_iff.2 (by linarith))⟩
  obtain ⟨ε₀, hall, hpos⟩ :=
    (hev.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ))).exists
  refine ⟨ε₀, hpos, fun i => (hall i).1, fun α β hα hβ hαe hβe => ⟨fun i =>
    (S i).isFlowBox_box h hφ hα hβ (by linarith [(hall i).1]) (by linarith [(hall i).1]),
    fun i j hij => ?_⟩⟩
  have hsub : ∀ i, (S i).box α β '' boxDomain ⊆ U (S i).point := fun i => by
    rintro _ ⟨q, hq, rfl⟩
    refine (hall i).2 _ (max_le ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hα.le]
      nlinarith [mul_le_mul hαe hq.1.le (norm_nonneg _) hpos.le]
    · rw [norm_smul, Real.norm_of_nonneg hβ.le]
      nlinarith [mul_le_mul hβe hq.2.le (norm_nonneg _) hpos.le]
  exact (hd (mem_range_self i) (mem_range_self j) (hinj.ne hij)).mono (hsub i) (hsub j)

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A side with a coordinate short in the second plane lies within the coordinates. -/
private theorem norm_side_le (S : SaddleData f X) {α : ℝ} (hα : 0 < α) (hαr : 2 * α ≤ S.radius)
    (z : Circle) {w : ℂ} (hw : ‖w‖ ≤ S.radius) :
    ‖((α • (z : ℂ), w) : ℂ × ℂ)‖ ≤ S.radius := by
  refine max_le ?_ hw
  rw [norm_smul, Real.norm_of_nonneg hα.le, Circle.norm_coe]
  linarith

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The sides depend continuously on their coordinates. -/
private theorem continuousOn_side (S : SaddleData f X) {α : ℝ} (hα : 0 < α)
    (hαr : 2 * α ≤ S.radius) :
    ContinuousOn (fun q : Circle × ℂ => S.embed (α • (q.1 : ℂ), q.2))
      {q : Circle × ℂ | ‖q.2‖ < S.radius} :=
  S.contMDiffOn_embed.continuousOn.comp (by fun_prop) fun q hq =>
    S.equiv_mem_target (norm_side_le S hα hαr q.1 (le_of_lt hq))

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The centre of a side is not the saddle. -/
private theorem side_ne_point (S : SaddleData f X) {α : ℝ} (hα : 0 < α) (hαr : 2 * α ≤ S.radius)
    (z : Circle) : S.embed (α • (z : ℂ), 0) ≠ S.point := fun e => hα.ne' <| by
  have := S.injOn_embed (norm_side_le S hα hαr z (by simpa using S.radius_pos.le))
    (show ‖(0 : ℂ × ℂ)‖ ≤ S.radius by simpa using S.radius_pos.le) (e.trans S.embed_zero.symm)
  simpa [abs_of_pos hα] using congrArg (fun q : ℂ × ℂ => ‖q.1‖) this

/-- The centre of a side descends from the saddle. -/
private theorem tendsto_side (S : SaddleData f X) (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    {α : ℝ} (hα : 0 < α) (hαr : 2 * α ≤ S.radius) (z : Circle) :
    Tendsto (fun t => φ t (S.embed (α • (z : ℂ), 0))) atTop (𝓝 S.point) :=
  S.tendsto_embed h hφ ((norm_fst_le _).trans
    (norm_side_le S hα hαr z (w := 0) (by simpa using S.radius_pos.le)))

/-- The crossing of a regular level depends continuously on the orbit. -/
private theorem continuousOn_crossing (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a) :
    ContinuousOn (fun x => φ (levelTime f φ a x) x) (levelReach f φ a) :=
  hφ.contMDiff.continuous.comp_continuousOn
    ((h.contMDiffOn_levelTime hφ hf ha).continuousOn.prodMk continuousOn_id)

/-- The sides of boxes narrow enough in the second plane pass a level off a closed set when the
descending orbits of the saddles do. -/
theorem exists_forall_box_side (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a) {ι : Type*} [Finite ι]
    (S : ι → SaddleData f X) {A : Set M} (hA : IsClosed A)
    (hd : ∀ i, DescendsOff f φ a A (S i).point) {α : ℝ} (hα : 0 < α)
    (hαr : ∀ i, 2 * α ≤ (S i).radius) :
    ∃ β₀, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∀ i, ∀ u w : ℂ, ‖u‖ = 1 → ‖w‖ ≤ 2 →
      ∃ t, f (φ t ((S i).box α β (u, w))) = a ∧ φ t ((S i).box α β (u, w)) ∉ A := by
  set G := levelReach f φ a with hGdef
  set H := fun x => φ (levelTime f φ a x) x with hHdef
  have key : ∀ i, ∃ η, 0 < η ∧ η ≤ (S i).radius ∧ ∀ (z : Circle) (w : ℂ), ‖w‖ < η →
      (S i).embed (α • (z : ℂ), w) ∈ G ∩ H ⁻¹' Aᶜ := fun i => by
    have hO := (continuousOn_side (S i) hα (hαr i)).isOpen_inter_preimage
      (isOpen_lt continuous_snd.norm continuous_const)
      ((continuousOn_crossing h hφ hf ha).isOpen_inter_preimage (h.isOpen_levelReach hφ hf ha)
        hA.isOpen_compl)
    obtain ⟨U₁, V₁, -, hV₁, hsub, h0, hUV⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ))) hO (by
        rintro ⟨z, w⟩ ⟨-, rfl⟩
        obtain ⟨t, ht, htA⟩ := hd i _ (side_ne_point (S i) hα (hαr i) z)
          (tendsto_side (S i) h hφ hα (hαr i) z)
        refine ⟨by simpa using (S i).radius_pos, ⟨t, ht⟩, ?_⟩
        show φ (levelTime f φ a _) _ ∉ A
        rwa [h.levelTime_eq hφ hf ha ht])
    obtain ⟨η, hη, hηV⟩ := Metric.isOpen_iff.1 hV₁ 0 (h0 rfl)
    refine ⟨min η (S i).radius, lt_min hη (S i).radius_pos, min_le_right _ _, fun z w hw => ?_⟩
    have hm := hUV (show (z, w) ∈ U₁ ×ˢ V₁ from ⟨hsub (mem_univ z),
      hηV (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _)))⟩)
    exact hm.2
  choose η hη hηr hηG using key
  obtain ⟨β₀, hβ₀, hall⟩ : ∃ β₀, 0 < β₀ ∧ ∀ i, 2 * β₀ < η i := by
    obtain ⟨b, hb, hb'⟩ := ((eventually_all.2 fun i => nhdsWithin_le_nhds
      (Iio_mem_nhds (half_pos (hη i)))).and
        (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Ioi (0 : ℝ))).exists
    exact ⟨b, hb', fun i => by linarith [show b < η i / 2 from hb i]⟩
  refine ⟨β₀, hβ₀, fun β hβ hle i u w hu hw => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = u := ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
  obtain ⟨hm, hmA⟩ := hηG i z (β • w) (by
    rw [norm_smul, Real.norm_of_nonneg hβ.le]
    nlinarith [hall i, norm_nonneg w])
  exact ⟨_, apply_levelTime hm, hmA⟩

/-- An orbit meets the sides of boxes narrow enough in the second plane only once when the
descending orbits of the saddles reach a regular level. -/
theorem exists_forall_box_side_injective (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a) {ι : Type*} [Finite ι]
    (S : ι → SaddleData f X) (hinj : Injective fun i => (S i).point)
    (hd : ∀ i x, x ≠ (S i).point → Tendsto (fun t => φ t x) atTop (𝓝 (S i).point) →
      x ∈ levelReach f φ a)
    {α : ℝ} (hα : 0 < α) (hαr : ∀ i, 2 * α ≤ (S i).radius) :
    ∃ β₁, 0 < β₁ ∧ ∀ β, 0 < β → β ≤ β₁ → ∀ i j, ∀ p p' : ℂ × ℂ, ‖p.1‖ = 1 → ‖p.2‖ ≤ 2 →
      ‖p'.1‖ = 1 → ‖p'.2‖ ≤ 2 → ∀ t, φ t ((S i).box α β p) = (S j).box α β p' →
        i = j ∧ p = p' := by
  set G := levelReach f φ a
  set T := levelTime f φ a
  set g : ι → Circle × ℂ → M := fun i q => (S i).embed (α • (q.1 : ℂ), q.2) with hg
  have hz : ∀ z : Circle, ‖α • (z : ℂ)‖ = α := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hα.le, Circle.norm_coe, mul_one]
  have hn : ∀ i (z : Circle) (w : ℂ), ‖w‖ ≤ (S i).radius →
      ‖((α • (z : ℂ), w) : ℂ × ℂ)‖ ≤ (S i).radius := fun i z _ hw =>
    norm_side_le (S i) hα (hαr i) z hw
  have hT : ContinuousOn T G := (h.contMDiffOn_levelTime hφ hf ha).continuousOn
  have hH : ContinuousOn (fun x => φ (T x) x) G := continuousOn_crossing h hφ hf ha
  have hmem : ∀ i (z : Circle), g i (z, 0) ∈ G := fun i z =>
    hd i _ (side_ne_point (S i) hα (hαr i) z) (tendsto_side (S i) h hφ hα (hαr i) z)
  have hgc : ∀ i (z : Circle), ContinuousAt (g i) (z, 0) := fun i z =>
    (continuousOn_side (S i) hα (hαr i)).continuousAt
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simpa using (S i).radius_pos))
  -- points of one orbit close in time are equal
  have hclose : ∀ i (z z' : Circle) (w w' : ℂ) t, ‖w‖ ≤ (S i).radius / 2 →
      ‖w'‖ ≤ (S i).radius → exp t ≤ 2 → exp (-t) ≤ 2 → φ t (g i (z, w)) = g i (z', w') →
        z = z' ∧ w = w' := by
    intro i z z' w w' t hw hw' ht ht' he
    have hq := hn i z w (hw.trans (half_le_self (S i).radius_pos.le))
    have hq' : ‖saddleFlow t (α • (z : ℂ), w)‖ ≤ (S i).radius := by
      refine max_le ?_ ?_
      · simp only [saddleFlow, norm_smul, Real.norm_of_nonneg (exp_pos (-t)).le,
          Real.norm_of_nonneg hα.le, Circle.norm_coe, mul_one]
        nlinarith [hαr i]
      · simp only [saddleFlow, norm_smul, Real.norm_of_nonneg (exp_pos t).le]
        nlinarith [norm_nonneg w]
    rw [hg, (S i).flow_embed h hφ hq hq'] at he
    have e := (S i).injOn_embed hq' (hn i z' w' hw') he
    have e1 : exp (-t) • (α • (z : ℂ)) = α • (z' : ℂ) := congrArg Prod.fst e
    have ht0 : t = 0 := by
      have := congrArg norm e1
      rw [norm_smul, hz, hz, Real.norm_of_nonneg (exp_pos _).le] at this
      have h1 : exp (-t) = 1 := (mul_eq_right₀ hα.ne').1 this
      simpa using (exp_eq_one_iff _).1 h1
    subst ht0
    simp only [saddleFlow, neg_zero, exp_zero, one_smul, Prod.mk.injEq] at e
    exact ⟨Circle.ext (smul_right_injective ℂ hα.ne' e.1), e.2⟩
  have key : ∀ i j, ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ z ∈ (univ : Set (Circle × Circle)),
      ∀ t, φ t (g i (z.1, w.1)) = g j (z.2, w.2) → i = j ∧ z.1 = z.2 ∧ w.1 = w.2 := by
    intro i j
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := fun (w : ℂ × ℂ)
      (z : Circle × Circle) => ∀ t, φ t (g i (z.1, w.1)) = g j (z.2, w.2) →
        i = j ∧ z.1 = z.2 ∧ w.1 = w.2) ?_
    rintro ⟨z, z'⟩ -
    set l := 𝓝 ((0 : ℂ × ℂ), (z, z'))
    have c1 : Tendsto (fun q : (ℂ × ℂ) × Circle × Circle => g i (q.2.1, q.1.1)) l
        (𝓝 (g i (z, 0))) :=
      (hgc i z).tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have c2 : Tendsto (fun q : (ℂ × ℂ) × Circle × Circle => g j (q.2.2, q.1.2)) l
        (𝓝 (g j (z', 0))) :=
      (hgc j z').tendsto.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have hG := h.isOpen_levelReach hφ hf ha
    have m1 : ∀ᶠ q in l, g i (q.2.1, q.1.1) ∈ G := c1.eventually (hG.mem_nhds (hmem i z))
    have d1 := (hH.continuousAt (hG.mem_nhds (hmem i z))).tendsto.comp c1
    have d2 := (hH.continuousAt (hG.mem_nhds (hmem j z'))).tendsto.comp c2
    have hpass : ∀ t x, x ∈ G → φ (T (φ t x)) (φ t x) = φ (T x) x := fun t x hx => by
      rw [← hφ.map_add, show T (φ t x) = T x - t from h.levelTime_flow hφ hf ha hx t,
        sub_add_cancel]
    by_cases hne : φ (T (g i (z, 0))) (g i (z, 0)) = φ (T (g j (z', 0))) (g j (z', 0))
    swap
    · obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := t2_separation hne
      filter_upwards [m1, d1.eventually (hU.mem_nhds hzU), d2.eventually (hV.mem_nhds hzV)]
        with q hq hqU hqV t he
      refine absurd hqV (disjoint_left.1 hUV ?_)
      simp only [comp_apply] at hqU ⊢
      rwa [← he, hpass t _ hq]
    · -- the two centre points lie on one orbit, so they are equal
      set s := T (g i (z, 0)) - T (g j (z', 0)) with hs
      have he0 : φ s (g i (z, 0)) = g j (z', 0) := by
        rw [hs, sub_eq_neg_add, hφ.map_add, hne, hφ.neg_apply]
      have hlim : ∀ k (z : Circle), Tendsto (fun t => φ t (g k (z, 0))) atTop (𝓝 (S k).point) :=
        fun k z => tendsto_side (S k) h hφ hα (hαr k) z
      obtain rfl : i = j := by
        refine hinj (tendsto_nhds_unique ?_ (hlim j z'))
        simp only [← he0, ← hφ.map_add]
        exact (hlim i z).comp (tendsto_atTop_add_const_right _ s tendsto_id)
      have hr := (S i).radius_pos.le
      have hfwd : ∀ t (z z' : Circle), 0 ≤ t → φ t (g i (z, 0)) = g i (z', 0) → t = 0 := by
        intro t z z' ht he
        have hq := hn i z 0 (by simpa using hr)
        have hle : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
        have hq' : ‖saddleFlow t (α • (z : ℂ), (0 : ℂ))‖ ≤ (S i).radius := by
          refine max_le ?_ (by simpa [saddleFlow] using hr)
          simp only [saddleFlow, norm_smul, Real.norm_of_nonneg (exp_pos (-t)).le,
            Real.norm_of_nonneg hα.le, Circle.norm_coe, mul_one]
          nlinarith [hαr i]
        rw [hg, (S i).flow_embed h hφ hq hq'] at he
        have := congrArg (fun q : ℂ × ℂ => ‖q.1‖)
          ((S i).injOn_embed hq' (hn i z' 0 (by simpa using hr)) he)
        simp only [saddleFlow, norm_smul _ (α • (z : ℂ)), hz,
          Real.norm_of_nonneg (exp_pos (-t)).le] at this
        simpa using (exp_eq_one_iff _).1 ((mul_eq_right₀ hα.ne').1 this)
      have hs0 : s = 0 := by
        rcases le_total 0 s with hs' | hs'
        · exact hfwd s z z' hs' he0
        · exact neg_eq_zero.1 (hfwd (-s) z' z (by linarith) (by rw [← he0, hφ.neg_apply]))
      have dT : Tendsto (fun q : (ℂ × ℂ) × Circle × Circle =>
          T (g i (q.2.1, q.1.1)) - T (g i (q.2.2, q.1.2))) l (𝓝 0) := by
        have := ((hT.continuousAt (hG.mem_nhds (hmem i z))).tendsto.comp c1).sub
          ((hT.continuousAt (hG.mem_nhds (hmem i z'))).tendsto.comp c2)
        rwa [← hs, hs0] at this
      have e1 := (continuous_exp.tendsto' 0 1 exp_zero).comp dT
      have e2 := (continuous_exp.tendsto' 0 1 exp_zero).comp (neg_zero (G := ℝ) ▸ dT.neg)
      have w1 : ∀ᶠ q in l, ‖q.1‖ < (S i).radius / 2 :=
        (continuous_fst.norm.tendsto' _ 0 (by simp)).eventually
          (eventually_lt_nhds (half_pos (S i).radius_pos))
      filter_upwards [m1, e1.eventually (eventually_le_nhds one_lt_two),
        e2.eventually (eventually_le_nhds one_lt_two), w1] with q hq hq1 hq2 hqw t he
      simp only [comp_apply, ← he, show T (φ t _) = T _ - t from h.levelTime_flow hφ hf ha hq t,
        sub_sub_cancel] at hq1 hq2
      exact ⟨rfl, hclose i _ _ _ _ t ((norm_fst_le _).trans hqw.le)
        ((norm_snd_le _).trans (hqw.le.trans (half_le_self (S i).radius_pos.le))) hq1 hq2 he⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_all.2 fun i => eventually_all.2 (key i))
  refine ⟨δ / 2, half_pos hδ, fun β hβ hle i j p p' hp₁ hp₂ hp'₁ hp'₂ t he => ?_⟩
  obtain ⟨z, hzp⟩ : ∃ z : Circle, (z : ℂ) = p.1 := ⟨⟨_, mem_sphere_zero_iff_norm.2 hp₁⟩, rfl⟩
  obtain ⟨z', hzp'⟩ : ∃ z : Circle, (z : ℂ) = p'.1 := ⟨⟨_, mem_sphere_zero_iff_norm.2 hp'₁⟩, rfl⟩
  have hw : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖β • w‖ ≤ δ := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg hβ.le]
    nlinarith [norm_nonneg w]
  obtain ⟨hij, e1, e2⟩ := hball (show ((β • p.2, β • p'.2) : ℂ × ℂ) ∈ _ from
    mem_closedBall_zero_iff.2 (max_le (hw _ hp₂) (hw _ hp'₂))) i j (z, z') (mem_univ _) t
    (by simpa only [hg, SaddleData.box, hzp, hzp'] using he)
  exact ⟨hij, Prod.ext (by rw [← hzp, ← hzp', show z = z' from e1])
    (smul_right_injective ℂ hβ.ne' e2)⟩

variable [CompactSpace M] {a b : ℝ}

/-- The complement of the high orbits of a handle order consists of the points coming from zeros
of index at most one and those coming from saddles of index two. -/
theorem IsHandleOrder.compl_highOrbits (h : IsHandleOrder f X φ a b) :
    (highOrbits X φ)ᶜ = {x | ∃ q i, i ≤ 2 ∧ IsLinearZero X q i ∧
      Tendsto (fun t => φ t x) atBot (𝓝 q)} := by
  ext x
  obtain ⟨p, hp, hlim⟩ := h.isGradientLike.exists_tendsto_atBot h.isFlow h.isMorse x
  obtain ⟨j, hz⟩ := h.isGradientLike.exists_isLinearZero hp
  have key : ∀ q i, IsLinearZero X q i → Tendsto (fun t => φ t x) atBot (𝓝 q) → i = j :=
    fun q i hq hl => by
      obtain rfl := tendsto_nhds_unique hl hlim
      exact hq.unique hz
  constructor
  · intro hx
    refine ⟨p, j, ?_, hz, hlim⟩
    by_contra hgt
    exact hx ⟨p, _, by omega, hz, hlim⟩
  · rintro ⟨q, i, hi, hq, hl⟩ ⟨q', i', hi', hq', hl'⟩
    have := key q i hq hl
    have := key q' i' hq' hl'
    omega

/-- With the points coming from the zeros of index at most one, the cocores of boxes at all the
saddles of index two fill the complement of the high orbits. -/
theorem IsHandleOrder.lowOrbits_union_cocores (h : IsHandleOrder f X φ a b) {ι : Type*}
    (S : ι → SaddleData f X) (hS : ∀ p, IsLinearZero X p 2 → ∃ i, (S i).point = p)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : ∀ i, 2 * α ≤ (S i).radius ∧ 2 * β ≤ (S i).radius) :
    {x | ∃ q i, i ≤ 1 ∧ IsLinearZero X q i ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} ∪
        {x | ∃ i y, boxExtend φ ((S i).box α β) (0, y) = x} = (highOrbits X φ)ᶜ := by
  have hr : ∀ i, range (fun y : ℂ => boxExtend φ ((S i).box α β) (0, y)) =
      {x | Tendsto (fun t => φ t x) atBot (𝓝 (S i).point)} := fun i =>
    (S i).range_boxExtend_box h.isGradientLike h.isFlow hα hβ (hr i).1 (hr i).2
  rw [h.compl_highOrbits]
  ext x
  constructor
  · rintro (⟨q, i, hi, hq, hl⟩ | ⟨i, y, rfl⟩)
    · exact ⟨q, i, by omega, hq, hl⟩
    · exact ⟨(S i).point, 2, le_rfl, ⟨by omega, (S i).coords, (S i).isLinearChart.mem_atlas,
        (S i).isLinearChart.mem_source, (S i).isLinearChart.map_center,
        (S i).isLinearChart.differential_apply⟩, (hr i).le ⟨y, rfl⟩⟩
  · rintro ⟨q, i, hi, hq, hl⟩
    rcases (show i ≤ 1 ∨ i = 2 by omega) with h1 | rfl
    · exact Or.inl ⟨q, i, h1, hq, hl⟩
    · obtain ⟨k, rfl⟩ := hS q hq
      obtain ⟨y, hy⟩ := (hr k).ge hl
      exact Or.inr ⟨k, y, hy⟩

end Canon
