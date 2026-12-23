/-
Points on the lines of the fields of a plug.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Lemmas.SeibergWitten.LargeField.SmallerSets

/-!
# Visible points

For a sequence of solutions on a manifold with a plug the fields are steady near the points on the
lines through the Heegaard surface, near those outside the plug and near the short orbit. So there
are holomorphic coordinates near these points, which do not depend on the member of the sequence.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.isSteadyAt`: visible points are steady.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.isBoxAt_pageMap`,
  `SeibergWitten.HeegaardPlug.IsPlugSequence.isBoxAt_backMap`,
  `SeibergWitten.HeegaardPlug.IsPlugSequence.isBoxAt_tubeMap`: holomorphic coordinates.
-/

open Complex EmbeddedContact EmbeddedContact.Flat Filter Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- The speed of the rotation about the short orbit is the same for all fields. -/
theorem IsThinning.rotation_eq (h : IsThinning F) (n : ℕ) (t : ℝ) :
    (F n).short.rotation t = (F 0).short.rotation t := by
  have hr := (F 0).short.radius_pos
  have hR : (F n).short.toFun = (F 0).short.toFun := funext (h.short_eq n).2
  set w : ℂ := (((F 0).short.radius / 2 : ℝ) : ℂ) with hw
  have hw0 : ‖w‖ < (F 0).short.radius := by
    rw [hw, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hwn : ‖w‖ < (F n).short.radius := by rwa [(h.short_eq n).1]
  set x : M := (F 0).short (t, w)
  have hx : (F n).short (t, w) = x := congrFun hR _
  let l : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F 0).short (t, w)
  have hn : l (1, flow ((F n).short.rotation t) ((F n).short.shear t) w) = (F n).frame 0 x := by
    have h1 (f : ℝ × ℂ → M) (hf : (F n).short.toFun = f) : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f (t, w)
        (1, flow ((F n).short.rotation t) ((F n).short.shear t) w) = (F n).frame 0 (f (t, w)) := by
      subst hf
      exact (F n).short.mfderiv_line (t, w) hwn
    exact h1 _ hR
  have h0 : l (1, flow ((F 0).short.rotation t) ((F 0).short.shear t) w) = (F 0).frame 0 x :=
    (F 0).short.mfderiv_line (t, w) hw0
  have hfn : (F n).field x = ![1, 0, 0] := hx ▸ (F n).field_short (t, w) hwn
  have hf0 : (F 0).field x = ![1, 0, 0] := (F 0).field_short (t, w) hw0
  have h1 (m : ℕ) : (F m).vector ![1, 0, 0] x = (F m).frame 0 x := by
    simp [ExactField.vector, Fin.sum_univ_three]
  obtain ⟨k, hk⟩ := (F 0).exists_eq_smul (x := x) (u := (F n).frame 0 x) (by simp [hf0])
    fun v => by
      rw [← h.form_eq n, ← h1 n, ← (F n).vector_coord x v]
      refine ((F n).extDeriv_apply x _ _).trans ?_
      rw [hfn, dot_self_cross]
  have hl : l.IsInvertible := LinearTube.isInvertible_mfderiv (he := (F 0).isFrame) hw0
  rw [hf0, h1, ← hn, ← h0, (F n).short_shear, (F 0).short_shear] at hk
  have h2 := hl.injective (hk.trans (map_smul l k _).symm)
  have h3 : 1 = k := by simpa using congrArg Prod.fst h2
  have h4 : I * (F n).short.rotation t * w = I * (F 0).short.rotation t * w := by
    simpa only [flow, zero_mul, add_zero, ← h3, one_smul] using congrArg Prod.snd h2
  have hw1 : w ≠ 0 := ofReal_ne_zero.2 (half_pos hr).ne'
  exact ofReal_injective (mul_left_cancel₀ I_ne_zero (mul_right_cancel₀ hw1 h4))

variable [MeasurableSpace M] [BorelSpace M] {P : PathSequence o} {D : ℝ}

/-- Where the fields are steady, coordinates for infinitely many fields are coordinates for all
large `n`. -/
theorem PathSequence.IsSteadyAt.isBoxAt [IsManifold 𝓘(ℂ) ω S] {Φ : ℂ × S → ℝ × M} {q : ℂ × S}
    (h : P.IsSteadyAt D (Φ q).2) {κ : OpenPartialHomeomorph S ℂ}
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source)
    (hΦ : ∃ᶠ n in atTop, ∃ V, IsOpen V ∧ (q.1, κ q.2) ∈ V ∧
      IsBox (leftMul (P.field n).isFrame (P.field n).field) V (fun x => Φ (x.1, κ.symm x.2))
        fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) : P.IsBoxAt Φ q := by
  obtain ⟨N, hN⟩ := h.exists_eq
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hN
  obtain ⟨m, ⟨V, hV, hqV, hB⟩, hm⟩ := (hΦ.and_eventually (eventually_ge_atTop N)).exists
  have hG := (continuous_snd.comp_continuousOn hB.contMDiffOn.continuousOn).isOpen_inter_preimage
    hV hWo
  refine ⟨κ, hκ, hq, _, hG, ⟨hqV, ?_⟩, ?_⟩
  · change (Φ (q.1, κ.symm (κ q.2))).2 ∈ W
    rwa [κ.left_inv hq]
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact {
      contMDiffOn := hB.contMDiffOn.mono inter_subset_left
      injOn := hB.injOn.mono inter_subset_left
      injective_boxDeriv := fun p hp => hB.injective_boxDeriv p hp.1
      contDiffOn := contDiffOn_const
      boxDeriv_apply := fun p hp u => (hB.boxDeriv_apply p hp.1 u).trans (DFunLike.congr_fun
        (leftMul_congr (fun k => ((hW _ hp.2 m hm).1 k).trans ((hW _ hp.2 n hn).1 k).symm)
          ((hW _ hp.2 m hm).2.1.trans (hW _ hp.2 n hn).2.1.symm)) _) }

/-- Where the fields are steady and the structure is a product, there are holomorphic
coordinates. -/
theorem PathSequence.IsSteadyAt.isBoxAt_discMap [IsManifold 𝓘(ℂ) ω S] {h : S → ℝ}
    {f : OpenPartialHomeomorph (S × ℝ) M} (hf : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f)
    {q : ℂ × S}
    (hP : P.IsSteadyAt D (discMap h f q).2) (hq : (q.2, 2 - q.1.re) ∈ f.source)
    (hn : ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 (q.2, 2 - q.1.re), (P.field n).IsProductAt h f x) :
    P.IsBoxAt (discMap h f) q := by
  obtain ⟨N, hN⟩ := hP.exists_eq
  have hκ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.2
  refine hP.isBoxAt hκ (mem_chart_source ℂ q.2) (Eventually.frequently ?_)
  filter_upwards [hn, eventually_ge_atTop N] with n hn hNn
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 ((hn.and (f.open_source.mem_nhds hq)).and
    ((f.continuousAt hq).eventually hN))
  refine ⟨_, ?_, ?_, (P.field n).isBox_discMap hf (fun x hx => (hU x hx).1.2)
    (fun x hx => (hU x hx).1.1) (fun x hx => ((hU x hx).2 n hNn).2.2) hκ⟩
  · have h1 := (chartAt ℂ q.2).continuousOn_symm
    exact (((h1.comp continuousOn_snd fun x hx => hx).prodMk (by fun_prop)).isOpen_inter_preimage
      ((chartAt ℂ q.2).open_target.preimage continuous_snd) hUo)
  · refine ⟨(chartAt ℂ q.2).map_source (mem_chart_source ℂ q.2), ?_⟩
    change ((chartAt ℂ q.2).symm (chartAt ℂ q.2 q.2), _) ∈ U
    rwa [(chartAt ℂ q.2).left_inv (mem_chart_source ℂ q.2)]

variable {A : ℕ → Set M}

/-- In the page region the structures of late fields are products. -/
theorem IsPlugSequence.eventually_isProductAt_page (h : IsPlugSequence F A D P) {q : S × ℝ}
    (hq : q ∈ (F 0).page.source) : ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 q,
      (P.field n).IsProductAt (F 0).height (F 0).page x := by
  filter_upwards [h.isThinning.eventually_notMem _ hq] with n hn
  filter_upwards [hn, (F 0).page.open_source.mem_nhds hq] with x hx hx'
  rw [h.field_eq, ← h.isThinning.page_eq n, ← h.isThinning.height_eq n]
  exact (F n).isProductAt_page x (by rwa [h.isThinning.page_eq n]) hx

/-- Outside the plug the structures are products. -/
theorem IsPlugSequence.eventually_isProductAt_back (h : IsPlugSequence F A D P) {q : ℂ × ℝ}
    (hq : q ∈ (F 0).back.source) : ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 q,
      (P.field n).IsProductAt (F 0).backHeight (F 0).back x := by
  refine .of_forall fun n => ?_
  filter_upwards [(F 0).back.open_source.mem_nhds hq] with x hx
  rw [h.field_eq, ← h.isThinning.back_eq n, ← h.isThinning.backHeight_eq n]
  exact (F n).isProductAt_back x (by rwa [h.isThinning.back_eq n])

variable [CompactSpace M]

/-- **Visible points** are steady. -/
theorem IsPlugSequence.isSteadyAt (h : IsPlugSequence F A D P) {x : M} (hx : x ∈ (F 0).visible) :
    P.IsSteadyAt D x := by
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h.eventually_notMem x hx)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hp
  obtain ⟨N₂, hN₂⟩ := h.isThinning.exists_frame_eq x hx
  refine ⟨⟨max N₁ N₂, ?_⟩, {y | q y}, hq, fun s => ?_⟩
  · filter_upwards [hq, hN₂] with y hy hy' n hn
    have h1 (n : ℕ) (hn : max N₁ N₂ ≤ n) (k : Fin 3) : (F n).frame k y = (F N₂).frame k y :=
      hy' n ((le_max_right _ _).trans hn) k
    have h2 (k : Fin 3) := (h1 n hn k).trans (h1 _ le_rfl k).symm
    rw [h.field_eq, h.field_eq]
    refine ⟨h2, ExactField.field_eq ?_ h2, (F n).dotProduct_self y fun h3 =>
      hpq (hN₁ n ((le_max_left _ _).trans hn)) hy (h.handles_subset n h3)⟩
    rw [h.isThinning.form_eq, h.isThinning.form_eq (max _ _)]
  · filter_upwards [eventually_ge_atTop N₁, P.tendsto_strength.eventually_ge_atTop 0] with n hn hr
    exact (h.isPathOn n (max s 1)).mono hr le_rfl (fun y hy => hpq (hN₁ n hn) hy) (le_max_left _ _)
      (lt_max_of_lt_right one_pos)

/-- **Holomorphic coordinates** in the page region. -/
theorem IsPlugSequence.isBoxAt_pageMap [IsManifold 𝓘(ℂ) ω S] (h : IsPlugSequence F A D P)
    {q : ℂ × S} (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) : P.IsBoxAt (F 0).pageMap q :=
  (h.isSteadyAt (.inl (.inl ((F 0).page.map_source hq)))).isBoxAt_discMap (F 0).isSmoothChart_page
    hq (h.eventually_isProductAt_page hq)

/-- **Holomorphic coordinates** outside the plug. -/
theorem IsPlugSequence.isBoxAt_backMap (h : IsPlugSequence F A D P) {q : ℂ × ℂ}
    (hq : (q.2, 2 - q.1.re) ∈ (F 0).back.source) : P.IsBoxAt (F 0).backMap q :=
  (h.isSteadyAt (.inl (.inr ((F 0).back.map_source hq)))).isBoxAt_discMap (F 0).isSmoothChart_back
    hq (h.eventually_isProductAt_back hq)

/-- **Points near the short orbit** are steady. -/
theorem IsPlugSequence.isSteadyAt_tubeMap (h : IsPlugSequence F A D P) {q : ℂ × ℂ}
    (hq : ‖q.2‖ < (F 0).short.radius) : P.IsSteadyAt D ((F 0).tubeMap q).2 := by
  refine h.isSteadyAt (.inr ⟨_, ?_, rfl⟩)
  have h1 := norm_exp_ofReal_mul_I (-(q.1.re * (F 0).short.rotation 0))
  push_cast at h1
  change ‖exp _ * q.2‖ < _
  rwa [norm_mul, h1, one_mul]

/-- **Holomorphic coordinates** near the short orbit. -/
theorem IsPlugSequence.isBoxAt_tubeMap (h : IsPlugSequence F A D P) {q : ℂ × ℂ}
    (hq : ‖q.2‖ < (F 0).short.radius) : P.IsBoxAt (F 0).tubeMap q := by
  have hT := h.isThinning
  refine (h.isSteadyAt_tubeMap hq).isBoxAt (κ := .refl ℂ)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.2) trivial (.of_forall fun n => ?_)
  obtain ⟨k, hk⟩ := (F n).short_rotation
  have h1 := (F n).toExactField.isBox_tube (F n).short (fun t => (hk t).trans (hk 0).symm)
    (F n).short_shear (F n).field_short q.1.re
  have h2 : (F 0).tubeMap = fun x : ℂ × ℂ => (x.1.im, (F n).short (-x.1.re,
      exp (-(x.1.re * (F n).short.rotation 0) * I) * x.2)) := by
    funext x
    rw [hT.rotation_eq, (hT.short_eq n).2]
    rfl
  rw [h.field_eq]
  refine ⟨_, ?_, ?_, h2 ▸ h1⟩
  · exact (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const)
  · refine ⟨(hT.short_eq n).1 ▸ hq, ?_⟩
    rw [sub_self, abs_zero]
    exact half_pos (F n).short.period_pos

end SeibergWitten.HeegaardPlug
