import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthNormal
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenusStability

/-!
# Births of a family are inserted births

Near a birth of a smooth family of functions on a closed three-manifold there are two times on
opposite sides whose members are joined by paths of Morse functions to two functions which differ
by a birth inserted in a chart. No normal form of the birth is used: in linear coordinates the
rescaled family is close to the model.

## Main results

* `IsBirthPoint.exists_isNormalBirth`: a chart and scales in which the family is normal;
* `IsBirthPoint.eventually_forall_nondegenerate`: near a birth time the birth is alone;
* `exists_isBirth_of_isBirthPoint`: the two Morse functions with an inserted birth.
-/

noncomputable section

open Set Filter Function Metric Module Canon.BirthJet Canon.BirthModel
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : ClosedOrientedManifold 3} {F : ℝ → M.carrier → ℝ} {t₀ : ℝ} {z : M.carrier}

/-- At a birth point there are a chart and scales in which the family is normal. -/
theorem IsBirthPoint.exists_isNormalBirth
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint 3 F t₀ z) :
    ∃ (s s' c κ : ℝ) (φ : OpenPartialHomeomorph M.carrier Space), s ^ 2 = 1 ∧ s' ^ 2 = 1 ∧ 0 < c ∧
      κ ≠ 0 ∧ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier ∧ z ∈ φ.source ∧ φ z = 0 ∧
      IsNormalBirth (fun q => c * F (t₀ + κ * q.1) (φ.symm q.2)) φ.target s s' := by
  obtain ⟨e, he, hze, hj⟩ := hb
  obtain ⟨s, s', c, κ, L, hs, hs', hc, hκ, hn⟩ := exists_isNormalBirth_of_isBirthJet e.open_target
    (contDiffOn_familyInChart hF he) (e.map_source hze) hj
  set S : Space ≃ₜ Space := (Homeomorph.addLeft (-e z)).trans L.symm.toHomeomorph
  have hS : ContDiff ℝ ∞ S := L.symm.contDiff.comp (contDiff_const.add contDiff_id)
  have hS' : ContDiff ℝ ∞ S.symm := by
    show ContDiff ℝ ∞ fun p => -(-e z) + L p
    fun_prop
  refine ⟨s, s', c, κ, e.transHomeomorph S, hs, hs', hc, hκ,
    transHomeomorph_mem_maximalAtlas_of_contDiff he S hS hS', by simpa using hze, by simp [S], ?_⟩
  convert hn using 2
  · simp [S, Homeomorph.addLeft]
  · ext p; simp [S, Homeomorph.addLeft]

/-- Near the time of a birth every other degenerate critical point is excluded. -/
theorem IsBirthPoint.eventually_forall_nondegenerate
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint 3 F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t₀) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 3) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t) x := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun t x =>
    (t, x) ≠ (t₀, z) → IsCriticalPoint (𝓡 3) (F t) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t) x) fun x _ => ?_).mono
    fun t ht x => ht x (mem_univ x)
  rcases eq_or_ne x z with rfl | hx
  · obtain ⟨e, he, hxe, hj⟩ := hb
    have hev := hj.eventually_eq (isOpen_univ.prod e.open_target) (contDiffOn_familyInChart hF he)
      ⟨trivial, e.map_source hxe⟩
    filter_upwards [(show Tendsto (fun r : ℝ × M.carrier => (r.1, e r.2)) (𝓝 (t₀, x))
        (𝓝 (t₀, e x)) from continuousAt_fst.prodMk
          ((e.continuousAt hxe).comp continuousAt_snd)).eventually hev,
      continuousAt_snd.eventually (e.open_source.mem_nhds hxe)] with r hr hre hne hc
    by_contra hn
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he hre).2 ⟨hc, hn⟩
    have h := hr v hv
    exact hne (Prod.ext (congrArg Prod.fst h :) (e.injOn hre hxe (congrArg Prod.snd h :)))
  · exact mem_of_superset ((isOpen_setOf_critical_imp_nondegenerate hF).mem_nhds (x := (t₀, x))
      (hnd x hx)) fun r hr _ => hr

/-- A function of a parameter and chart coordinates which vanishes outside a compact part of the
chart, extended by zero, is smooth. -/
theorem contMDiff_indicator_chart {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {X : ℝ × Space → ℝ}
    (hX : ContDiffOn ℝ ∞ X (univ ×ˢ ψ.target)) {K : Set Space} (hK : IsCompact K)
    (hKt : K ⊆ ψ.target) (h0 : ∀ m, ∀ p ∈ ψ.target, p ∉ K → X (m, p) = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × M.carrier => ψ.source.indicator (fun x => X (q.1, ψ x)) q.2 := by
  rintro ⟨m, x⟩
  by_cases hx : x ∈ ψ.source
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space) ∞
        (fun q : ℝ × M.carrier => (q.1, ψ q.2)) (m, x) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas hψ hx).comp (m, x)
        contMDiffAt_snd)
    refine ((hX.contDiffAt ((isOpen_univ.prod ψ.open_target).mem_nhds
      ⟨trivial, ψ.map_source hx⟩)).contMDiffAt.comp _ h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (ψ.open_source.mem_nhds hx)] with q hq
    exact indicator_of_mem hq _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcl : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKt)).isClosed
    have hxK : x ∉ ψ.symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hx (ψ.map_target (hKt hp))
    filter_upwards [continuousAt_snd.eventually (hcl.isOpen_compl.mem_nhds hxK)] with q hq
    by_cases hqs : q.2 ∈ ψ.source
    · rw [indicator_of_mem hqs]
      exact h0 _ _ (ψ.map_source hqs) fun h => hq ⟨_, h, ψ.left_inv hqs⟩
    · exact indicator_of_notMem hqs _

/-- A function which is `a` times a blend plus a constant in a chart, and elsewhere a member
without degenerate critical points, is Morse if the blend has none in the ball. -/
theorem isMorseFunction_of_eq_blend {ψ : OpenPartialHomeomorph M.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {f f₀ : M.carrier → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {K : Set Space} (hKt : K ⊆ ψ.target)
    (hout : ∀ x ∉ ψ.symm '' K, f =ᶠ[𝓝 x] f₀)
    (hout' : ∀ x ∉ ψ.symm '' K, IsCriticalPoint (𝓡 3) f₀ x →
      IsNondegenerateCriticalPoint (𝓡 3) f₀ x)
    {H : Space → ℝ} {a c : ℝ} (ha : a ≠ 0)
    (hin : ∀ p ∈ ψ.target, f (ψ.symm p) = a * H p + c)
    (hH : ∀ p ∈ K, fderiv ℝ H p = 0 → Injective (fderiv ℝ (fderiv ℝ H) p)) :
    IsMorseFunction (𝓡 3) f := by
  refine ⟨hf, fun x hx => ?_⟩
  by_cases hxK : x ∈ ψ.symm '' K
  swap
  · exact IsNondegenerateCriticalPoint.congr_of_eventuallyEq
      (hout' x hxK ((isCriticalPoint_iff_of_eventuallyEq (hout x hxK)).1 hx)) (hout x hxK)
  obtain ⟨p, hp, rfl⟩ := hxK
  have hs := ψ.map_target (hKt hp)
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f (ψ.symm p) :=
    (hf.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
  have hev : f ∘ (ψ.extend (𝓡 3)).symm =ᶠ[𝓝 p] fun q => a * H q + c :=
    eventually_of_mem (ψ.open_target.mem_nhds (hKt hp)) fun q hq => by simpa using hin q hq
  have hap : ψ.extend (𝓡 3) (ψ.symm p) = p := by simp [hKt hp]
  have hcd := contDiffAt_comp_extend_symm hψ hs BoundarylessManifold.isInteriorPoint h2
  rw [hap] at hcd
  replace hcd := hcd.congr_of_eventuallyEq hev.symm
  have hH2 : ContDiffAt ℝ 2 H p :=
    ((hcd.sub (contDiffAt_const (c := c))).const_smul a⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp; field_simp)
  have e1 : fderiv ℝ (f ∘ (ψ.extend (𝓡 3)).symm) =ᶠ[𝓝 p] fun q => a • fderiv ℝ H q := by
    filter_upwards [hev.eventuallyEq_nhds, hH2.eventually (by simp)] with q hq hd
    rw [hq.fderiv_eq]
    exact (((hd.differentiableAt (by simp)).hasFDerivAt.const_mul a).add_const c).fderiv
  have e2 : fderiv ℝ (fderiv ℝ (f ∘ (ψ.extend (𝓡 3)).symm)) p =
      a • fderiv ℝ (fderiv ℝ H) p := by
    rw [e1.fderiv_eq, fderiv_fun_const_smul
      (((hH2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))) a]
  have h0 : fderiv ℝ H p = 0 := by
    have := (isCriticalPoint_iff_fderiv_extend_eq_zero hψ hs
      BoundarylessManifold.isInteriorPoint h2).1 hx
    rw [hap, e1.self_of_nhds] at this
    exact (smul_eq_zero.1 this).resolve_left ha
  refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hψ hs
    BoundarylessManifold.isInteriorPoint h2).2 ⟨?_, fun u hu => ?_⟩ <;> rw [hap] at *
  · rw [e1.self_of_nhds]
    show a • fderiv ℝ H p = 0
    rw [h0, smul_zero]
  · refine (injective_iff_map_eq_zero _).1 (hH p hp h0) u (ContinuousLinearMap.ext fun v => ?_)
    have := hu v
    rw [e2] at this
    simpa [ha] using this

/-- Near a birth point there are two times on opposite sides whose members are joined by paths of
Morse functions to two functions differing by an inserted birth. -/
theorem exists_isBirth_of_isBirthPoint
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint 3 F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s s' a c : ℝ) (ψ : OpenPartialHomeomorph M.carrier Space) (G G' : M.carrier → ℝ)
      (t₁ t₂ : ℝ), |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsBirth G G' s s' a c ψ ∧ IsMorseFunction (𝓡 3) G ∧ IsMorseFunction (𝓡 3) G' ∧
      IsMorseFunction (𝓡 3) (F t₁) ∧ IsMorseFunction (𝓡 3) (F t₂) ∧
      (∀ U V, IsSplittingSet (F t₁) U → IsSplittingSet G V → IsFlowMovable 3 U V) ∧
      splittingGenus (F t₁) = splittingGenus G ∧
      (∀ U V, IsSplittingSet (F t₂) U → IsSplittingSet G' V → IsFlowMovable 3 U V) ∧
      splittingGenus (F t₂) = splittingGenus G' := by
  obtain ⟨s, s', A, κ, φ, hs, hs', hA, hκ, hφ, hzφ, hφz, hn⟩ := hb.exists_isNormalBirth hF
  set h : ℝ × Space → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  -- the three paths of parameters
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 0, 1)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 1, 1)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun m => (0, 1 - m, 1 - 2 * m)
  set Q : Set (ℝ × ℝ × ℝ) := γ₁ '' Icc 0 1 ∪ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)
  have hQ : IsCompact Q := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hQm : ∀ q ∈ Q, IsModel s s' q := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isModel_flat s s' m, isModel_height_zero s s' m, isModel_height s s' hm]
  have hQτ : ∀ q ∈ Q, q.2.2 ∈ Icc (-1 : ℝ) 1 := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;>
      simp only [γ₁, γ₂, γ₃, mem_Icc] at hm ⊢ <;> constructor <;> linarith [hm.1, hm.2]
  -- a small scale
  have hcont : Continuous fun d : ℝ => |κ| * |d| ^ 4 := by fun_prop
  obtain ⟨η, hη, hηnd⟩ := Metric.eventually_nhds_iff.1 (hb.eventually_forall_nondegenerate hF hnd)
  obtain ⟨d, ⟨hd, hblend⟩, hdδ, hdη⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hn.eventually_forall_blend hs hs' hQ hQm 512)).and
      (((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hδ)).and
        ((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη))
          |>.filter_mono nhdsWithin_le_nhds) |>.exists
  replace hd : 0 < d := hd
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ ∈ Icc (-1 : ℝ) 1, |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_le.2 hτ))
      (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψt : ψ.target = scale d ⁻¹' φ.target := rfl
  set K := closedBall (0 : Space) 512
  have hKt : K ⊆ ψ.target := fun p hp => hψt ▸ (hblend (γ₁ 0)
    (.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set X : ℝ × ℝ × ℝ → Space → ℝ := fun q p =>
    a * (blend s s' q.1 q.2.1 (rescaled h d q.2.2) p - rescaled h d q.2.2 p)
  set Φ : ℝ × ℝ × ℝ → M.carrier → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun x => X q (ψ x)) x
  have hX0 : ∀ q p, 368 ≤ ‖p‖ → X q p = 0 := fun q p hp => by
    have : cutoff p = 0 := cutoff_eq_zero (by nlinarith [norm_nonneg p])
    simp [X, blend, birthBump, blendCutoff_eq_zero hp, this]
  have hXK : ∀ q p, p ∉ K → X q p = 0 := fun q p hp => hX0 q p (by
    have : 512 < ‖p‖ := by simpa [K] using hp
    linarith)
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M.carrier => Φ (γ q.1) q.2 := by
    intro γ hγ
    refine ContMDiff.add ?_ (contMDiff_indicator_chart hψ (X := fun q => X (γ q.1) q.2) ?_
      (isCompact_closedBall _ _) hKt fun m p _ hp => hXK _ p hp)
    · exact hF.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2)).comp
        contMDiff_fst |>.prodMk contMDiff_snd)
    · have hr : ContDiffOn ℝ ∞ (fun q : ℝ × Space => rescaled h d (γ q.1).2.2 q.2)
          (univ ×ˢ ψ.target) := by
        unfold rescaled
        refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => ⟨trivial, hq.2⟩
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop))
            fun q _ => ⟨trivial, hn.zero_mem⟩
      have h1 := contDiff_blendCutoff
      have h2 := contDiff_flat s s'
      have h3 := contDiff_birthBump
      simp only [X, blend]
      fun_prop
  have hval : ∀ q, ∀ p ∈ ψ.target, Φ q (ψ.symm p) =
      a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) p + F (T q.2.2) z := fun q p hp => by
    have h0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
    simp only [Φ, indicator_of_mem (ψ.map_target hp), ψ.right_inv hp, X]
    rw [hψs, show F (T q.2.2) (φ.symm (scale d p)) =
      a * rescaled h d q.2.2 p + F (T q.2.2) z by
        simp only [rescaled, hh, a, T, h0]; field_simp; ring]
    ring
  have hmorse : ∀ q ∈ Q, IsMorseFunction (𝓡 3) (Φ q) := fun q hq => by
    refine isMorseFunction_of_eq_blend hψ ?_ hKt (f₀ := F (T q.2.2))
      (fun x hx => ?_) (fun x hx => ?_) ha.ne' (hval q) fun p hp => (hblend q hq p hp).2
    · exact (hsmooth (fun _ => q) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [Φ, add_eq_left]
      by_cases hys : y ∈ ψ.source
      · rw [indicator_of_mem hys]
        exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
      · exact indicator_of_notMem hys _
    · refine hηnd (lt_of_le_of_lt (hT _ (hQτ q hq)) hdη) x fun e => hx ⟨0, ?_, ?_⟩
      · simp [K]
      · rw [hψs, map_zero, ← hφz, φ.left_inv hzφ]
        exact (congrArg Prod.snd e).symm
  have hpath : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → γ '' Icc 0 1 ⊆ Q →
      ∀ U V, IsSplittingSet (Φ (γ 0)) U → IsSplittingSet (Φ (γ 1)) V →
        IsFlowMovable 3 U V ∧ splittingGenus (Φ (γ 0)) = splittingGenus (Φ (γ 1)) :=
    fun γ hγ hγQ U V hU hV => isFlowMovable_of_isSplittingSet_path (F := fun m => Φ (γ m))
      isPreconnected_Icc (hsmooth γ hγ) (fun m hm => hmorse _ (hγQ (mem_image_of_mem _ hm)))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hU hV
  have p₁ := hpath γ₁ (by fun_prop) subset_union_left
  have p₂ := hpath γ₂ (by fun_prop) (subset_union_left.trans subset_union_right)
  have p₃ := hpath γ₃ (by fun_prop) (subset_union_right.trans subset_union_right)
  have e1 : Φ (γ₁ 0) = F (T 1) := funext fun x => by simp [Φ, X, γ₁, blend]
  have e2 : Φ (γ₃ 1) = F (T (-1)) := funext fun x => by
    simp [Φ, X, γ₃, blend, show (1 : ℝ) - 2 = -1 by norm_num]
  have e3 : Φ (γ₂ 0) = Φ (γ₃ 0) := by simp [γ₂, γ₃]
  have m₁ := hmorse _ (.inl (mem_image_of_mem γ₁ (right_mem_Icc.2 zero_le_one)))
  have m₁₀ := hmorse _ (.inl (mem_image_of_mem γ₁ (left_mem_Icc.2 zero_le_one)))
  have m₂ := hmorse _ (.inr (.inl (mem_image_of_mem γ₂ (right_mem_Icc.2 zero_le_one))))
  have m₂₀ := hmorse _ (.inr (.inl (mem_image_of_mem γ₂ (left_mem_Icc.2 zero_le_one))))
  have m₃ := hmorse _ (.inr (.inr (mem_image_of_mem γ₃ (right_mem_Icc.2 zero_le_one))))
  obtain ⟨W, hW⟩ := m₂₀.exists_isSplittingSet
  obtain ⟨W₁, hW₁⟩ := m₁.exists_isSplittingSet
  obtain ⟨W₁₀, hW₁₀⟩ := m₁₀.exists_isSplittingSet
  obtain ⟨W₂, hW₂⟩ := m₂.exists_isSplittingSet
  obtain ⟨W₃, hW₃⟩ := m₃.exists_isSplittingSet
  refine ⟨s, s', a, F (T 1) z, ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200), Φ (γ₁ 1), Φ (γ₂ 1),
    T 1, T (-1), (hT 1 (by norm_num)).trans_lt hdδ, (hT (-1) (by norm_num)).trans_lt hdδ,
    by simp only [T]; nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))], ?_, m₁,
    m₂, e1 ▸ m₁₀, e2 ▸ m₃, fun U V hU hV => (p₁ U V (e1.symm ▸ hU) hV).1,
    e1 ▸ (p₁ W₁₀ W₁ hW₁₀ hW₁).2, fun U V hU hV => ?_, ?_⟩
  · have ho : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 200) := ψ.isOpen_inter_preimage isOpen_ball
    have hsrc : ∀ x, x ∈ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200)).source ↔
        x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
      rw [ψ.restr_source' _ ho]
      simp
    have hin : ∀ q x, x ∈ ψ.source → Φ q x =
        a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := fun q x hx => by
      simpa [ψ.left_inv hx] using hval q _ (ψ.map_source hx)
    refine ⟨hs, hs', ha, restr_mem_maximalAtlas' hψ ho, fun p hp => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
      have hpt : p ∈ ψ.target := hKt (by simp [K]; linarith)
      rw [OpenPartialHomeomorph.restr_target, ho.interior_eq]
      exact ⟨hpt, ψ.map_target hpt, by simpa [ψ.right_inv hpt] using hp'⟩
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₁, blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₂, blend, height, coeff, flat, birthBump,
        blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
      left
      ring
    · by_cases hxs : x ∈ ψ.source
      · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
          have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
          nlinarith)
        simp [Φ, γ₁, γ₂, indicator_of_mem hxs, X, blend, birthBump, hb0]
      · simp [Φ, γ₁, γ₂, indicator_of_notMem hxs]
  · exact ((p₃ W U (e3 ▸ hW) (e2.symm ▸ hU)).1.symm).trans (p₂ W V hW hV).1
  · rw [← e2, ← (p₂ W W₂ hW hW₂).2, e3]
    exact ((p₃ W W₃ (e3 ▸ hW) hW₃).2).symm

end Canon
