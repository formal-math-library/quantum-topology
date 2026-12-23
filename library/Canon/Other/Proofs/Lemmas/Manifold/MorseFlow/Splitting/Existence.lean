import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.StepTime
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basins
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence and deformation of cuts

If no orbit of a field with a strict Lyapunov function runs from outside a set `L` of zeros into
`L`, some cut of the field has exactly the zeros in `L` below it. In a continuous family of
pseudo-gradients of one Morse function without connections into the low critical points, the cuts
at the two ends are therefore moved into each other by flows: cuts persist for nearby parameters
and cuts of one field are unique up to flows.

## Main results

* `HasNoConnection.exists_isFlowCut`: the cut;
* `IsPseudoGradient.exists_isSplitting`: a splitting of a field without bad connections;
* `IsSplitting.isFlowMovable_of_family`: the two ends of a family.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The profile of a cut as a function of the time: constant outside `[-1, 1]`. -/
private def cutProfile (t : ℝ) : ℝ := smoothTransition ((t + 1) / 2) - 1 / 2

private theorem contDiff_cutProfile : ContDiff ℝ ∞ cutProfile :=
  (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub contDiff_const

private theorem cutProfile_of_le {t : ℝ} (ht : t ≤ -1) : cutProfile t = -(1 / 2) := by
  rw [cutProfile, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

private theorem cutProfile_of_ge {t : ℝ} (ht : 1 ≤ t) : cutProfile t = 1 / 2 := by
  rw [cutProfile, smoothTransition.one_of_one_le (by linarith)]
  norm_num

private theorem eq_zero_of_cutProfile {t : ℝ} (h : cutProfile t = 0) : t = 0 := by
  rcases le_or_gt t (-1) with h1 | h1
  · rw [cutProfile_of_le h1] at h; norm_num at h
  rcases le_or_gt 1 t with h2 | h2
  · rw [cutProfile_of_ge h2] at h; norm_num at h
  have h3 := smoothTransition_strictMonoOn.injOn (x₁ := (t + 1) / 2) (x₂ := 1 / 2)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
    (by rw [smoothTransition_half]; exact sub_eq_zero.1 h)
  linarith

private theorem hasDerivAt_cutProfile : HasDerivAt cutProfile 1 0 := by
  have h : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2
  have h2 := (smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h (by norm_num)).sub_const (1 / 2)
  exact h2.congr_deriv (by norm_num)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M}

/-- A set of zeros into which nothing connects from outside lies below a cut which increases
along the flow, the other zeros above it; near every zero the cut is constant, of absolute value
`1 / 2`. -/
theorem HasNoConnection.exists_isFlowCut {L : Set M} {g : M → ℝ}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) (hZ : {p | X p = 0}.Finite) (hg : Continuous g)
    (hmono : ∀ x, X x ≠ 0 → StrictMono fun t => g (φ t x)) (hno : HasNoConnection X φ L) :
    ∃ h, IsFlowCut X h ∧ (∀ p, X p = 0 → (h p < 0 ↔ p ∈ L)) ∧
      (∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x)) ∧
      ∀ p, X p = 0 → |h p| = 1 / 2 ∧ h =ᶠ[𝓝 p] fun _ => h p := by
  classical
  have hψ : IsLyapunovFlow φ g {p | X p = 0} := ⟨hφ.continuous, hφ.map_zero, hφ.map_add, hg, hZ,
    fun p hp t => hφ.eq_self_of_field_eq_zero hX hp t, hmono⟩
  set ψr : ℝ → M → M := fun t => φ (-t) with hψr
  set K : Set M := {p | X p = 0} ∩ L
  set K' : Set M := {p | X p = 0} \ L
  have hK : K ∪ K' = {p | X p = 0} := inter_union_sdiff _ _
  have hK' : K' ∪ K = {p | X p = 0} := (union_comm _ _).trans hK
  set A := basin φ K
  set B := basin ψr K'
  have hd : Disjoint A B := disjoint_left.2 fun x ⟨b, hb, hbl⟩ ⟨a, ha, hal⟩ =>
    hno x a b ha.1 hb.1 ha.2 hb.2
      (by simpa [hψr, comp_def] using hal.comp tendsto_neg_atBot_atTop) hbl
  have hrr : (fun t => ψr (-t)) = φ := by simp [hψr]
  have hd' : Disjoint B (basin (fun t => ψr (-t)) K) := hrr ▸ hd.symm
  have hAc : IsClosed A := hψ.isClosed_basin hK hd
  have hBc : IsClosed B := hψ.reverse.isClosed_basin hK' hd'
  set D : Set M := (A ∪ B)ᶜ
  have hDo : IsOpen D := (hAc.union hBc).isOpen_compl
  have hDm : ∀ x ∈ D, ∀ t, φ t x ∈ D := by
    rintro x hx t (h | h)
    · exact hx (Or.inl (by simpa [hφ.neg_apply] using hψ.mem_basin_flow h (-t)))
    · exact hx (Or.inr (by
        have : ψr t (φ t x) ∈ B := hψ.reverse.mem_basin_flow h t
        simpa only [hψr, hφ.neg_apply] using this))
  obtain ⟨g₀, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n) (n := (⊤ : ℕ∞))
    hBc hAc hd.symm
  obtain ⟨U₀, hU₀, hBU₀, hUg0⟩ := mem_nhdsSet_iff_exists.1 hg0
  obtain ⟨U₁, hU₁, hAU₁, hUg1⟩ := mem_nhdsSet_iff_exists.1 hg1
  have hfwd : ∀ C, IsCompact C → C ⊆ D → ∀ U, IsOpen U → B ⊆ U →
      ∃ R, ∀ u, R ≤ u → ∀ x ∈ C, φ u x ∈ U := fun C hC hCD U hU hBU =>
    hψ.exists_time_mapsTo hK hd hC (disjoint_left.2 fun x hx h => hCD hx (Or.inl h)) hU hBU
  have hbwd : ∀ C, IsCompact C → C ⊆ D → ∀ U, IsOpen U → A ⊆ U →
      ∃ R, ∀ u, R ≤ u → ∀ x ∈ C, φ (-u) x ∈ U := fun C hC hCD U hU hAU =>
    hψ.reverse.exists_time_mapsTo hK' hd' hC (disjoint_left.2 fun x hx h => hCD hx (Or.inr h)) hU
      (hrr.symm ▸ hAU)
  obtain ⟨τ, hτ, hflow⟩ := hφ.exists_time_of_step g₀.contMDiff hDo fun C hC hCD => by
    obtain ⟨R₀, hR₀⟩ := hfwd C hC hCD U₀ hU₀ hBU₀
    obtain ⟨R₁, hR₁⟩ := hbwd C hC hCD U₁ hU₁ hAU₁
    exact ⟨max R₀ R₁, fun x hx u hu => ⟨hUg0 (hR₀ u ((le_max_left _ _).trans hu) x hx),
      hUg1 (hR₁ u ((le_max_right _ _).trans hu) x hx)⟩⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hAc.isCompact hBc.isCompact hd
  have hclU : Disjoint (closure U) B := (hUV.closure_left hV).mono_right hBV
  set F := frontier U
  have hFc : IsCompact F := isClosed_frontier.isCompact
  have hFD : F ⊆ D := by
    rintro x hx (h | h)
    · exact (hU.frontier_eq ▸ hx : x ∈ closure U \ U).2 (hAU h)
    · exact disjoint_left.1 hclU (frontier_subset_closure hx) h
  have hcross : ∀ x ∈ D, ∃ t, φ t x ∈ F := by
    intro x hx
    obtain ⟨R₀, hR₀⟩ := hfwd {x} isCompact_singleton (singleton_subset_iff.2 hx) _
      isClosed_closure.isOpen_compl fun y hy h => disjoint_left.1 hclU h hy
    obtain ⟨R₁, hR₁⟩ := hbwd {x} isCompact_singleton (singleton_subset_iff.2 hx) U hU hAU
    obtain ⟨t, ht⟩ := (nonempty_frontier_iff (s := (fun t => φ t x) ⁻¹' U)).2
      ⟨⟨-R₁, hR₁ R₁ le_rfl x rfl⟩, fun h =>
        hR₀ R₀ le_rfl x rfl (subset_closure (by simpa using h.ge (mem_univ R₀)))⟩
    exact ⟨t, (hψ.continuous_orbit x).frontier_preimage_subset U ht⟩
  obtain ⟨c, hc⟩ := hFc.exists_bound_of_continuousOn (hτ.continuousOn.mono hFD)
  simp only [norm_eq_abs, abs_le] at hc
  have hnearA : ∀ x₀ ∈ A, ∀ᶠ x in 𝓝 x₀, x ∈ D → τ x ≤ -1 := by
    intro x₀ hx₀
    have hS : Disjoint (φ (-(c + 1)) '' F) A := disjoint_left.2 fun _ ⟨y, hy, e⟩ h =>
      hDm y (hFD hy) (-(c + 1)) (Or.inl (e ▸ h))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => disjoint_left.1
      (hψ.disjoint_closure_orbit hK hd (hFc.image (hψ.continuous_apply _)) hS) h hx₀] with x hxW hx
    by_contra! hlt
    obtain ⟨t, ht⟩ := hcross x hx
    have hle := (hc _ ht).2
    rw [hflow x hx] at hle
    refine hxW (subset_closure ⟨c + 1 - t, by linarith, _, ⟨_, ht, rfl⟩, ?_⟩)
    rw [← hφ.map_add, ← hφ.map_add, show c + 1 - t + -(c + 1) + t = 0 by ring, hφ.map_zero]
  have hnearB : ∀ x₀ ∈ B, ∀ᶠ x in 𝓝 x₀, x ∈ D → 1 ≤ τ x := by
    intro x₀ hx₀
    have hS : Disjoint (φ (c + 1) '' F) B := disjoint_left.2 fun _ ⟨y, hy, e⟩ h =>
      hDm y (hFD hy) (c + 1) (Or.inr (e ▸ h))
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => disjoint_left.1
      (hψ.reverse.disjoint_closure_orbit hK' hd' (hFc.image (hψ.continuous_apply _)) hS) h hx₀]
      with x hxW hx
    by_contra! hlt
    obtain ⟨t, ht⟩ := hcross x hx
    have hle := (hc _ ht).1
    rw [hflow x hx] at hle
    refine hxW (subset_closure ⟨t + (c + 1), by linarith, _, ⟨_, ht, rfl⟩, ?_⟩)
    show φ (-(t + (c + 1))) (φ (c + 1) (φ t x)) = x
    rw [← hφ.map_add, ← hφ.map_add, show -(t + (c + 1)) + (c + 1) + t = 0 by ring, hφ.map_zero]
  let h : M → ℝ := fun x => if x ∈ A then -(1 / 2) else if x ∈ B then 1 / 2 else cutProfile (τ x)
  have hhD : ∀ x ∈ D, h x = cutProfile (τ x) := fun x hx => by
    simp only [D, mem_compl_iff, mem_union, not_or] at hx
    simp [h, hx.1, hx.2]
  have hhA : ∀ x ∈ A, h x = -(1 / 2) := fun x hx => by simp [h, hx]
  have hhB : ∀ x ∈ B, h x = 1 / 2 := fun x hx => by simp [h, hx, disjoint_right.1 hd hx]
  have hconstA : ∀ x₀ ∈ A, h =ᶠ[𝓝 x₀] fun _ => h x₀ := fun x₀ hx₀ => by
    filter_upwards [hnearA x₀ hx₀,
      hBc.isOpen_compl.mem_nhds (disjoint_left.1 hd hx₀)] with y hy hyB
    rw [hhA x₀ hx₀]
    by_cases hyA : y ∈ A
    · exact hhA y hyA
    · rw [hhD y (fun h => h.elim hyA hyB), cutProfile_of_le (hy fun h => h.elim hyA hyB)]
  have hconstB : ∀ x₀ ∈ B, h =ᶠ[𝓝 x₀] fun _ => h x₀ := fun x₀ hx₀ => by
    filter_upwards [hnearB x₀ hx₀,
      hAc.isOpen_compl.mem_nhds (disjoint_right.1 hd hx₀)] with y hy hyA
    rw [hhB x₀ hx₀]
    by_cases hyB : y ∈ B
    · exact hhB y hyB
    · rw [hhD y (fun h => h.elim hyA hyB), cutProfile_of_ge (hy fun h => h.elim hyA hyB)]
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := by
    intro x
    by_cases hxA : x ∈ A
    · exact contMDiffAt_const.congr_of_eventuallyEq (hconstA x hxA)
    by_cases hxB : x ∈ B
    · exact contMDiffAt_const.congr_of_eventuallyEq (hconstB x hxB)
    · have hx : x ∈ D := fun h => h.elim hxA hxB
      exact (contDiff_cutProfile.contMDiff.contMDiffAt.comp x
        (hτ.contMDiffAt (hDo.mem_nhds hx))).congr_of_eventuallyEq
        (Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ D from hDo.mem_nhds hx) hhD)
  refine ⟨h, ⟨hsm, fun x hx => ?_⟩, fun p hp => ?_, fun x => ?_, fun p hp => ?_⟩
  · have hxD : x ∈ D := fun h' => by
      rcases h' with h' | h'
      · rw [hhA x h'] at hx; norm_num at hx
      · rw [hhB x h'] at hx; norm_num at hx
    rw [hhD x hxD] at hx
    have hd1 := hφ.hasDerivAt_comp (hsm.mdifferentiable (by simp)) x 0
    have e : (fun s => h (φ s x)) = cutProfile := funext fun s => by
      rw [hhD _ (hDm x hxD s), hflow x hxD, eq_zero_of_cutProfile hx, zero_add]
    rw [e, hφ.map_zero] at hd1
    rw [hd1.unique hasDerivAt_cutProfile]
    exact one_pos
  · by_cases hpL : p ∈ L
    · simp [hhA p (hψ.subset_basin inter_subset_left ⟨hp, hpL⟩), hpL]
    · have : p ∈ B := hψ.reverse.subset_basin sdiff_subset ⟨hp, hpL⟩
      simp [hhB p this, hpL]
  · by_cases hxD : x ∈ D
    · have hd1 := hφ.hasDerivAt_comp (hsm.mdifferentiable (by simp)) x 0
      have e : (fun s => h (φ s x)) = fun s => cutProfile (τ x + s) := funext fun s => by
        rw [hhD _ (hDm x hxD s), hflow x hxD]
      rw [e, hφ.map_zero] at hd1
      rw [← hd1.deriv]
      refine Monotone.deriv_nonneg (fun s t hst => ?_)
      exact sub_le_sub_right (smoothTransition.monotone (by linarith)) _
    · have hc : h =ᶠ[𝓝 x] fun _ => h x := (not_not.1 hxD).elim (hconstA x) (hconstB x)
      have h0 : differential (𝓡 n) 𝓘(ℝ, ℝ) h x = 0 := hc.mfderiv_eq.trans mfderiv_const
      rw [h0]
      exact le_rfl
  · by_cases hpL : p ∈ L
    · have hA' : p ∈ A := hψ.subset_basin inter_subset_left ⟨hp, hpL⟩
      exact ⟨by rw [hhA p hA']; norm_num, hconstA p hA'⟩
    · have hB' : p ∈ B := hψ.reverse.subset_basin sdiff_subset ⟨hp, hpL⟩
      exact ⟨by rw [hhB p hB']; norm_num, hconstB p hB'⟩

namespace IsPseudoGradient

variable {f : M → ℝ}

/-- The function increases strictly along the orbits which are not constant. -/
theorem isLyapunovFlow (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 n) f)
    (hφ : IsFlowOf φ X) : IsLyapunovFlow φ f {p | X p = 0} where
  continuous := hφ.continuous
  map_zero := hφ.map_zero
  map_add := hφ.map_add
  continuous_height := hf.1.continuous
  finite := by simpa only [hX.eq_zero_iff] using hf.finite_setOf_isCriticalPoint
  fixed p hp t := hφ.eq_self_of_field_eq_zero hX.contMDiff_field hp t
  strictMono x hx := hX.strictMono_height hφ hf.1 fun h => hx (hX.eq_zero x h)

/-- Cuts of a pseudo-gradient dividing its zeros in the same way are moved into each other. -/
theorem isFlowMovable (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 n) f) {h h' : M → ℝ}
    (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hz : ∀ p, IsCriticalPoint (𝓡 n) f p → (h p < 0 ↔ h' p < 0)) :
    IsFlowMovable n {x | h x < 0} {x | h' x < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hψ := hX.isLyapunovFlow hf hφ
  refine hh.isFlowMovable hX.contMDiff_field hφ (fun x => ?_) (fun x => hψ.exists_tendsto x) hh'
    fun p hp => hz p (hX.eq_zero_iff.1 hp)
  obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
  exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩

end IsPseudoGradient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- A pseudo-gradient without connections into the low critical points has a splitting. -/
theorem IsPseudoGradient.exists_isSplitting {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M}
    (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 3) f) (hφ : IsFlowOf φ X)
    (hno : HasNoConnection X φ {p | IsLowCritical f p}) : ∃ h, IsSplitting f X h := by
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨h, hh, hz, -, -⟩ := hno.exists_isFlowCut hX.contMDiff_field hφ hψ.finite
    hψ.continuous_height hψ.strictMono
  exact ⟨h, hX, hh, fun p hp => hz p (hX.eq_zero p hp)⟩

/-- The splittings at the ends of a continuous family of pseudo-gradients without connections into
the low critical points are moved into each other. -/
theorem IsSplitting.isFlowMovable_of_family (hf : IsMorseFunction (𝓡 3) f)
    {V : ℝ → M → EuclideanSpace ℝ (Fin 3)}
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, IsPseudoGradient f (V u))
    (hcont : Continuous fun q : ℝ × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡 3) M))
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → M → M, IsFlowOf φ (V u) →
      HasNoConnection (V u) φ {p | IsLowCritical f p})
    {h₀ h₁ : M → ℝ} (hs₀ : IsSplitting f (V 0) h₀) (hs₁ : IsSplitting f (V 1) h₁) :
    IsFlowMovable 3 {x | h₀ x < 0} {x | h₁ x < 0} := by
  have hone : ∀ {u : ℝ} {h h' : M → ℝ}, IsSplitting f (V u) h → IsSplitting f (V u) h' →
      IsFlowMovable 3 {x | h x < 0} {x | h' x < 0} := fun hh hh' =>
    hh.pseudoGradient.isFlowMovable hf hh.cut hh'.cut fun p hp =>
      (hh.neg_iff p hp).trans (hh'.neg_iff p hp).symm
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : M → ℝ,
      ∀ᶠ v in 𝓝[Icc 0 1] u, IsSplitting f (V v) k := by
    intro u hu
    obtain ⟨φ, hφ⟩ := exists_isFlowOf (hV u hu).contMDiff_field
    obtain ⟨k, hk⟩ := (hV u hu).exists_isSplitting hf hφ (hno u hu φ hφ)
    have hc : Continuous fun q : ℝ × M => differential (𝓡 3) 𝓘(ℝ, ℝ) k q.2 (V q.1 q.2) :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
        ((hk.cut.contMDiff.continuous_tangentMap (by simp)).comp hcont)
    refine ⟨k, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hk.cut.eventually_of_continuous (V := V) hc),
      self_mem_nhdsWithin] with v hcut hv using ⟨hV v hv, hcut, hk.neg_iff⟩
  set P : ℝ → Prop := fun u => ∀ h, IsSplitting f (V u) h →
    IsFlowMovable 3 {x | h₀ x < 0} {x | h x < 0}
  choose! k hk using hnear
  have hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝[Icc 0 1] u, (P u → P v) ∧ (P v → P u) := by
    intro u hu
    have hku := (hk u hu).self_of_nhdsWithin hu
    filter_upwards [hk u hu] with v hv
    exact ⟨fun hPu h hh => (hPu _ hku).trans (hone hv hh),
      fun hPv h hh => (hPv _ hv).trans (hone hku hh)⟩
  have h0 : P 0 := fun h hh => hone hs₀ hh
  exact (isPreconnected_Icc.induction₂' (fun u v => P u → P v)
    (fun u hu => hP u hu) (fun u v w _ _ _ a b => b ∘ a) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) h0 h₁ hs₁

end Canon
