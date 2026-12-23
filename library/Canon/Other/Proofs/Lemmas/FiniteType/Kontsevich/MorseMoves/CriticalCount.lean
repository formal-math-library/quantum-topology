import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Window
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The number of critical points along Morse moves

The number of critical points of the height in one period does not change along a Morse
deformation, and a change of the height inside a window changes it by the change inside the
window. In particular an inserted zigzag adds two.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ}

/-- A periodic function has as many zeros in each period. -/
lemma ncard_zeros_Ico {g : ℝ → ℝ} (hg : Periodic g 1) (a : ℝ) :
    {s ∈ Ico a (a + 1) | g s = 0}.ncard = {s ∈ Ico (0 : ℝ) 1 | g s = 0}.ncard := by
  have hfr : ∀ s, g (Int.fract s) = g s := fun s => by
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ)]
    exact hg.sub_int_mul_eq ⌊s⌋
  refine ncard_congr (fun s _ => Int.fract s)
    (fun s hs => ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rw [hfr]; exact hs.2⟩) ?_ ?_
  · intro s t hs ht e
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
    obtain ⟨⟨s₀, s₁⟩, -⟩ := hs
    obtain ⟨⟨t₀, t₁⟩, -⟩ := ht
    have h₁ : (-1 : ℝ) < k := by linarith
    have h₂ : (k : ℝ) < 1 := by linarith
    norm_cast at h₁ h₂
    obtain rfl : k = 0 := by omega
    simpa [sub_eq_zero] using hk
  · intro y hy
    obtain ⟨⟨y₀, y₁⟩, hy0⟩ := hy
    refine ⟨y + (-⌊y - a⌋ : ℤ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · push_cast; linarith [Int.floor_le (y - a)]
    · push_cast; linarith [Int.lt_floor_add_one (y - a)]
    · rw [← hfr, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨y₀, y₁⟩, hy0]
    · rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨y₀, y₁⟩]

/-- In a smooth family of periodic functions with simple zeros the number of zeros in a period is
locally constant. -/
theorem eventually_ncard_zeros_eq {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (uncurry g))
    {U : Set ℝ} (hper : ∀ u ∈ U, Periodic (g u) 1)
    (hsimple : ∀ u ∈ U, ∀ s, g u s = 0 → deriv (g u) s ≠ 0) {u₀ : ℝ} (hu₀ : u₀ ∈ U) :
    ∀ᶠ u in 𝓝[U] u₀,
      {s ∈ Ico (0 : ℝ) 1 | g u s = 0}.ncard = {s ∈ Ico (0 : ℝ) 1 | g u₀ s = 0}.ncard := by
  have hsm : ∀ u, ContDiff ℝ ∞ (g u) := fun u => hg.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ u, Differentiable ℝ (g u) := fun u => (hsm u).differentiable (by simp)
  have hdg : Continuous fun p : ℝ × ℝ => deriv (g p.1) p.2 := by
    have : (fun p : ℝ × ℝ => deriv (g p.1) p.2) =
        fun p => fderiv ℝ (uncurry g) p ((0 : ℝ), (1 : ℝ)) := funext fun p =>
      (HasFDerivAt.comp_hasDerivAt (l := uncurry g) (f := fun t : ℝ => (p.1, t)) p.2
        ((hg.differentiable (by simp) p).hasFDerivAt :
          HasFDerivAt (uncurry g) (fderiv ℝ (uncurry g) p) (p.1, p.2))
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
    rw [this]
    exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  -- start a period at an ordinary point
  obtain ⟨a, ha'⟩ : ∃ a, g u₀ a ≠ 0 := by
    obtain ⟨b, hb, hb'⟩ := ((Ioo_infinite zero_lt_one).sdiff
      (finite_zeros (a := 0) (b := 1) (hd u₀) fun s _ => hsimple u₀ hu₀ s)).nonempty
    exact ⟨b, fun h => hb' ⟨Ioo_subset_Icc_self hb, h⟩⟩
  set S := {s ∈ Icc a (a + 1) | g u₀ s = 0}
  have hS : S.Finite := finite_zeros (hd u₀) fun s _ => hsimple u₀ hu₀ s
  -- small disjoint intervals around the zeros, with non-zero slope for nearby members
  obtain ⟨δ, hδ, hsep, hin, hslope⟩ : ∃ δ > 0, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ < |x - y|) ∧
      (∀ x ∈ S, a + δ < x ∧ x < a + 1 - δ) ∧ ∀ x ∈ S, ∀ u, dist u u₀ < δ → ∀ s, dist s x ≤ δ → deriv
          (g u) s ≠ 0 := by
    have h₁ : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ < |x - y| :=
      hS.eventually_all.2 fun x _ => hS.eventually_all.2 fun y _ => eventually_imp_distrib_left.2
        fun hne => (continuous_const.mul continuous_id).continuousAt.eventually
          (eventually_lt_nhds (by simp [sub_ne_zero.2 hne]))
    have h₂ : ∀ x ∈ S, ∀ᶠ δ in 𝓝 (0 : ℝ),
        ∀ u, dist u u₀ < δ → ∀ s, dist s x ≤ δ → deriv (g u) s ≠ 0 := by
      intro x hx
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
        (hdg.continuousAt.eventually_ne (hsimple u₀ hu₀ x hx.2 : deriv (g u₀) x ≠ 0)
          (x := (u₀, x)))
      filter_upwards [eventually_lt_nhds hε] with δ hδ u hu s hs
      exact h (y := (u, s)) (max_lt (hu.trans hδ) (hs.trans_lt hδ))
    have h₃ : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ S, a + δ < x ∧ x < a + 1 - δ :=
      hS.eventually_all.2 fun x hx => by
        have l : a < x := hx.1.1.lt_of_ne fun e => ha' (e ▸ hx.2)
        have l' : x < a + 1 := hx.1.2.lt_of_ne fun e =>
          ha' ((hper u₀ hu₀ a).symm.trans (e ▸ hx.2))
        filter_upwards [eventually_lt_nhds (show (0 : ℝ) < x - a by linarith),
          eventually_lt_nhds (show (0 : ℝ) < a + 1 - x by linarith)] with δ h h'
        constructor <;> linarith
    obtain ⟨δ, ⟨h, h₄, h'⟩, hpos⟩ := (((h₁.and (h₃.and (hS.eventually_all.2 h₂))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨δ, hpos, h, h₄, h'⟩
  set C := Icc a (a + 1) \ ⋃ x ∈ S, Ioo (x - δ) (x + δ)
  have hC : IsCompact C := isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hfar : ∀ᶠ u in 𝓝 u₀, ∀ s ∈ C, g u s ≠ 0 :=
    hC.eventually_forall_of_forall_eventually fun s hs =>
      (hg.continuous.continuousAt (x := (u₀, s))).eventually_ne fun h0 =>
        hs.2 (mem_biUnion (x := s) ⟨hs.1, h0⟩ ⟨by linarith, by linarith⟩)
  have hzero₀ : ∀ x ∈ S, ∀ s ∈ Icc (x - δ) (x + δ), g u₀ s = 0 → s = x := by
    intro x hx s hs h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    all_goals
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero h (hd u₀).continuous.continuousOn
        (by simp [h0, hx.2])
      exact hslope x hx u₀ (by simpa using hδ) z
        (by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hz.1, hz.2, hs.1, hs.2]) hz0
  have hends : ∀ x ∈ S, g u₀ (x - δ) * g u₀ (x + δ) < 0 := by
    intro x hx
    have := mul_pos_neg_one_pow_card (f := g u₀) (a := x - δ) (b := x + δ) (by linarith) (hd u₀)
      {x} (fun s hs => ⟨fun h => by simp [hzero₀ x hx s hs h],
        fun h => by rw [Finset.mem_singleton.1 h]; exact hx.2⟩)
      (by simp [hδ]) (by simpa using hsimple u₀ hu₀ x hx.2)
    simpa using this
  have hnear : ∀ᶠ u in 𝓝[U] u₀, u ∈ U ∧ dist u u₀ < δ ∧ (∀ s ∈ C, g u s ≠ 0) ∧ g u a ≠ 0 ∧
      ∀ x ∈ S, g u (x - δ) * g u (x + δ) < 0 := by
    have hc : ∀ s, Continuous fun u => g u s := fun s =>
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    refine eventually_mem_nhdsWithin.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine (Eventually.and (Metric.ball_mem_nhds u₀ hδ) (hfar.and
      (((hc a).continuousAt.eventually_ne ha').and (hS.eventually_all.2 fun x hx =>
        ((hc _).mul (hc _)).continuousAt.eventually_lt continuousAt_const (hends x hx)))))
  filter_upwards [hnear] with u ⟨hu, hdist, hfaru, hau, hendu⟩
  rw [← ncard_zeros_Ico (hper u hu) a, ← ncard_zeros_Ico (hper u₀ hu₀) a]
  have hIcc : ∀ v ∈ U, g v a ≠ 0 →
      {s ∈ Ico a (a + 1) | g v s = 0} = {s ∈ Icc a (a + 1) | g v s = 0} := fun v hv hv0 => by
    ext s
    refine ⟨fun h => ⟨Ico_subset_Icc_self h.1, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2.lt_of_ne ?_⟩, h.2⟩⟩
    rintro rfl
    exact hv0 ((hper v hv a).symm.trans h.2)
  rw [hIcc u hu hau, hIcc u₀ hu₀ ha']
  have hex : ∀ s ∈ {s ∈ Icc a (a + 1) | g u s = 0}, ∃ x ∈ S, s ∈ Ioo (x - δ) (x + δ) := by
    intro s hs
    by_contra h
    push Not at h
    exact hfaru s ⟨hs.1, fun hmem => by
      obtain ⟨x, hx, hxs⟩ := mem_iUnion₂.1 hmem
      exact h x hx hxs⟩ hs.2
  refine ncard_congr (fun s hs => (hex s hs).choose) (fun s hs => (hex s hs).choose_spec.1) ?_ ?_
  · intro s t hs ht e
    obtain ⟨hx, hs'⟩ := (hex s hs).choose_spec
    have ht' := (hex t ht).choose_spec.2
    rw [← e] at ht'
    set x := (hex s hs).choose
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    all_goals
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero h (hd u).continuous.continuousOn
        (by simp [hs.2, ht.2])
      exact hslope x hx u hdist z (by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hz.1, hz.2, hs'.1, hs'.2, ht'.1, ht'.2]) hz0
  · intro x hx
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioo (x - δ) (x + δ), g u z = 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul (hendu x hx).ne) with h | h
      · exact intermediate_value_Ioo (by linarith) (hd u).continuous.continuousOn
          ⟨h, (neg_iff_pos_of_mul_neg (hendu x hx)).1 h⟩
      · exact intermediate_value_Ioo' (by linarith) (hd u).continuous.continuousOn
          ⟨(pos_iff_neg_of_mul_neg (hendu x hx)).1 h, h⟩
    obtain ⟨h₁, h₂⟩ := hin x hx
    have hzm : z ∈ {s ∈ Icc a (a + 1) | g u s = 0} :=
      ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hz0⟩
    refine ⟨z, hzm, ?_⟩
    obtain ⟨hy, hz'⟩ := (hex z hzm).choose_spec
    by_contra hne
    have := hsep _ hy x hx hne
    rw [lt_abs] at this
    rcases this with h | h <;> linarith [hz.1, hz.2, hz'.1, hz'.2]

/-- The number of critical points on each component does not change along a Morse deformation. -/
theorem MorseDeformation.ncard_critical_eq {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : MorseDeformation γ γ') (i : Fin n) :
    {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ i) s = 0}.ncard =
      {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ' i) s = 0}.ncard := by
  obtain ⟨H, hs, hH, he⟩ := h
  set g : ℝ → ℝ → ℝ := fun u s => deriv (height ∘ H i u) s with hg
  have hgs : ContDiff ℝ ∞ (uncurry g) := by
    have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => H i p.1 p.2 2 :=
      contDiff_euclidean.1 (hs i) 2
    have : uncurry g =
        fun p => fderiv ℝ (fun p : ℝ × ℝ => H i p.1 p.2 2) p ((0 : ℝ), (1 : ℝ)) := funext fun p =>
      (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => H i p.1 p.2 2)
        (f := fun t : ℝ => (p.1, t)) p.2
        ((hh.differentiable (by simp) p).hasFDerivAt :
          HasFDerivAt (fun p : ℝ × ℝ => H i p.1 p.2 2)
            (fderiv ℝ (fun p : ℝ × ℝ => H i p.1 p.2 2) p) (p.1, p.2))
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
    rw [this]
    exact (hh.fderiv_right (m := (∞ : WithTop ℕ∞)) le_rfl).clm_apply contDiff_const
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, Periodic (g u) 1 := fun u hu t => by
    simp only [hg]
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext fun x => congrArg height ((hH u hu).periodic i x))
  have hloc : IsLocallyConstant fun u : Icc (0 : ℝ) 1 =>
      {s ∈ Ico (0 : ℝ) 1 | g u s = 0}.ncard := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    have := eventually_ncard_zeros_eq hgs hper (fun u hu s => (hH u hu).morse i s) u₀.2
    rwa [nhdsWithin_eq_map_subtype_coe u₀.2, eventually_map] at this
  have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  simpa [hg, he i] using hloc.apply_eq_of_preconnectedSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)

/-- A change of the height inside a window changes the number of critical points by the change
inside the window. -/
theorem ncard_critical_replaceHeight {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}
    {a b : ℝ} {J : Set ℝ} {G : ℝ → ℝ} (hγ : IsMorseCurves γ) (hW : IsWindow γ i a b J)
    (hG : IsWindowHeight γ i a b J G) (hM : IsMorseCurves (Kontsevich.replaceHeight γ i G)) :
    {s ∈ Ico (0 : ℝ) 1 | deriv G s = 0}.ncard +
        {s ∈ Icc a b | deriv (height ∘ γ i) s = 0}.ncard =
      {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ i) s = 0}.ncard +
        {s ∈ Icc a b | deriv G s = 0}.ncard := by
  set out := {s ∈ Ioo b (a + 1) | deriv (height ∘ γ i) s = 0}
  have hper : Periodic (height ∘ γ i) 1 := fun t => congrArg height (hγ.periodic i t)
  have hh : ContDiff ℝ ∞ (height ∘ γ i) := contDiff_euclidean.1 (hγ.smooth i) 2
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp)
  have hdper : ∀ {f : ℝ → ℝ}, Periodic f 1 → Periodic (deriv f) 1 := fun {f} hf t => by
    rw [← deriv_comp_add_const, funext hf]
  have hfin : out.Finite :=
    (finite_zeros (a := b) (b := a + 1) (hd hh) fun s _ => hγ.morse i s).subset
      fun s hs => ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
  have hfG := finite_zeros (a := a) (b := b) (hd hG.smooth) fun s _ =>
    morse_of_isMorseCurves_replaceHeight hM
  have hfγ := finite_zeros (a := a) (b := b) (hd hh) fun s _ => hγ.morse i s
  have hsplit : ∀ (f : ℝ → ℝ), (∀ s ∈ Ioo b (a + 1), deriv f s = deriv (height ∘ γ i) s) →
      {s ∈ Ico a (a + 1) | deriv f s = 0} = {s ∈ Icc a b | deriv f s = 0} ∪ out := fun f hf => by
    ext s
    simp only [mem_union, mem_ofPred_eq, out]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h0⟩
      rcases le_or_gt s b with h | h
      · exact .inl ⟨⟨h₁, h⟩, h0⟩
      · exact .inr ⟨⟨h, h₂⟩, hf s ⟨h, h₂⟩ ▸ h0⟩
    · rintro (⟨⟨h₁, h₂⟩, h0⟩ | ⟨hs, h0⟩)
      · exact ⟨⟨h₁, h₂.trans_lt hW.lt_add_one⟩, h0⟩
      · exact ⟨⟨by linarith [hs.1, hW.lt], hs.2⟩, by rw [hf s hs, h0]⟩
  rw [← ncard_zeros_Ico (hdper hG.periodic) a, ← ncard_zeros_Ico (hdper hper) a,
    hsplit G fun s hs => hG.deriv_eq hγ.toIsLinkCurves hW.lt_add_one (Ioo_subset_Icc_self hs),
    hsplit _ fun _ _ => rfl,
    ncard_union_eq (disjoint_left.2 fun s h h' => h'.1.1.not_ge h.1.2) hfG hfin,
    ncard_union_eq (disjoint_left.2 fun s h h' => h'.1.1.not_ge h.1.2) hfγ hfin]
  omega

/-- A zigzag inserted in a monotone window adds two critical points. -/
theorem ncard_critical_zigzag {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {a b : ℝ}
    {J : Set ℝ} {G : ℝ → ℝ} (hγ : IsMorseCurves γ) (hW : IsWindow γ i a b J)
    (hmono : ∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) (hG : IsWindowHeight γ i a b J G)
    (hM : IsMorseCurves (Kontsevich.replaceHeight γ i G))
    (hcard : {s ∈ Icc a b | deriv G s = 0}.ncard = 2) :
    {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ Kontsevich.replaceHeight γ i G i) s = 0}.ncard =
      {s ∈ Ico (0 : ℝ) 1 | deriv (height ∘ γ i) s = 0}.ncard + 2 := by
  have h := ncard_critical_replaceHeight hγ hW hG hM
  rw [show {s ∈ Icc a b | deriv (height ∘ γ i) s = 0} = ∅ from
    eq_empty_iff_forall_notMem.2 fun s hs => hmono s hs.1 hs.2, ncard_empty, hcard, add_zero] at h
  simpa using h

end Canon.Kontsevich
