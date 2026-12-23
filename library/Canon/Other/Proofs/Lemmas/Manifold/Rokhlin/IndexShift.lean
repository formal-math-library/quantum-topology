import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Morse.IndexTransform

/-!
# A shift which orders the values of critical points by index in dimension four

Below a regular value a Morse function on a closed four-manifold has, after a change of its
gradient-like field, no orbit into a point of index at most one from one of index at least two and
none into a point of index at most two from one of index at least three: the branches into the
saddles of index one come from minima and those out of the saddles of index three go to maxima.
Two cuts which increase along the field give a shift which increases along it, is constant near
each critical point and puts the values in the order of the indices.

## Main results

* `exists_index_shift`: the shift.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- An affine change of a function by a nonzero factor keeps the critical points. -/
theorem isCriticalPoint_affine_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {g : N → ℝ} {y : N} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g y) (a : ℝ) {c : ℝ}
    (hc : c ≠ 0) : IsCriticalPoint I (fun z => a + c * g z) y ↔ IsCriticalPoint I g y := by
  have h : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun z => a + c * g z) y (c • mfderiv I 𝓘(ℝ, ℝ) g y) :=
    ((hasMFDerivAt_const a y).add (hg.hasMFDerivAt.const_smul c)).congr_mfderiv (zero_add _)
  exact ⟨fun h' => ⟨hg, (smul_eq_zero.1 (h.mfderiv.symm.trans h'.2)).resolve_left hc⟩,
    fun h' => ⟨h.mdifferentiableAt, by rw [h.mfderiv, h'.2, smul_zero]; rfl⟩⟩

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [IsManifold (𝓡 4) ∞ D] [T2Space D] [CompactSpace D] {F : D → ℝ}

omit [T2Space D] [CompactSpace D] in
/-- A cut constant `± 1 / 2` near every zero and increasing along the flow stays between these. -/
private theorem abs_cut_le {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D} {h : D → ℝ}
    (hφ : IsFlowOf φ X) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hpos : ∀ x, 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) h x (X x))
    (hval : ∀ p, X p = 0 → |h p| = 1 / 2)
    (hlim : ∀ x, (∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∧
      ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b)) (x : D) : |h x| ≤ 1 / 2 := by
  have hm : Monotone fun t => h (φ t x) :=
    monotone_of_hasDerivAt_nonneg (hφ.hasDerivAt_comp (hh.mdifferentiable (by simp)) x)
      fun t => hpos _
  obtain ⟨⟨a, ha, hal⟩, b, hb, hbl⟩ := hlim x
  have h1 := hm.le_of_tendsto ((hh.continuous.tendsto a).comp hal) 0
  have h2 := hm.ge_of_tendsto ((hh.continuous.tendsto b).comp hbl) 0
  simp only [hφ.map_zero] at h1 h2
  have ha' := abs_le.1 (hval a ha).le
  have hb' := abs_le.1 (hval b hb).le
  exact abs_le.2 ⟨ha'.1.trans h1, h2.trans hb'.2⟩

/-- Below a regular value `c` the critical values of a Morse function with Morse charts on a closed
four-manifold are put in the order of the indices by adding a shift in `[0, 4]` which is four
from a value below `c` on, constant near each critical point and increasing along a field along
which the function increases. -/
theorem exists_index_shift (hF : IsMorseFunction (𝓡 4) F)
    (hcharts : ∀ p, IsCriticalPoint (𝓡 4) F p → ∃ i φ, IsMorseChart (n := 4) F p i φ)
    {c : ℝ} (hc : ∀ p, IsCriticalPoint (𝓡 4) F p → F p ≠ c) :
    ∃ (s : D → ℝ) (X : D → EuclideanSpace ℝ (Fin 4)), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s ∧
      (∀ y, s y ∈ Icc 0 4) ∧ (∃ c₁ < c, ∀ y, c₁ ≤ F y → s y = 4) ∧
      (∀ y, ¬IsCriticalPoint (𝓡 4) F y → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F y (X y)) ∧
      (∀ y, 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) s y (X y)) ∧
      ∀ p, IsCriticalPoint (𝓡 4) F p → (s =ᶠ[𝓝 p] fun _ => s p) ∧
        (F p < c → ∀ i, HasMorseIndex 4 F p i →
          (i ≤ 1 → s p = 0) ∧ (i = 2 → s p = 2) ∧ (3 ≤ i → s p = 4)) := by
  classical
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hF hcharts
  obtain ⟨X, φ, hX, hφ, -, -, hlow, hhigh⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hF (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p}, X p = 0 → IsCriticalPoint (𝓡 4) F p := fun hp =>
    hX.isCriticalPoint_of_field_eq_zero hp
  have hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a) := fun x =>
    let ⟨a, ha, hal⟩ := hX.exists_tendsto_atBot hφ hF x
    ⟨a, hX.field_eq_zero ha, hal⟩
  have htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b) := fun x =>
    let ⟨b, hb, hbl⟩ := hX.exists_tendsto_atTop hφ hF x
    ⟨b, hX.field_eq_zero hb, hbl⟩
  have hfin : {p | X p = 0}.Finite :=
    hF.finite_setOf_isCriticalPoint.subset fun p hp => hzero hp
  have hmono : ∀ x, X x ≠ 0 → StrictMono fun t => F (φ t x) := fun x hx =>
    hX.strictMono_height hφ hF.1 fun h => hx (hX.field_eq_zero h)
  have hFle : ∀ {x a b}, Tendsto (fun t => φ t x) atBot (𝓝 a) →
      Tendsto (fun t => φ t x) atTop (𝓝 b) → F a ≤ F b := fun {x a b} ha hb =>
    ((hX.monotone_height hφ hF.1 x).le_of_tendsto ((hF.1.continuous.tendsto a).comp ha) 0).trans
      ((hX.monotone_height hφ hF.1 x).ge_of_tendsto ((hF.1.continuous.tendsto b).comp hb) 0)
  have hconst : ∀ {x a b}, x = a ∨ x = b → X a = 0 → X b = 0 →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → a = b := by
    intro x a b hx ha hb hal hbl
    have hx0 : X x = 0 := by rcases hx with rfl | rfl <;> assumption
    have e : (fun t => φ t x) = fun _ => x :=
      funext fun t => hφ.eq_self_of_field_eq_zero hX.1 hx0 t
    rw [e] at hal hbl
    exact (tendsto_nhds_unique tendsto_const_nhds hal).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hbl)
  set low : ℕ → Set D := fun k => {p | F p < c ∧ ∃ i ≤ k, IsLinearZero X p i}
  -- nothing connects from outside into the low points
  have hno : ∀ k ∈ ({1, 2} : Set ℕ), HasNoConnection X φ (low k) := by
    intro k hk x a b ha hb haL hbL hal hbl
    obtain ⟨hbc, j, hjk, hbj⟩ := hbL
    obtain ⟨i, hi⟩ := hX.exists_isLinearZero (hzero ha)
    have hac : F a < c := (hFle hal hbl).trans_lt hbc
    have hki : k < i := not_le.1 fun h => haL ⟨hac, i, h, hi⟩
    have hab : a ≠ b := fun h => haL (h ▸ ⟨hbc, j, hjk, hbj⟩)
    have hxa : x ≠ a := fun h => hab (hconst (Or.inl h) ha hb hal hbl)
    have hxb : x ≠ b := fun h => hab (hconst (Or.inr h) ha hb hal hbl)
    rcases hk with rfl | rfl
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hxb (hbj.eq_of_tendsto_atTop hφ hX.1 hbl)
      · obtain ⟨q, hq, hql⟩ := hlow x b hbj hxb hbl
        rw [tendsto_nhds_unique hql hal] at hq
        exact absurd (hi.unique hq) (by omega)
    · obtain rfl | rfl : i = 3 ∨ i = 4 := by have := hi.1; omega
      · obtain ⟨q, hq, hql⟩ := hhigh x a hi hxa hal
        rw [tendsto_nhds_unique hql hbl] at hq
        exact absurd (hbj.unique hq) (by omega)
      · refine hxa ((by simpa using hi.neg : IsLinearZero (fun y => -X y) a 0).eq_of_tendsto_atTop
          hφ.reverse hX.1.neg_section ?_)
        simpa [comp_def] using hal.comp tendsto_neg_atTop_atBot
  obtain ⟨u, hu, hu0, hudot, huval⟩ :=
    (hno 1 (by simp)).exists_isFlowCut hX.1 hφ hfin hF.1.continuous hmono
  obtain ⟨v, hv, hv0, hvdot, hvval⟩ :=
    (hno 2 (by simp)).exists_isFlowCut hX.1 hφ hfin hF.1.continuous hmono
  have hu1 := abs_cut_le hφ hu.contMDiff hudot (fun p hp => (huval p hp).1)
    fun x => ⟨hbot x, htop x⟩
  have hv1 := abs_cut_le hφ hv.contMDiff hvdot (fun p hp => (hvval p hp).1)
    fun x => ⟨hbot x, htop x⟩
  -- a value below `c` above all lower critical values
  obtain ⟨c', hc', hcc⟩ : ∃ c', (∀ p ∈ {p | IsCriticalPoint (𝓡 4) F p}, F p < c → F p < c') ∧
      c' ∈ Iio c :=
    ((((hF.finite_setOf_isCriticalPoint.eventually_all (l := 𝓝[<] c)).2 fun p _ => by
      by_cases hp : F p < c
      · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hp)).mono
          fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hp).and self_mem_nhdsWithin).exists)
  rw [mem_Iio] at hcc
  obtain ⟨c₁, hc₁, hc₁c⟩ := exists_between hcc
  set θ := fun y => Real.smoothTransition ((F y - c') / (c₁ - c'))
  set r := fun y => 2 * u y + 2 * v y + 2
  set s := fun y => θ y * 4 + (1 - θ y) * r y with hsdef
  have hθ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ θ := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (c₁ - c'))).contMDiff.comp hF.1
  have hr : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ r :=
    ((contMDiff_const.mul hu.contMDiff).add (contMDiff_const.mul hv.contMDiff)).add contMDiff_const
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s :=
    (hθ.mul contMDiff_const).add ((contMDiff_const.sub hθ).mul hr)
  have hθ01 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hr04 : ∀ y, r y ∈ Icc (0 : ℝ) 4 := fun y => by
    have h1 := abs_le.1 (hu1 y)
    have h2 := abs_le.1 (hv1 y)
    constructor <;> simp only [r] <;> linarith
  have hθone : ∀ y, c₁ ≤ F y → θ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (sub_pos.2 hc₁)]; linarith)
  have hθzero : ∀ y, F y < c' → θ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hc₁).le)
  refine ⟨s, X, hs, fun y => ?_, ⟨c₁, hc₁c, fun y hy => ?_⟩, hX.2.1, fun y => ?_,
    fun p hp => ?_⟩
  · obtain ⟨⟨a, b⟩, a', b'⟩ := And.intro (hθ01 y) (hr04 y)
    constructor <;> simp only [hsdef] <;> nlinarith
  · simp [hsdef, hθone y hy]
  · -- increasing along the orbits
    have hd := hφ.hasDerivAt_comp (hs.mdifferentiable (by simp)) y 0
    rw [hφ.map_zero] at hd
    rw [← hd.deriv]
    refine Monotone.deriv_nonneg fun t₁ t₂ ht => ?_
    have hθm : θ (φ t₁ y) ≤ θ (φ t₂ y) := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right (hX.monotone_height hφ hF.1 y ht) _)
        (sub_pos.2 hc₁).le)
    have hrm : r (φ t₁ y) ≤ r (φ t₂ y) := by
      have h1 := monotone_of_hasDerivAt_nonneg
        (hφ.hasDerivAt_comp (hu.contMDiff.mdifferentiable (by simp)) y) (fun t => hudot _) ht
      have h2 := monotone_of_hasDerivAt_nonneg
        (hφ.hasDerivAt_comp (hv.contMDiff.mdifferentiable (by simp)) y) (fun t => hvdot _) ht
      simp only at h1 h2
      simp only [r]
      linarith
    have h4 := (hr04 (φ t₂ y)).2
    have h5 := (hθ01 (φ t₁ y)).2
    simp only [hsdef]
    nlinarith
  · have hX0 := hX.field_eq_zero hp
    have hu' := (huval p hX0).2
    have hv' := (hvval p hX0).2
    rcases lt_or_gt_of_ne (hc p hp) with hpc | hpc
    swap
    · refine ⟨?_, fun h => absurd h hpc.not_gt⟩
      filter_upwards [(hF.1.continuous.tendsto p).eventually
        (eventually_gt_nhds (hc₁c.trans hpc))] with y hy
      simp [hsdef, hθone y hy.le, hθone p (hc₁c.trans hpc).le]
    refine ⟨?_, fun _ i hi => ?_⟩
    · filter_upwards [hu', hv', (hF.1.continuous.tendsto p).eventually
        (eventually_lt_nhds (hc' p hp hpc))] with y h1 h2 h3
      simp [hsdef, r, h1, h2, hθzero y h3, hθzero p (hc' p hp hpc)]
    have hzi := hX.isLinearZero_of_hasMorseIndex hp hi
    have hlow' : ∀ k, p ∈ low k ↔ i ≤ k := fun k =>
      ⟨fun ⟨_, j, hj, hpj⟩ => hzi.unique hpj ▸ hj, fun h => ⟨hpc, i, h, hzi⟩⟩
    have hin : ∀ {w : D → ℝ} {k : ℕ}, |w p| = 1 / 2 → (w p < 0 ↔ p ∈ low k) →
        (i ≤ k → w p = -(1 / 2)) ∧ (k < i → w p = 1 / 2) := by
      intro w k hw hiff
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hw with e | e
      · refine ⟨fun h => ?_, fun _ => e⟩
        have := hiff.2 ((hlow' k).2 h)
        rw [e] at this
        norm_num at this
      · refine ⟨fun _ => e, fun h => ?_⟩
        have := (hlow' k).1 (hiff.1 (by rw [e]; norm_num))
        omega
    obtain ⟨u1, u2⟩ := hin (huval p hX0).1 (hu0 p hX0)
    obtain ⟨v1, v2⟩ := hin (hvval p hX0).1 (hv0 p hX0)
    have hs' : s p = 2 * u p + 2 * v p + 2 := by simp [hsdef, r, hθzero p (hc' p hp hpc)]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hs', u1 h, v1 (by omega)]; norm_num
    · rw [hs', u2 (by omega), v1 (by omega)]; norm_num
    · rw [hs', u2 (by omega), v2 (by omega)]; norm_num

end Canon

end
