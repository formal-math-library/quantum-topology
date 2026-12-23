/-
Labels of monopole Floer theory which persist for near perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.BlendLimits
import Canon.Lemmas.MonopoleFloer.Lines.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Clusters
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.MovingLimits

/-!
# Labels persist

If the labels do not rise along the trajectories for blends of some perturbations, this holds for
near perturbations too.  For a path that leaves its label has a definite energy near this time.  So
the labels of a sequence of trajectories change a bounded number of times, and limits at these times
show that they do not rise.  All that is used is that the paths of the sequence have trajectories as
limits near all times.

## Main definitions

* `FurtherProofs.MonopoleKnot.HasFlowLimit`, `HasFlowLimits`: sequences of paths with such limits.

## Main results

* `FurtherProofs.MonopoleKnot.IsLabelling.isOpen_preimage`, `IsLabelling.eventually_forall_mem`:
  the labels of paths.
* `FurtherProofs.MonopoleKnot.IsWeightFamily.isBlend`, `isBlend_apply`, `IsBlend.exists_eq_sum`:
  the blends without a one-form are the convex combinations.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_eventually_mem`: trajectories have early labels.
* `FurtherProofs.MonopoleKnot.HasFlowLimits.exists_frequently_mem`,
  `HasFlowLimits.exists_eventually_atTop`: the labels of long paths with limits.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_frequently_mem`: the labels of long trajectories.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_eventually_atTop`: their late labels.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_eventually`: labels persist.
-/

open Filter MeasureTheory MonopoleFloer Set
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {κ : Type*} [Fintype κ] {q : ℕ → κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q₀ : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {B : ℕ → ℝ} {N : ℕ}

section Labels

variable {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)}
  {z : ℝ → MonopoleFloer.Field Y}

/-- Smooth paths are continuous in all norms. -/
private theorem eventually_fieldNorm_sub_lt
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hz : IsSmoothFamily z) (t : ℝ)
    (k : ℕ) {r : ℝ} (hr : 0 < r) : ∀ᶠ s in 𝓝 t, fieldNorm e k (z s - z t) < r := by
  have hx := isSmoothField_slice hz t
  have h1 : Continuous fun s => fieldNorm e k (z s - z t) :=
    continuous_fieldNorm_family he (z := fun s => z s - z t)
      ⟨hz.1.sub (hx.1.comp contMDiff_snd), hz.2.sub (hx.2.comp contMDiff_snd)⟩ k
  exact h1.continuousAt.eventually_lt_const (by
    beta_reduce
    rwa [sub_self, fieldNorm_zero_right])

/-- The times at which a path has the label `l` form an open set. -/
theorem IsLabelling.isOpen_preimage (hlab : IsLabelling he u lab) (hz : IsSmoothFamily z) (l : Λ) :
    IsOpen (z ⁻¹' lab l) := by
  refine isOpen_iff_eventually.2 fun t ht => ?_
  obtain ⟨k, r, hr, h⟩ := hlab.exists_forall_mem ht (isSmoothField_slice hz t)
  filter_upwards [eventually_fieldNorm_sub_lt he hz t k hr] with s hs
  exact h _ (isSmoothField_slice hz s) hs

/-- The first time at which a path leaves its label. -/
private theorem IsLabelling.exists_notMem (hlab : IsLabelling he u lab) (hz : IsSmoothFamily z)
    {l : Λ} {a b : ℝ} (hl : ∀ t ∈ Icc a b, z t ∈ lab l) (h : ∃ t ≥ a, z t ∉ lab l) :
    ∃ t, b ≤ t ∧ (∀ s ∈ Ico a t, z s ∈ lab l) ∧ z t ∉ lab l := by
  let A : Set ℝ := Ici a ∩ (z ⁻¹' lab l)ᶜ
  have hA : BddBelow A := ⟨a, fun t ht => ht.1⟩
  have h1 := (isClosed_Ici.inter (hlab.isOpen_preimage hz l).isClosed_compl).csInf_mem h hA
  exact ⟨sInf A, le_of_not_gt fun h2 => h1.2 (hl _ ⟨h1.1, h2.le⟩), fun s hs =>
    not_not.1 fun h2 => hs.2.not_ge (csInf_le hA ⟨hs.1, h2⟩), h1.2⟩

/-- Paths that converge have the labels of the limit, if this has one label. -/
theorem IsLabelling.eventually_forall_mem [T2Space Y] (hlab : IsLabelling he u lab)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (h : TendsToPath e univ z w) (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {l : Λ}
    {a b : ℝ} (hl : ∀ t ∈ Icc a b, w t ∈ lab l) : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, z n t ∈ lab l := by
  have h1 : {x : ℕ × ℝ | z x.1 x.2 ∈ lab l} ∈ atTop ×ˢ 𝓝ˢ (Icc a b) := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht => ?_
    have hwt := isSmoothField_slice hw t
    obtain ⟨k, r, hr, h1⟩ := hlab.exists_forall_mem (hl t ht) hwt
    filter_upwards [(h.eventually_fieldNorm_le he hz hw (mem_univ (t - 1)) (mem_univ (t + 1))
      (by linarith) k (half_pos hr)).prod_mk ((eventually_fieldNorm_sub_lt he hw t k
        (half_pos hr)).and (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)))] with x hx
    have hzx := isSmoothField_slice (hz x.1) x.2
    refine h1 _ hzx ((fieldNorm_sub_le he hzx (isSmoothField_slice hw x.2) hwt k).trans_lt ?_)
    linarith [hx.1 x.2 hx.2.2, hx.2.1]
  exact (Eventually.curry h1).mono fun n hn t ht => hn.self_of_nhdsSet t ht

/-- The limits of pairs with labels. -/
private def limitPairs (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (lab : Λ → Set (MonopoleFloer.Field Y)) : Set (MonopoleFloer.Field Y) :=
  {x | IsSmoothField x ∧
    ∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l, IsSmoothField y ∧ fieldNorm e k (y - x) < r}

/-- The limits of pairs with labels form a region. -/
private theorem isRegion_limitPairs [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hlab : IsLabelling he u lab) : IsRegion he u (limitPairs e lab) where
  gaugeField_mem g hg x hx := by
    have hn := contMDiff_direction he u hu hu0
    refine ⟨isSmoothField_gaugeField hn hg hx.1, fun k r hr => ?_⟩
    choose l y hy hys hyx using fun n : ℕ => hx.2 k _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    have h1 := tendsto_fieldNorm_gaugeField (he := he) hu hu0 hg hys hx.1 k (squeeze_zero
      (fun _ => Real.sqrt_nonneg _) (fun n => (hyx n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨n, hn'⟩ := (h1.eventually_lt_const hr).exists
    obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem hg
    exact ⟨_, _, hσ _ _ (hy n) (hys n), isSmoothField_gaugeField hn hg (hys n), hn'⟩
  mem_of_near y hy h := by
    refine ⟨hy, fun k r hr => ?_⟩
    obtain ⟨x, hx, hxs, hxy⟩ := h k (r / 2) (half_pos hr)
    obtain ⟨l, z, hz, hzs, hzx⟩ := hx.2 k (r / 2) (half_pos hr)
    exact ⟨l, z, hz, hzs, (fieldNorm_sub_le he hzs hxs hy k).trans_lt (by linarith)⟩

end Labels

/-! ### Limits of trajectories -/

omit [CompactSpace Y] in
/-- Convex combinations are blends. -/
theorem IsWeightFamily.isBlend {c : Fin N → ℝ} {w : κ → ℝ → ℝ} (hw : IsWeightFamily B c w)
    (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsBlend e q B N ρ fun t x => ∑ i, w i t • q i x := by
  refine ⟨c, w, 0, hw, ⟨contMDiff_const, fun j k t _ => ?_, fun _ => rfl⟩, fun t x => ?_⟩
  · have h1 : timeDeriv j (fun s => ((0 : ℝ → Y → Fin 3 → ℝ) s, (0 : Y → ℍ[ℝ]))) t = 0 :=
      Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
    rw [h1, fieldNorm_zero_right]
    exact hρ
  · exact (add_zero _).symm

omit [CompactSpace Y] in
/-- Each of the perturbations is a blend of them. -/
theorem isBlend_apply (hB0 : 1 ≤ B 0) (hB : ∀ k, 0 ≤ B k) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : κ) :
    IsBlend e q₀ B N ρ fun _ => q₀ i := by
  classical
  have h1 : IsWeightFamily B (0 : Fin N → ℝ) fun j _ => Pi.single (M := fun _ => ℝ) i 1 j := by
    refine ⟨fun j => contDiff_const, fun j _ => ?_, fun _ => by simp, fun j k t => ?_,
      fun j t _ => deriv_const _ _⟩
    · obtain rfl | hj := eq_or_ne j i <;> simp [*]
    rw [iteratedDeriv_const]
    split_ifs with hk
    · subst hk
      obtain rfl | hj := eq_or_ne j i
      · simpa using hB0
      · simpa [hj] using hB 0
    · simpa using hB k
  simpa [Pi.single_apply] using h1.isBlend e q₀ hρ

/-- Blends without a one-form. -/
theorem IsBlend.exists_eq_sum (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsBlend e q₀ B N 0 p) :
    ∃ (c : Fin N → ℝ) (w : κ → ℝ → ℝ), IsWeightFamily B c w ∧
      p = fun t x => ∑ i, w i t • q₀ i x := by
  obtain ⟨c, w, b, hw, hb, hp⟩ := hp
  refine ⟨c, w, hw, funext fun t => funext fun x => ?_⟩
  have h1 := hb.fieldNorm_timeDeriv_le 0 0 t (by simp)
  have h2 : timeDeriv 0 (fun s => (b s, (0 : Y → ℍ[ℝ]))) t = (b t, 0) := by
    simp only [timeDeriv, iteratedDeriv_zero]
  rw [h2, ← sub_zero (b t, _)] at h1
  rw [hp, eq_of_fieldNorm_sub_le_zero he ?_ ?_ h1, add_zero]
  · exact ⟨hb.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  · exact ⟨contMDiff_const, contMDiff_const⟩

/-- The energy of a path. -/
private abbrev energy (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ) : ℝ :=
  ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2

omit [CompactSpace Y] in
/-- The energy at other times. -/
private theorem energy_shift (z : ℝ → MonopoleFloer.Field Y) (s a b : ℝ) :
    energy e (fun t => z (t + s)) a b = energy e z (a + s) (b + s) := by
  simp only [energy, timeDeriv_shift z s]
  exact intervalIntegral.integral_comp_add_right (fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2) s

/-- Longer pieces have more energy. -/
private theorem energy_mono (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hc : c ≤ d) : energy e z b c ≤ energy e z a d :=
  intervalIntegral.integral_mono_interval ha hb hc (ae_of_all _ fun _ => sq_nonneg _)
    (((continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0).pow
      2).intervalIntegrable _ _)

/-- The energy of adjacent pieces. -/
private theorem energy_add (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (a b c : ℝ) :
    energy e z a b + energy e z b c = energy e z a c := by
  have h1 := (continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0).pow 2
  exact intervalIntegral.integral_add_adjacent_intervals (h1.intervalIntegrable _ _)
    (h1.intervalIntegrable _ _)

/-- Early and late pieces of a path of finite energy have little energy. -/
private theorem exists_forall_energy_lt
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {I : Set ℝ} (hI : I.Nonempty) {E : ℝ}
    (hE : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → energy e z a b ≤ E) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ I, ∃ d ∈ I, c ≤ d ∧ ∀ a ∈ I, ∀ b ∈ I, a ≤ b → b ≤ c ∨ d ≤ a → energy e z a b < η := by
  let S : Set ℝ := {x | ∃ a ∈ I, ∃ b ∈ I, a ≤ b ∧ energy e z a b = x}
  have hS : BddAbove S := ⟨E, by
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    exact hE a ha b hb hab⟩
  obtain ⟨t, ht⟩ := hI
  obtain ⟨_, ⟨c, hc, d, hd, hcd, rfl⟩, h1⟩ :=
    exists_lt_of_lt_csSup (s := S) ⟨_, t, ht, t, ht, le_rfl, rfl⟩ (sub_lt_self (sSup S) hη)
  refine ⟨c, hc, d, hd, hcd, fun a ha b hb hab h => ?_⟩
  rcases h with h | h
  · have h2 := le_csSup hS ⟨a, ha, d, hd, by linarith, rfl⟩
    have h3 := energy_mono he hz (a := b) (b := c) (c := d) (d := d) h hcd le_rfl
    rw [← energy_add he hz a b d] at h2
    linarith
  · have h2 := le_csSup hS ⟨c, hc, b, hb, by linarith, rfl⟩
    have h3 := energy_mono he hz (a := c) (b := c) (c := d) (d := a) le_rfl hcd h
    rw [← energy_add he hz c a b] at h2
    linarith

/-! ### Sequences of paths with limits -/

omit [CompactSpace Y] in
variable (he u q₀ B N) in
/-- A subsequence of the paths `z n` tends to a trajectory for a blend of the perturbations `q₀ i`
whose energy is at most `E`, up to gauge transformations. -/
def HasFlowLimit (E : ℝ) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
    ∃ p w, IsBlend e q₀ B N 0 p ∧ IsFlowOn he u p univ w ∧
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E) ∧
      TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) t)) w

omit [CompactSpace Y] in
variable (he u q₀ B N) in
/-- The paths `z n` have such limits near all times which are farther and farther inside the sets
`J n`. -/
def HasFlowLimits (E : ℝ) (J : ℕ → Set ℝ) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop :=
  ∀ (ψ : ℕ → ℕ) (t : ℕ → ℝ), Tendsto ψ atTop atTop →
    (∀ C, ∀ᶠ n in atTop, Icc (t n - C) (t n + C) ⊆ J (ψ n)) →
      HasFlowLimit he u q₀ B N E fun n s => z (ψ n) (s + t n)

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- Energies of paths which converge up to gauge transformations. -/
private theorem tendsto_energy {z : ℕ → ℝ → MonopoleFloer.Field Y} {g : ℕ → Y → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) (h : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) w)
    {a b : ℝ} (hab : a + 1 ≤ b) :
    Tendsto (fun n => energy e (z n) a b) atTop (𝓝 (energy e w a b)) := by
  have h1 := TendsToPath.tendsto_energy_of_gaugeField he hu hu0 hg (τ := fun _ => 0)
    (by simpa only [zero_add] using h) hz hw (mem_univ a) (mem_univ b) hab
  simpa only [zero_add] using h1

section Labels

variable {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)}
  (hlab : IsLabelling he u lab) {E : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}

include hu hu0 hlab in
/-- **Paths with little energy** have one label, if they are limits of pairs with labels. -/
private theorem HasFlowLimit.exists_forall_mem {B₀ : ℕ → ℝ} {N₀ : ℕ} {ρ₀ E₀ : ℝ}
    (h : KeepsLabels he u lab q₀ B₀ N₀ ρ₀ E₀) (hz : HasFlowLimit he u q₀ B N E z)
    (hzs : ∀ n, IsSmoothFamily (z n)) (hE0 : Tendsto (fun n => energy e (z n) (-1) 1) atTop (𝓝 0))
    (h0 : ∀ n, z n 0 ∈ limitPairs e lab) : ∃ n l, ∀ t ∈ Icc (-1 : ℝ) 1, z n t ∈ lab l := by
  obtain ⟨φ, hφ, g, hg, p', w, hp', hw, -, hφw⟩ := hz
  have hgz (n : ℕ) : IsSmoothFamily fun t => gaugeField he u (g n) (z (φ n) t) :=
    isSmoothFamily_gaugeField he hu hu0 (hzs _) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  have hws := isSmoothField_slice hw.1
  -- the limit rests for some time
  have h1 : energy e w (-1) 1 = 0 := tendsto_nhds_unique
    (tendsto_energy hu hu0 hg (fun n => (hzs _)) hw.1 hφw (by norm_num))
    (hE0.comp hφ.tendsto_atTop)
  have h2 (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : w t = w 0 :=
    eq_of_fieldNorm_sub_le_zero he (hws t) (hws 0) ((fieldNorm_sub_le_sqrt he hw.1 h1.le
      ⟨by norm_num, by norm_num⟩ ht).trans_eq (by simp))
  have h3 : timeDeriv 1 w 0 = 0 := by
    have h3 : w =ᶠ[𝓝 0] fun _ => w 0 := by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht using h2 t ht
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · exact (h3.fun_comp fun x => x.1 y).deriv_eq.trans (deriv_const _ _)
    · exact (h3.fun_comp fun x => x.2 y).deriv_eq.trans (deriv_const _ _)
  obtain ⟨c, v, hv, rfl⟩ := hp'.exists_eq_sum he
  have h4 := hw.2 0 (mem_univ 0)
  rw [h3, eq_comm, neg_eq_zero] at h4
  have hR := isRegion_limitPairs hu hu0 hlab
  have h5 : w 0 ∈ limitPairs e lab := hR.mem_of_tendsToPath hφw hgz hw.1 (mem_univ (-1))
    (mem_univ 1) (by norm_num) ⟨by norm_num, by norm_num⟩
      (.of_forall fun n => hR.gaugeField_mem _ (hg n) _ (h0 _))
  obtain ⟨l, hl⟩ := h.exists_mem (fun i => hv.nonneg i 0) (hv.sum_eq_one 0) ⟨hws 0, h4⟩ h5.2
  obtain ⟨n, hn⟩ := (hlab.eventually_forall_mem hφw hgz hw.1 (l := l) (a := -1) (b := 1)
    fun t ht => h2 t ht ▸ hl).exists
  obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem (inv_mem_gaugeGroup (hg n))
  refine ⟨φ n, σ l, fun t ht => ?_⟩
  have h6 := hσ l _ (hn t ht) (isSmoothField_slice (hgz n) t)
  rwa [gaugeField_inv_gaugeField hu0 (hg n)] at h6

include hu hu0 hlab in
/-- **A path that leaves its label** has a definite energy near this time. -/
private theorem HasFlowLimits.exists_le_energy {B₀ : ℕ → ℝ} {N₀ : ℕ} {ρ₀ E₀ : ℝ}
    (h : KeepsLabels he u lab q₀ B₀ N₀ ρ₀ E₀) {J : ℕ → Set ℝ}
    (hz : HasFlowLimits he u q₀ B N E J z) (hzs : ∀ n, IsSmoothFamily (z n)) :
    ∃ η > 0, ∃ R : ℕ, ∀ᶠ n in atTop, ∀ (l : Λ) (t : ℝ), Icc (t - R) (t + R) ⊆ J n → ∀ a < t,
      (∀ s ∈ Ico a t, z n s ∈ lab l) → z n t ∉ lab l → η ≤ energy e (z n) (t - 1) (t + 1) := by
  by_contra! hcon
  have h1 (j : ℕ) := ((hcon _ (Nat.one_div_pos_of_nat (n := j)) j).and_eventually
    (eventually_ge_atTop j)).exists
  choose n h1 hn using h1
  choose l t hJ a ha hl h0 hη using h1
  have hs (j : ℕ) : IsSmoothFamily fun s => z (n j) (s + t j) := isSmoothFamily_shift (hzs _) _
  obtain ⟨j, m, hm⟩ := (hz n t (tendsto_atTop_mono hn tendsto_id) fun C => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with j hj
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans (hJ j)).exists_forall_mem hu hu0 hlab h
      hs (squeeze_zero (fun j => intervalIntegral.integral_nonneg (by norm_num)
        fun _ _ => sq_nonneg _) (fun j => (energy_shift (z (n j)) (t j) (-1) 1).trans_le
          ((congrArg₂ (energy e (z (n j))) (neg_add_eq_sub _ _) (add_comm _ _)).trans_le (hη j).le))
            tendsto_one_div_add_atTop_nhds_zero_nat) fun j => by
              refine ⟨isSmoothField_slice (hs j) 0, fun k r hr => ?_⟩
              obtain ⟨s, h2, hs'⟩ := (((eventually_fieldNorm_sub_lt he (hzs (n j)) (t j) k
                hr).filter_mono nhdsWithin_le_nhds).and (Ico_mem_nhdsLT (ha j))).exists
              exact ⟨l j, z (n j) s, hl j s hs', isSmoothField_slice (hzs _) s, by
                simpa only [zero_add] using h2⟩
  have h2 : max (a j) (t j - 1) < t j := max_lt (ha j) (by linarith)
  have h3 := hm (max (a j) (t j - 1) - t j)
    ⟨by linarith [le_max_right (a j) (t j - 1)], by linarith⟩
  rw [sub_add_cancel] at h3
  have h4 := hm 0 ⟨by norm_num, by norm_num⟩
  rw [zero_add] at h4
  exact h0 j (hlab.eq_of_mem h3 (hl j _ ⟨le_max_left _ _, h2⟩) ▸ h4)

end Labels

/-! ### Trajectories -/

variable (hq : ∀ i, IsTameFamily he u ⊤ fun n _ => q n i) (hq₀ : ∀ i, IsTame he u (q₀ i))
  (hlim : ∀ i x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (q n i x - q₀ i x)) atTop (𝓝 0))

section Limit

variable {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))

include hu hu0 hq hq₀ hlim hρ0 hρ in
/-- **Limits of trajectories** for blends. -/
private theorem hasFlowLimit_of_isBlend
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ n, IsBlend e (q n) B N (ρ n) (p n)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hzs : ∀ n, IsSmoothFamily (z n)) {E : ℝ} (hz : ∀ a b, a ≤ b → ∀ᶠ n in atTop,
      IsFlowOn he u (p n) (Icc a b) (z n) ∧ energy e (z n) a b ≤ E) :
    HasFlowLimit he u q₀ B N E z := by
  obtain ⟨φ, hφ, p', hp', h1, h2, h3⟩ := IsBlend.exists_subseq hu hu0 hq hq₀ hlim hρ0 hρ hp
  obtain ⟨ψ, hψ, g, hg, w, hw, h4⟩ := h1.exists_subseq_isFlowOn hu hu0 h2 h3
    (fun n => hzs (φ n)) fun a b hab => hφ.tendsto_atTop.eventually (hz a b hab)
  refine ⟨φ ∘ ψ, hφ.comp hψ, g, hg, p', w, hp', hw, fun a b hab => ?_, h4⟩
  refine (energy_mono he hw.1 le_rfl hab (le_add_of_nonneg_right zero_le_one)).trans ?_
  exact le_of_tendsto (tendsto_energy hu hu0 hg (fun n => hzs _) hw.1 h4 (by linarith))
    (((hφ.comp hψ).tendsto_atTop.eventually (hz a (b + 1) (by linarith))).mono fun n hn => hn.2)

variable {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)}
  (hlab : IsLabelling he u lab) {E : ℝ}

include hu hu0 hq₀ hlab in
/-- Trajectories of finite energy have a label for early times, if they are limits of pairs with
labels. -/
theorem KeepsLabels.exists_eventually_mem (h : KeepsLabels he u lab q₀ B N 0 E)
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsBlend e q₀ B N 0 p)
    {w : ℝ → MonopoleFloer.Field Y} {T : ℝ} (hw : IsFlowOn he u p (Iic T) w)
    (hE : ∀ a b, a ≤ b → b ≤ T → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E)
    (h0 : ∀ᶠ t in atBot, ∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l,
      IsSmoothField y ∧ fieldNorm e k (y - w t) < r) : ∃ l, ∀ᶠ t in atBot, w t ∈ lab l := by
  have h1 : ∀ᶠ t in atBot, ∃ l, w t ∈ lab l := by
    by_contra h1
    obtain ⟨s, hs, h2⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 h1).and_eventually h0)
    have h3 : Tendsto (fun n => energy e w (s n - 1) (s n + 1)) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun η hη => .of_forall fun n => hη.trans_le
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _), fun η hη => ?_⟩
      obtain ⟨c, hc, _, -, -, h3⟩ := exists_forall_energy_lt he hw.1 (I := Iic T) ⟨T, self_mem_Iic⟩
        (fun a _ b hb hab => hE a b hab hb) hη
      filter_upwards [hs.eventually_le_atBot (c - 1)] with n hn
      have h4 : s n + 1 ≤ c := by linarith
      exact h3 _ (mem_Iic.2 (by linarith [mem_Iic.1 hc])) _ (h4.trans hc) (by linarith) (.inl h4)
    obtain ⟨c, v, hv, rfl⟩ := hp.exists_eq_sum he
    obtain ⟨n, l, hl⟩ := (hasFlowLimit_of_isBlend hu hu0 (q := fun _ => q₀)
      (fun i => isTameFamily_const he hu hu0 (hq₀ i)) hq₀ (fun i x _ => by
        simp only [sub_self, fieldNorm_zero_right, tendsto_const_nhds])
      (ρ := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => Nat.one_div_pos_of_nat)
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (hv.shift (s n)).isBlend e q₀ Nat.one_div_pos_of_nat.le)
      (fun n => (hw.shift (s n)).1) (fun a b hab => by
        filter_upwards [hs.eventually_le_atBot (T - b)] with n hn
        exact ⟨(hw.shift (s n)).mono fun t ht => mem_preimage.2 (by
          rw [mem_Iic]
          linarith [ht.2]), (energy_shift w (s n) a b).trans_le
            (hE _ _ (by linarith) (by linarith))⟩)).exists_forall_mem hu hu0 hlab h
        (fun n => (hw.shift (s n)).1) (h3.congr fun n => by
          rw [energy_shift, neg_add_eq_sub, add_comm 1]) fun n => by
            simpa only [zero_add] using ⟨isSmoothField_slice hw.1 (s n), (h2 n).2⟩
    have h4 := hl 0 ⟨by norm_num, by norm_num⟩
    rw [zero_add] at h4
    exact (h2 n).1 ⟨l, h4⟩
  obtain ⟨R, hR⟩ := eventually_atBot.1 h1
  obtain ⟨l, hl⟩ := hR R le_rfl
  refine ⟨l, (eventually_le_atBot R).mono fun t ht => ?_⟩
  have h2 : Iic R ⊆ w ⁻¹' lab l := by
    refine isPreconnected_Iic.subset_left_of_subset_union (hlab.isOpen_preimage hw.1 l)
      (v := ⋃ m ∈ {m | m ≠ l}, w ⁻¹' lab m) (isOpen_biUnion fun m _ => hlab.isOpen_preimage hw.1 m)
      (disjoint_left.2 fun t ht ht' => ?_) (fun t ht => ?_) ⟨R, self_mem_Iic, hl⟩
    · obtain ⟨m, hm, ht'⟩ := mem_iUnion₂.1 ht'
      exact hm (hlab.eq_of_mem ht' ht)
    · obtain ⟨m, hm⟩ := hR t ht
      by_cases h2 : m = l
      · exact .inl (h2 ▸ hm)
      · exact .inr (mem_iUnion₂.2 ⟨m, h2, hm⟩)
  exact h2 ht

include hu hu0 hq₀ hlab in
/-- **The labels of long paths** have not risen shortly before their end, for infinitely many paths
of a sequence, if all limits are trajectories. -/
theorem HasFlowLimits.exists_frequently_mem (h : KeepsLabels he u lab q₀ B N 0 E)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {a b : ℕ → ℝ}
    (hz : HasFlowLimits he u q₀ B N E (fun n => Icc (a n) (b n)) z)
    (hzs : ∀ n, IsSmoothFamily (z n)) {E₁ : ℝ}
    (hE : ∀ n, ∫ t in a n..b n, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E₁) {l : ℕ → Λ}
    {c : ℕ → ℝ} (hac : Tendsto (fun n => c n - a n) atTop atTop) (hcb : ∀ n, c n ≤ b n)
    (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z n t ∈ lab (l n)) :
    ∃ C, ∀ K ≥ C, ∃ᶠ n in atTop, ∃ m ≤ l n, z n (b n - K) ∈ lab m := by
  obtain ⟨η, hη, R, hη'⟩ := hz.exists_le_energy hu hu0 hlab h hzs
  have hzs' (n : ℕ) := isSmoothField_slice (hzs n)
  have key (j : ℕ) : ∀ (ψ : ℕ → ℕ) (a' c : ℕ → ℝ) (l : ℕ → Λ), Tendsto ψ atTop atTop →
      Tendsto (fun n => c n - a' n) atTop atTop → (∀ n, a (ψ n) ≤ a' n) → (∀ n, c n ≤ b (ψ n)) →
      (∀ n, ∀ t ∈ Icc (a' n) (c n), z (ψ n) t ∈ lab (l n)) →
      (∀ n, energy e (z (ψ n)) (a' n) (b (ψ n)) < j * η) →
        ∃ C, ∀ K ≥ C, ∃ᶠ n in atTop, ∃ m ≤ l n, z (ψ n) (b (ψ n) - K) ∈ lab m := by
    induction j with
    | zero =>
      intro ψ a' c l _ hac _ hcb _ hj
      obtain ⟨n, hn⟩ := (hac.eventually_ge_atTop 0).exists
      have h1 := hj n
      rw [Nat.cast_zero, zero_mul] at h1
      exact absurd h1 (intervalIntegral.integral_nonneg (by linarith [hcb n])
        fun _ _ => sq_nonneg _).not_gt
    | succ j ih =>
      intro ψ a' c l hψ hac ha hcb hl hj
      by_cases hC : ∃ C, ∃ᶠ n in atTop, ∀ t ∈ Icc (a' n) (b (ψ n) - C), z (ψ n) t ∈ lab (l n)
      · obtain ⟨C, hC⟩ := hC
        exact ⟨C, fun K hK => (hC.and_eventually (hac.eventually_ge_atTop K)).mono fun n hn =>
          ⟨l n, le_rfl, hn.1 _ ⟨by linarith [hcb n, hn.2], by linarith⟩⟩⟩
      push Not at hC
      -- the times at which the paths leave their labels
      choose! t htc htl ht0 using fun n (h : ∃ s ≥ a' n, z (ψ n) s ∉ lab (l n)) =>
        hlab.exists_notMem (hzs (ψ n)) (hl n) h
      have hex (C : ℝ) : ∀ᶠ n in atTop, t n ≤ b (ψ n) - C ∧ ∃ s ≥ a' n, z (ψ n) s ∉ lab (l n) := by
        filter_upwards [hC C] with n ⟨s, hs, hs'⟩
        have h1 : ∃ s ≥ a' n, z (ψ n) s ∉ lab (l n) := ⟨s, hs.1, hs'⟩
        exact ⟨(not_lt.1 fun h2 => hs' (htl n h1 s ⟨hs.1, h2⟩)).trans hs.2, h1⟩
      have hta (C : ℝ) : ∀ᶠ n in atTop, C ≤ t n - a' n := by
        filter_upwards [hac.eventually_ge_atTop C, hex 0] with n h1 h2
        linarith [htc n h2.2]
      have hJ (C : ℝ) : ∀ᶠ n in atTop, Icc (t n - C) (t n + C) ⊆ Icc (a (ψ n)) (b (ψ n)) := by
        filter_upwards [hta C, hex C] with n h1 h2
        exact Icc_subset_Icc (by linarith [ha n]) (by linarith)
      have h1 : ∀ᶠ n in atTop, η ≤ energy e (z (ψ n)) (t n - 1) (t n + 1) := by
        filter_upwards [hψ.eventually hη', hJ R, hta 1, hex 0] with n h1 h2 h3 h4
        exact h1 (l n) (t n) h2 (a' n) (by linarith) (fun s hs => htl n h4.2 s hs) (ht0 n h4.2)
      obtain ⟨φ, hφ, g, hg, p', w, hp', hw, hwE, hφw⟩ := hz ψ t hψ hJ
      have hgz (n : ℕ) : IsSmoothFamily fun s =>
          gaugeField he u (g n) (z (ψ (φ n)) (s + t (φ n))) :=
        isSmoothFamily_gaugeField he hu hu0 (isSmoothFamily_shift (hzs _) _) (G := fun _ => g n)
          ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
      -- the labels of the limit
      have h2 (s : ℝ) (hs : s < 0) : ∀ᶠ n in atTop,
          z (ψ (φ n)) (s + t (φ n)) ∈ lab (l (φ n)) := by
        filter_upwards [hφ.tendsto_atTop.eventually ((hta (-s)).and (hex 0))] with n hn
        exact htl _ hn.2.2 _ ⟨by linarith, by linarith⟩
      have hR := isRegion_limitPairs hu hu0 hlab
      have h3 (s : ℝ) (hs : s < 0) : w s ∈ limitPairs e lab :=
        hR.mem_of_tendsToPath hφw hgz hw.1 (mem_univ (s - 1)) (mem_univ (s + 1)) (by linarith)
          ⟨by linarith, by linarith⟩ ((h2 s hs).mono fun n hn => hR.gaugeField_mem _ (hg n) _
            ⟨hzs' _ _, fun k r hr => ⟨_, _, hn, hzs' _ _, by rwa [sub_self, fieldNorm_zero_right]⟩⟩)
      obtain ⟨m₀, hm₀⟩ := h.exists_eventually_mem hu hu0 hq₀ hlab hp'
        (hw.mono (subset_univ (Iic 0))) (fun a b hab _ => hwE a b hab)
          ((eventually_lt_atBot 0).mono fun s hs => (h3 s hs).2)
      obtain ⟨m₁, hm₁, hm₁'⟩ := h.exists_le hp' hw hwE hm₀
      obtain ⟨s₀, hs₀, hs₀'⟩ := (hm₀.and (eventually_lt_atBot 0)).exists
      obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hm₁'.and (eventually_ge_atTop 1))
      have h4 (i : ℕ) : ∀ᶠ n in atTop, ∃ m ≤ l (φ n), ∀ s ∈ Icc s₁ (s₁ + i),
          z (ψ (φ n)) (s + t (φ n)) ∈ lab m := by
        filter_upwards [h2 s₀ hs₀', hlab.eventually_forall_mem hφw hgz hw.1 (a := s₀) (b := s₀)
          (l := m₀) fun s hs => le_antisymm hs.2 hs.1 ▸ hs₀, hlab.eventually_forall_mem hφw hgz hw.1
            (a := s₁) (b := s₁ + i) (l := m₁) fun s hs => (hs₁ s hs.1).1] with n h5 h6 h7
        obtain ⟨σ, hσ, hσ'⟩ := hlab.exists_gaugeField_mem (inv_mem_gaugeGroup (hg n))
        have h8 {m : Λ} {s : ℝ} (hs : gaugeField he u (g n) (z (ψ (φ n)) (s + t (φ n))) ∈ lab m) :
            z (ψ (φ n)) (s + t (φ n)) ∈ lab (σ m) := by
          have h8 := hσ' _ _ hs (isSmoothField_slice (hgz n) s)
          rwa [gaugeField_inv_gaugeField hu0 (hg n)] at h8
        exact ⟨σ m₁, (hσ hm₁).trans_eq (hlab.eq_of_mem (h8 (h6 s₀ ⟨le_rfl, le_rfl⟩)) h5),
          fun s hs => h8 (h7 s hs)⟩
      -- later pieces of the paths with less energy
      have h5 (i : ℕ) := ((h4 i).and ((hφ.tendsto_atTop.eventually
        (h1.and ((hta 1).and (hex (s₁ + i))))).and (eventually_ge_atTop i))).exists
      choose n h4 h5 hn using h5
      choose m hm hmz using h4
      have hn' : Tendsto (fun i => φ (n i)) atTop atTop :=
        hφ.tendsto_atTop.comp (tendsto_atTop_mono hn tendsto_id)
      obtain ⟨C, hC⟩ := ih (fun i => ψ (φ (n i))) (fun i => s₁ + t (φ (n i)))
        (fun i => s₁ + i + t (φ (n i))) m (hψ.comp hn')
        (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
        (fun i => by linarith [ha (φ (n i)), (h5 i).2.1, (hs₁ s₁ le_rfl).2])
        (fun i => by linarith [(h5 i).2.2.1]) (fun i s hs => by
          have h6 := hmz i (s - t (φ (n i))) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rwa [sub_add_cancel] at h6) fun i => by
          have h6 := (hs₁ s₁ le_rfl).2
          have h7 := energy_mono he (hzs (ψ (φ (n i)))) (a := a' (φ (n i)))
            (b := t (φ (n i)) - 1) (c := t (φ (n i)) + 1) (d := s₁ + t (φ (n i)))
            (by linarith [(h5 i).2.1]) (by linarith) (by linarith)
          have h8 := hj (φ (n i))
          rw [← energy_add he (hzs (ψ (φ (n i)))) _ (s₁ + t (φ (n i)))] at h8
          push_cast at h8
          linarith [(h5 i).1]
      exact ⟨C, fun K hK => hn'.frequently ((hC K hK).mono fun i hi =>
        hi.imp fun m' hm' => ⟨hm'.1.trans (hm i), hm'.2⟩)⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (E₁ / η)
  exact key J id a c l tendsto_id hac (fun n => le_rfl) hcb hl fun n =>
    (hE n).trans_lt ((div_lt_iff₀ hη).1 hJ)

include hu hu0 hq₀ hlab in
/-- **Labels do not rise** along all paths of a sequence with labels for a long time, if all limits
are trajectories. -/
theorem HasFlowLimits.exists_eventually_atTop (h : KeepsLabels he u lab q₀ B N 0 E)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {a : ℕ → ℝ}
    (hz : HasFlowLimits he u q₀ B N E (fun n => Ici (a n)) z) (hzs : ∀ n, IsSmoothFamily (z n))
    {E₁ : ℝ}
    (hE : ∀ n s t, a n ≤ s → s ≤ t → ∫ r in s..t, fieldNorm e 0 (timeDeriv 1 (z n) r) ^ 2 ≤ E₁)
    {l : ℕ → Λ} {c : ℕ → ℝ} (hac : Tendsto (fun n => c n - a n) atTop atTop)
    (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z n t ∈ lab (l n)) :
    ∃ n, ∃ m ≤ l n, ∀ᶠ t in atTop, z n t ∈ lab m := by
  obtain ⟨η, hη, R, hη'⟩ := hz.exists_le_energy hu hu0 hlab h hzs
  choose _ _ d hda _ hd using fun n => exists_forall_energy_lt he (hzs n) nonempty_Ici
    (fun s hs t _ hst => hE n s t hs hst) hη
  obtain ⟨C, hC⟩ := HasFlowLimits.exists_frequently_mem hu hu0 hq₀ hlab h
    (b := fun n => max (c n) (d n + n)) (fun ψ t hψ ht => hz ψ t hψ fun C =>
      (ht C).mono fun n hn => hn.trans Icc_subset_Ici_self) hzs
    (fun n => hE n _ _ le_rfl (le_max_of_le_right (le_add_of_le_of_nonneg (hda n) n.cast_nonneg)))
    hac (fun n => le_max_left _ _) hl
  obtain ⟨n, ⟨m, hm, hmz⟩, h1, h2⟩ := ((hC C le_rfl).and_eventually
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (C + R + 1)).and hη')).exists
  refine ⟨n, m, hm, ?_⟩
  by_contra hcon
  set s := max (c n) (d n + n) - C
  obtain ⟨t, h3, h4, h5⟩ := hlab.exists_notMem (hzs n) (a := s) (b := s) (l := m)
    (fun t ht => le_antisymm ht.2 ht.1 ▸ hmz) (by
      obtain ⟨t, h3, h4⟩ := ((not_eventually.1 hcon).and_eventually (eventually_ge_atTop s)).exists
      exact ⟨t, h4, h3⟩)
  have h6 : s < t := h3.lt_of_ne fun h6 => h5 (h6 ▸ hmz)
  have h7 : d n + n - C ≤ s := sub_le_sub_right (le_max_right _ _) _
  have h8 : a n ≤ d n := hda n
  have h9 : (0 : ℝ) ≤ R := R.cast_nonneg
  exact (h2 m t (fun r hr => mem_Ici.2 (by linarith [hr.1])) s h6 h4 h5).not_gt
    (hd n _ (mem_Ici.2 (by linarith)) _ (mem_Ici.2 (by linarith)) (by linarith)
      (.inr (by linarith)))

include hu hu0 hq hq₀ hlim hρ0 hρ in
/-- Trajectories for blends have limits which are trajectories. -/
private theorem hasFlowLimits_of_isBlend
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ n, IsBlend e (q n) B N (ρ n) (p n)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {J : ℕ → Set ℝ} (hz : ∀ n, IsFlowOn he u (p n) (J n) (z n))
    (hE : ∀ n s t, s ≤ t → Icc s t ⊆ J n → energy e (z n) s t ≤ E) :
    HasFlowLimits he u q₀ B N E J z := fun ψ t hψ hJ =>
  hasFlowLimit_of_isBlend hu hu0 (fun i => (hq i).comp hψ) hq₀ (fun i x hx => (hlim i x hx).comp hψ)
    (fun n => hρ0 (ψ n)) (hρ.comp hψ) (fun n => (hp (ψ n)).shift (t n))
    (fun n => isSmoothFamily_shift (hz _).1 _) fun a b hab => by
      filter_upwards [hJ (max (-a) b)] with n hn
      have h1 : Icc (a + t n) (b + t n) ⊆ J (ψ n) := (Icc_subset_Icc
        (by linarith [le_max_left (-a) b]) (by linarith [le_max_right (-a) b])).trans hn
      exact ⟨((hz (ψ n)).shift (t n)).mono fun s hs => h1 ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        (energy_shift _ _ _ _).trans_le (hE _ _ _ (by linarith) h1)⟩

include hu hu0 hq hq₀ hlim hρ0 hρ hlab in
/-- **The labels of long trajectories** have not risen shortly before their end, for infinitely many
trajectories of a sequence. -/
theorem KeepsLabels.exists_frequently_mem (h : KeepsLabels he u lab q₀ B N 0 E)
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {l : ℕ → Λ} {a b c : ℕ → ℝ} (hp : ∀ n, IsBlend e (q n) B N (ρ n) (p n))
    (hz : ∀ n, IsFlowOn he u (p n) (Icc (a n) (b n)) (z n))
    (hE : ∀ n, ∫ t in a n..b n, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hac : Tendsto (fun n => c n - a n) atTop atTop) (hcb : ∀ n, c n ≤ b n)
    (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z n t ∈ lab (l n)) :
    ∃ C, ∀ K ≥ C, ∃ᶠ n in atTop, ∃ m ≤ l n, z n (b n - K) ∈ lab m :=
  (hasFlowLimits_of_isBlend hu hu0 hq hq₀ hlim hρ0 hρ hp hz fun n _ _ hst hs => (energy_mono he
    (hz n).1 (hs ⟨le_rfl, hst⟩).1 hst (hs ⟨hst, le_rfl⟩).2).trans (hE n)).exists_frequently_mem
      hu hu0 hq₀ hlab h (fun n => (hz n).1) hE hac hcb hl

include hu hu0 hq hq₀ hlim hρ0 hρ hlab in
/-- **Labels do not rise** along all trajectories of a sequence with labels for a long time. -/
theorem KeepsLabels.exists_eventually_atTop (h : KeepsLabels he u lab q₀ B N 0 E)
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {l : ℕ → Λ} {a c : ℕ → ℝ} (hp : ∀ n, IsBlend e (q n) B N (ρ n) (p n))
    (hz : ∀ n, IsFlowOn he u (p n) (Ici (a n)) (z n))
    (hE : ∀ n s t, a n ≤ s → s ≤ t → ∫ r in s..t, fieldNorm e 0 (timeDeriv 1 (z n) r) ^ 2 ≤ E)
    (hac : Tendsto (fun n => c n - a n) atTop atTop)
    (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z n t ∈ lab (l n)) :
    ∃ n, ∃ m ≤ l n, ∀ᶠ t in atTop, z n t ∈ lab m :=
  (hasFlowLimits_of_isBlend hu hu0 hq hq₀ hlim hρ0 hρ hp hz fun n s t hst hs =>
    hE n s t (hs ⟨le_rfl, hst⟩) hst).exists_eventually_atTop hu hu0 hq₀ hlab h
      (fun n => (hz n).1) hE hac hl

include hu hu0 hq hq₀ hlim hlab in
/-- **Stationary pairs** that are limits of pairs with labels have labels, in all sequences. -/
private theorem exists_mem_of_isStationary (h : KeepsLabels he u lab q₀ B N 0 E) {w : ℕ → κ → ℝ}
    {x : ℕ → MonopoleFloer.Field Y} (hw : ∀ n i, 0 ≤ w n i) (hw1 : ∀ n, ∑ i, w n i = 1)
    (hx : ∀ n, IsStationary he u (fun x => ∑ i, w n i • q n i x) (x n))
    (h0 : ∀ n, x n ∈ limitPairs e lab) : ∃ n l, x n ∈ lab l := by
  have h1 (n : ℕ) : IsWeightFamily (fun _ => 1) (Fin.elim0 (α := ℝ)) fun i _ => w n i := by
    refine ⟨fun i => contDiff_const, fun i _ => hw n i, fun _ => hw1 n, fun i k t => ?_,
      fun i t _ => deriv_const _ _⟩
    rw [iteratedDeriv_const]
    split_ifs
    · exact (abs_of_nonneg (hw n i)).trans_le
        (hw1 n ▸ Finset.single_le_sum (fun i _ => hw n i) (Finset.mem_univ i))
    · simp
  have h2 (n : ℕ) (t : ℝ) : timeDeriv 1 (fun _ => x n) t = 0 := by
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  have h3 (n : ℕ) (a b : ℝ) : energy e (fun _ => x n) a b = 0 := by
    simp only [energy, h2, fieldNorm_zero_right]
    simp
  have h4 (n : ℕ) : IsSmoothFamily fun _ : ℝ => x n :=
    ⟨(hx n).smooth.1.comp contMDiff_snd, (hx n).smooth.2.comp contMDiff_snd⟩
  obtain ⟨n, l, hl⟩ := (hasFlowLimit_of_isBlend hu hu0 hq hq₀ hlim
    (ρ := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => Nat.one_div_pos_of_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => (h1 n).isBlend e (q n) Nat.one_div_pos_of_nat.le) (z := fun n _ => x n) h4
    (fun a b _ => .of_forall fun n => ⟨⟨h4 n, fun t _ => by
      rw [h2, (hx n).gradient_eq_zero, neg_zero]⟩, (h3 n a b).le⟩)).exists_forall_mem hu hu0 hlab h
    h4 (by simp only [h3, tendsto_const_nhds]) h0
  exact ⟨n, l, hl 0 ⟨by norm_num, by norm_num⟩⟩

end Limit

include hu hu0 hq hq₀ hlim in
/-- **Labels persist** for near perturbations. -/
theorem KeepsLabels.exists_eventually {Λ : Type*} [Preorder Λ]
    {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab) {E : ℝ}
    (h : KeepsLabels he u lab q₀ B N 0 E) :
    ∃ ρ > 0, ∀ᶠ n in atTop, KeepsLabels he u lab (q n) B N ρ E := by
  by_contra! hcon
  have h1 (j : ℕ) := ((hcon _ (Nat.one_div_pos_of_nat (n := j))).and_eventually
    (eventually_ge_atTop j)).exists
  choose n h1 hn using h1
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have h2 (j : ℕ) : (∃ (w : κ → ℝ) (x : MonopoleFloer.Field Y), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      IsStationary he u (fun x => ∑ i, w i • q (n j) i x) x ∧ x ∈ limitPairs e lab ∧
        ¬∃ l, x ∈ lab l) ∨
      ∃ (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y)
        (l : Λ), IsBlend e (q (n j)) B N (1 / ((j : ℝ) + 1)) p ∧ IsFlowOn he u p univ z ∧
          (∀ a b, a ≤ b → energy e z a b ≤ E) ∧ (∀ᶠ t in atBot, z t ∈ lab l) ∧
            ¬∃ m ≤ l, ∀ᶠ t in atTop, z t ∈ lab m := by
    by_contra h2
    exact h1 j ⟨fun hw hw1 hx h0 => not_not.1 fun h3 =>
      h2 (.inl ⟨_, _, hw, hw1, hx, ⟨hx.smooth, h0⟩, h3⟩), fun hp hz hE hl => not_not.1 fun h3 =>
        h2 (.inr ⟨_, _, _, hp, hz, hE, hl, h3⟩)⟩
  rcases frequently_or_distrib.1 (Eventually.of_forall (f := atTop) h2).frequently with h3 | h3
  all_goals
    obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop h3
    have hφ' := hn'.comp hφ.tendsto_atTop
  · choose w x hw hw1 hx h0 hx' using h4
    obtain ⟨j, hj⟩ := exists_mem_of_isStationary hu hu0 (fun i => (hq i).comp hφ') hq₀
      (fun i x hx => (hlim i x hx).comp hφ') hlab h hw hw1 hx h0
    exact hx' j hj
  · choose p z l hp hz hE hl hl' using h4
    choose T hT using fun j => eventually_atBot.1 (hl j)
    obtain ⟨j, hj⟩ := h.exists_eventually_atTop hu hu0 (fun i => (hq i).comp hφ') hq₀
      (fun i x hx => (hlim i x hx).comp hφ') (fun j => Nat.one_div_pos_of_nat (n := φ j))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) hlab
      (a := fun j => T j - j) (c := T) hp (fun j => (hz j).mono (subset_univ _))
      (fun j s t _ => hE j s t) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      fun j t ht => hT j t ht.2
    exact hl' j hj

end FurtherProofs.MonopoleKnot
