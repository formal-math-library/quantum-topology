/-
The labels of limits of trajectories of monopole Floer theory, up to gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LimitLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Transform
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FamilyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Labels and gauge transformations

Trajectories of monopole Floer theory converge up to gauge transformations, and these move the
labels. We compare the labels of trajectories with those of their limits in the same gauge.

## Main definition

* `FurtherProofs.MonopoleKnot.IsLabelling.move`: the labels after a gauge transformation.

## Main results

* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_move_le`,
  `FurtherProofs.MonopoleKnot.KeepsLabels.eventually_le_move`: early and late labels of limits.
* `FurtherProofs.MonopoleKnot.KeepsLabels.exists_frequently_move_le`: labels do not rise between
  two limits of the same trajectories.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [CompactSpace Y] [T2Space Y] in
/-- The perturbations of a tame family at times at which they rest. -/
theorem IsTameFamily.of_forall_eq {m : ℕ∞}
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
    {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {r : ℝ}
    (h : ∀ n, ∀ t ∈ Ioo (r - 1) (r + 2), p n t = q n) : IsTameFamily he u m fun n _ => q n where
  smooth n z hz := by
    have h1 (t : ℝ) : (fun s => q n (z s)) =ᶠ[𝓝 t] fun s => p n (s + (r - t)) (z s) := by
      filter_upwards [Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs
      rw [h n _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have h2 (t : ℝ) := hp.isSmoothFamily_shift n (r - t) hz
    have h3 (x : ℝ × Y) := continuousAt_fst.eventually (h1 x.1)
    exact ⟨fun x => ((h2 x.1).1 x).congr_of_eventuallyEq ((h3 x).mono fun y hy =>
      congrFun (congrArg Prod.fst hy) y.2), fun x => ((h2 x.1).2 x).congr_of_eventuallyEq
        ((h3 x).mono fun y hy => congrFun (congrArg Prod.snd hy) y.2)⟩
  apply_gaugeField n _ g hg x hx := by
    rw [← h n r ⟨by simp, by simp⟩]
    exact hp.apply_gaugeField n r g hg x hx
  linear_bound := hp.linear_bound.imp fun B hB n _ x hx => by
    rw [← h n r ⟨by simp, by simp⟩]
    exact hB n r x hx
  covariant_bound R := (hp.covariant_bound R).imp fun C hC n s c z hc hz hR => by
    refine (setIntegral_congr_fun measurableSet_Icc fun t ht => ?_).trans_le (hC n r c z hc hz hR)
    have h1 : (fun s => q n (z s)) =ᶠ[𝓝 t] fun s => p n (s + r) (z s) := by
      filter_upwards [Ioo_mem_nhds (show -1 < t by linarith [ht.1]) (show t < 2 by linarith [ht.2])]
        with s hs
      rw [h n _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    have h2 (y : Y) : deriv (fun s => (q n (z s)).2 y) t =
        deriv (fun s => (p n (s + r) (z s)).2 y) t := (h1.fun_comp fun x => x.2 y).deriv_eq
    have h3 (y : Y) (i : Fin 3) : deriv (fun s => (q n (z s)).1 y i) t =
        deriv (fun s => (p n (s + r) (z s)).1 y i) t := (h1.fun_comp fun x => x.1 y i).deriv_eq
    simp only [h1.eq_of_nhds, h2, h3]
  cauchy j s l z hj hjm hl hz h0 := (hp.cauchy j r l z hj hjm hl hz h0).congr fun i =>
    pathNormNat_congr j fun t ht => by
      filter_upwards [Ioo_mem_nhds (show -1 < t by linarith [ht.1]) (show t < 2 by linarith [ht.2])]
        with s hs
      have hs' : s + r ∈ Ioo (r - 1) (r + 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [Pi.sub_apply, h _ _ hs']

/-- **Paths which converge** do so after shifts of the time which converge. -/
theorem TendsToPath.shift_of_tendsto (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (h : TendsToPath e univ z w) (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    {r : ℕ → ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀)) :
    TendsToPath e univ (fun n s => z n (s + r n)) fun s => w (s + r₀) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hwr (r : ℝ) := isSmoothFamily_shift hw r
  have hzr (n : ℕ) := isSmoothFamily_shift (hz n) (r n)
  refine (tendsToPath_iff he hzr (hwr r₀)).2 fun a _ b _ k => ?_
  have hc := isLocalFrameOn_cylinderFrame he
  have h1 : TendsToPath e univ (fun n s => w (s + r n)) fun s => w (s + r₀) :=
    tendsToPath_of_isSupClose he (fun n => hwr _) (hwr r₀) fun a _ b _ k =>
      isSupClose_of_contMDiff hc (f := fun p : ℝ × ℝ × Y => cylinderField w (p.2.1 + p.1, p.2.2))
        ((contMDiff_cylinderField hw).comp ((contMDiff_snd.fst.add contMDiff_fst).prodMk
          contMDiff_snd.snd)) hr (isCompact_Icc.prod isCompact_univ) k
  have h2 := (tendsToPath_iff he (fun n => hwr (r n)) (hwr r₀)).1 h1 a (mem_univ _) b (mem_univ _) k
  have h3 := (tendsToPath_iff he hz hw).1 h (a + r₀ - 1) (mem_univ _) (b + r₀ + 1) (mem_univ _) k
  have h4 := h3.add h2
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hr.eventually (Ioo_mem_nhds (sub_one_lt r₀) (lt_add_one r₀))] with n hn
  have hd := (contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw)
  have h5 := sobolevSize_add_le hc (K := Icc a b ×ˢ univ) (k := k)
    ((contMDiff_cylinderField (hzr n)).sub (contMDiff_cylinderField (hwr (r n))))
    ((contMDiff_cylinderField (hwr (r n))).sub (contMDiff_cylinderField (hwr r₀)))
  have h6 := sobolevSize_comp_add he (r n) ((measurableSet_Icc (a := a + r n) (b := b + r n)).prod
    (MeasurableSet.univ (α := Y))) k hd
  have h7 := sobolevSize_mono (e := cylinderFrame e) (k := k)
    (f := cylinderField (z n) - cylinderField w) (prod_mono_left (t := (univ : Set Y))
      (Icc_subset_Icc (show a + r₀ - 1 ≤ a + r n by linarith [hn.1])
        (show b + r n ≤ b + r₀ + 1 by linarith [hn.2])))
  refine (h5.trans' (le_of_eq ?_)).trans (add_le_add (Eq.trans_le ?_ h7) le_rfl)
  · refine congrArg _ (funext fun p => ?_)
    exact (sub_add_sub_cancel _ _ _).symm
  · refine Eq.trans (congrArg (fun K => sobolevSize (cylinderFrame e) K k _) (ext fun p => ?_)) h6
    simp

section Labels

variable (hu0 : ∀ x, u x ≠ 0) {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab)

open Classical in
/-- The labels after a gauge transformation. -/
def IsLabelling.move (hlab : IsLabelling he u lab) (g : Y → ℂ) : Λ → Λ :=
  if hg : g ∈ gaugeGroup Y then (hlab.exists_gaugeField_mem hg).choose else id

variable {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
include hg

omit [CompactSpace Y] [T2Space Y] in
/-- Gauge transformations respect the order of the labels. -/
theorem IsLabelling.monotone_move : Monotone (hlab.move g) := by
  rw [move, dif_pos hg]
  exact (hlab.exists_gaugeField_mem hg).choose_spec.1

omit [CompactSpace Y] [T2Space Y] in
/-- The label of a gauge transform. -/
theorem IsLabelling.gaugeField_mem {l : Λ} {x : MonopoleFloer.Field Y} (hx : x ∈ lab l)
    (hxs : IsSmoothField x) : gaugeField he u g x ∈ lab (hlab.move g l) := by
  rw [move, dif_pos hg]
  exact (hlab.exists_gaugeField_mem hg).choose_spec.2 l x hx hxs

omit [CompactSpace Y] [T2Space Y] in
include hu0 in
/-- The labels after a gauge transformation and its inverse. -/
theorem IsLabelling.move_inv_move {l : Λ} {x : MonopoleFloer.Field Y} (hx : x ∈ lab l)
    (hxs : IsSmoothField x) (hgx : IsSmoothField (gaugeField he u g x)) :
    hlab.move g⁻¹ (hlab.move g l) = l := by
  have h1 := hlab.gaugeField_mem (inv_mem_gaugeGroup hg) (hlab.gaugeField_mem hg hx hxs) hgx
  rw [gaugeField_inv_gaugeField hu0 hg] at h1
  exact hlab.eq_of_mem h1 hx

end Labels

section Windows

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q₀ : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTameFamily he u ⊤ fun n _ => q n) (hq₀ : IsTame he u q₀)
  (hlim : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (q n x - q₀ x)) atTop (𝓝 0))
  {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field Y)} (hlab : IsLabelling he u lab)
  {N : ℕ} {E : ℝ} (h : KeepsLabels he u lab (fun _ : Unit => q₀) (fun _ => 1) N 0 E)
  {z : ℕ → ℝ → MonopoleFloer.Field Y}
include hu hu0 hq hq₀ hlim h

/-- **Labels do not rise between two limits** of the same trajectories at different times. -/
theorem KeepsLabels.exists_frequently_move_le {a b : ℕ → ℝ}
    (hab : Tendsto (fun n => b n - a n) atTop atTop)
    (hz : ∀ n, IsFlowOn he u (fun _ => q n) (Icc (a n) (b n)) (z n))
    (hE : ∀ n s t, a n ≤ s → s ≤ t → t ≤ b n →
      ∫ r in s..t, fieldNorm e 0 (timeDeriv 1 (z n) r) ^ 2 ≤ E)
    {g g' : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) (hg' : ∀ n, g' n ∈ gaugeGroup Y)
    {v v' : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v)
    (hzv : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n (t + a n))) v)
    (hv' : IsFlowOn he u (fun _ => q₀) (Iic 0) v')
    (hvE : ∀ s t, s ≤ t → t ≤ 0 → ∫ r in s..t, fieldNorm e 0 (timeDeriv 1 v' r) ^ 2 ≤ E)
    (hzv' : TendsToPath e univ (fun n t => gaugeField he u (g' n) (z n (t + b n))) v')
    {m : Λ} (hm : ∀ᶠ t in atTop, v t ∈ lab m) :
    ∃ m', (∀ᶠ t in atBot, v' t ∈ lab m') ∧
      ∃ᶠ n in atTop, hlab.move (g' n)⁻¹ m' ≤ hlab.move (g n)⁻¹ m := by
  have hzs (n : ℕ) := (hz n).1
  have hgz {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) (c : ℕ → ℝ) (n : ℕ) :
      IsSmoothFamily fun t => gaugeField he u (g n) (z n (t + c n)) :=
    isSmoothFamily_gaugeField he hu hu0 (isSmoothFamily_shift (hzs n) _) (G := fun _ => g n)
      ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hm.and (eventually_ge_atTop 0))
  -- later and later parts of the trajectories near the times `a n` have the label of `v`
  have h1 (i : ℕ) := (((hlab.eventually_forall_mem hzv (hgz hg a) hv (a := t₀) (b := t₀ + i)
    fun t ht => (ht₀ t ht.1).1).and (hab.eventually_ge_atTop (t₀ + i))).and
      (eventually_ge_atTop i)).exists
  choose ψ h1 hψ using h1
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  have hback {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {c : ℕ → ℝ} {n : ℕ} {t : ℝ} {m : Λ}
      (ht : gaugeField he u (g n) (z n (t + c n)) ∈ lab m) :
      z n (t + c n) ∈ lab (hlab.move (g n)⁻¹ m) := by
    have h2 := hlab.gaugeField_mem (inv_mem_gaugeGroup (hg n)) ht
      (isSmoothField_slice (hgz hg c n) t)
    rwa [gaugeField_inv_gaugeField hu0 (hg n)] at h2
  obtain ⟨C, hC⟩ := h.exists_frequently_mem_const hu hu0 hq hq₀ hlim hlab hψ'
    (l := fun i => hlab.move (g (ψ i))⁻¹ m) (a := fun i => a (ψ i) + t₀) (b := fun i => b (ψ i))
    (c := fun i => a (ψ i) + t₀ + i)
    (fun i => (hz _).mono (Icc_subset_Icc_left (by linarith [(ht₀ t₀ le_rfl).2])))
    (fun i => hE _ _ _ (by linarith [(ht₀ t₀ le_rfl).2])
      (by linarith [(h1 i).2, (i.cast_nonneg : (0 : ℝ) ≤ i)]) le_rfl)
    (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) (fun i => by linarith [(h1 i).2])
    (fun i t ht => by
      simpa using hback hg (c := a) (t := t - a (ψ i))
        ((h1 i).1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h2 (t : ℝ) (ht : t ≤ -C) : ∃ᶠ i in atTop, ∃ m₁ ≤ hlab.move (g (ψ i))⁻¹ m,
      z (ψ i) (t + b (ψ i)) ∈ lab m₁ := by
    simpa [add_comm] using hC (-t) (by linarith)
  have hzψ := hzv'.comp hψ'
  obtain ⟨m', hm'⟩ := h.exists_eventually_mem hu hu0 (fun _ => hq₀) hlab (isBlend_const q₀ le_rfl)
    hv' hvE ((eventually_le_atBot (-C)).mono fun t ht k r hr => by
      obtain ⟨i, ⟨m₁, -, hi⟩, hi'⟩ := ((h2 t ht).and_eventually (hzψ.eventually_fieldNorm_le he
        (fun i => hgz hg' b (ψ i)) hv'.1 (mem_univ (t - 1)) (mem_univ (t + 1)) (by linarith) k
          (half_pos hr))).exists
      exact ⟨_, _, hlab.gaugeField_mem (hg' (ψ i)) hi (isSmoothField_slice (hzs _) _),
        isSmoothField_slice (hgz hg' b (ψ i)) t,
          (hi' t ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hr)⟩)
  obtain ⟨t, ht, ht'⟩ := (hm'.and (eventually_le_atBot (-C))).exists
  refine ⟨m', hm', hψ'.frequently (((h2 t ht').and_eventually (hlab.eventually_forall_mem hzψ
    (fun i => hgz hg' b (ψ i)) hv'.1 (a := t) (b := t)
      fun s hs => le_antisymm hs.2 hs.1 ▸ ht)).mono ?_)⟩
  rintro i ⟨⟨m₁, hm₁, h3⟩, h4⟩
  exact hlab.eq_of_mem (hback hg' (h4 t ⟨le_rfl, le_rfl⟩)) h3 ▸ hm₁

variable {v : ℝ → MonopoleFloer.Field Y} {T : ℝ} {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
  (hv : IsSmoothFamily v) (hzv : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) v)
  {l : ℕ → Λ}
include hg hv hzv

/-- **Early labels of limits** up to gauge transformations. -/
theorem KeepsLabels.exists_move_le (hz : ∀ n, IsFlowOn he u (fun _ => q n) (Iic T) (z n))
    (hE : ∀ n a b, a ≤ b → b ≤ T → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hl : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (l n)) :
    ∃ m, (∀ᶠ t in atBot, v t ∈ lab m) ∧ ∀ᶠ n in atTop, hlab.move (g n)⁻¹ m ≤ l n := by
  have hgz (n : ℕ) := (hz n).gaugeField hu hu0 (hg n)
    fun t _ x hx => hq.apply_gaugeField n t _ (hg n) x hx
  have hzs (n : ℕ) (t : ℝ) := isSmoothField_slice (hz n).1 t
  obtain ⟨m, hm, h1⟩ := h.exists_eventually_atBot hu hu0 hq hq₀ hlim hlab hv hzv
    (l := fun n => hlab.move (g n) (l n)) (T := T) hgz (fun n a b hab hb => by
      simpa only [timeDeriv_gaugeField he _ (hz n).1, fieldNorm_zero_turnField hu0 (hg n)] using
        hE n a b hab hb) fun n => (hl n).mono fun t ht => hlab.gaugeField_mem (hg n) ht (hzs n t)
  refine ⟨m, hm, h1.mono fun n hn => ?_⟩
  obtain ⟨t, ht⟩ := (hl n).exists
  exact (hlab.monotone_move (inv_mem_gaugeGroup (hg n)) hn).trans_eq
    (hlab.move_inv_move hu0 (hg n) ht (hzs n t) (isSmoothField_slice (hgz n).1 t))

/-- **Late labels of limits** up to gauge transformations. -/
theorem KeepsLabels.eventually_le_move (hz : ∀ n, IsFlowOn he u (fun _ => q n) (Ici T) (z n))
    (hE : ∀ n a b, a ≤ b → T ≤ a → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hl : ∀ n, ∀ᶠ t in atTop, z n t ∈ lab (l n)) {m : Λ} (hm : ∀ᶠ t in atTop, v t ∈ lab m) :
    ∀ᶠ n in atTop, l n ≤ hlab.move (g n)⁻¹ m := by
  have hgz (n : ℕ) := (hz n).gaugeField hu hu0 (hg n)
    fun t _ x hx => hq.apply_gaugeField n t _ (hg n) x hx
  have hzs (n : ℕ) (t : ℝ) := isSmoothField_slice (hz n).1 t
  have h1 := h.eventually_le_of_atTop hu hu0 hq hq₀ hlim hlab hv hzv
    (l := fun n => hlab.move (g n) (l n)) (T := T) hgz (fun n a b hab ha => by
      simpa only [timeDeriv_gaugeField he _ (hz n).1, fieldNorm_zero_turnField hu0 (hg n)] using
        hE n a b hab ha)
    (fun n => (hl n).mono fun t ht => hlab.gaugeField_mem (hg n) ht (hzs n t)) hm
  refine h1.mono fun n hn => ?_
  obtain ⟨t, ht⟩ := (hl n).exists
  exact (hlab.move_inv_move hu0 (hg n) ht (hzs n t) (isSmoothField_slice (hgz n).1 t)).ge.trans
    (hlab.monotone_move (inv_mem_gaugeGroup (hg n)) hn)

end Windows

end FurtherProofs.MonopoleKnot
