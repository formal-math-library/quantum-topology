/-
The phases of pairs relative to each other on the middle page of a plug.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple

/-!
# Phases on the middle page

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.pagePhase`: the phase of one pair relative to another.
* `SeibergWitten.HeegaardPlug.PlugField.IsClear`: pairs without zeros over a part of the surface.
* `SeibergWitten.HeegaardPlug.tuplePoints`: the points of moving tuples, with their multiplicities.
-/

open Complex ContinuousLog EmbeddedContact Filter FloerAnalysis Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

open Classical in
/-- The multiplicity of the point `p` in the tuple `q t`. -/
def tuplePoints (q : ℝ → SymmetricProductSpace S g) (t : ℝ) (p : S) : ℕ := (points (q t)).count p

omit [ChartedSpace ℂ S] in
theorem tuplePoints_eq_zero {q : ℝ → SymmetricProductSpace S g} {t : ℝ} {p : S} :
    tuplePoints q t p = 0 ↔ p ∉ points (q t) := by
  classical exact Multiset.count_eq_zero

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (d : M → Fin 3 → ℝ)

/-- The handles do not meet the pages near the middle page. -/
def IsThin : Prop := ∀ p ≠ c.symm 0, ∀ t ∈ Icc (11 / 8 : ℝ) (13 / 8), F.page (p, t) ∉ F.handles

/-- The phase of the pair `z` relative to `w` on the middle page. -/
def pagePhase (z w : MonopoleFloer.Field M) (p : S) : ℂ := phase F.field d z w (F.page (p, 3 / 2))

/-- The spinor of the pair `z` is continuous, and over `A` its part `α` has no zeros on the pages
near the middle page. -/
structure IsClear (A : Set S) (z : MonopoleFloer.Field M) : Prop where
  continuous : Continuous z.2
  ne_zero (p : S) (hp : p ∈ A) (t : ℝ) (ht : t ∈ Icc (11 / 8 : ℝ) (13 / 8)) :
    alphaPart (F.field (F.page (p, t))) (d (F.page (p, t))) (z.2 (F.page (p, t))) ≠ 0

variable {F d} {A : Set S} {z w x : MonopoleFloer.Field M} (hF : F.IsThin)
  (hA0 : c.symm 0 ∉ A) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)

include hF hA0 hd1

theorem pagePhase_mul_pagePhase {p : S} (hp : p ∈ A) : F.pagePhase d z w p * F.pagePhase d w x p =
    F.pagePhase d w w p * F.pagePhase d z x p :=
  phase_mul_phase (F.dotProduct_self _ (hF p (fun h => hA0 (h ▸ hp)) _ (by norm_num))) (hd1 _)

theorem IsClear.phase_ne_zero (hz : F.IsClear d A z) (hw : F.IsClear d A w) {p : S} (hp : p ∈ A)
    {t : ℝ} (ht : t ∈ Icc (11 / 8 : ℝ) (13 / 8)) : phase F.field d z w (F.page (p, t)) ≠ 0 :=
  LargeField.phase_ne_zero (F.dotProduct_self _ (hF p (fun h => hA0 (h ▸ hp)) t ht)) (hd1 _)
    (hz.ne_zero p hp t ht) (hw.ne_zero p hp t ht)

theorem IsClear.pagePhase_ne_zero (hz : F.IsClear d A z) (hw : F.IsClear d A w) {p : S}
    (hp : p ∈ A) : F.pagePhase d z w p ≠ 0 :=
  hz.phase_ne_zero hF hA0 hd1 hw hp (by norm_num)

omit hF hd1 in
private theorem continuousOn_phase (hd : Continuous d) (hz : Continuous z.2) (hw : Continuous w.2) :
    ContinuousOn (fun q : ℝ × S => phase F.field d z w (F.page (q.2, q.1)))
      (Icc (11 / 8) (13 / 8) ×ˢ A) :=
  (continuous_phase F.contMDiff.continuous hd continuous_id hz hw).comp_continuousOn
    (F.page.continuousOn.comp (by fun_prop) fun q hq =>
      F.mk_mem_source (fun h => hA0 (h ▸ hq.2)) ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)

variable (hd : Continuous d)
include hd

/-- The phase of a pair relative to itself is positive. -/
theorem IsClear.hasLogOn_self (hz : F.IsClear d A z) : HasLogOn (F.pagePhase d z z) A := by
  have h1 : ContinuousOn (F.pagePhase d z z) A :=
    (continuousOn_phase hA0 hd hz.continuous hz.continuous).comp
      (f := fun p : S => ((3 / 2 : ℝ), p)) (by fun_prop) fun p hp => ⟨by norm_num, hp⟩
  have h2 (p : S) (hp : p ∈ A) : F.pagePhase d z z p ∈ slitPlane := by
    rw [pagePhase, phase_self (F.dotProduct_self _ (hF p (fun h => hA0 (h ▸ hp)) _ (by norm_num)))
      (hd1 _)]
    exact ofReal_mem_slitPlane.2 (pow_pos (norm_pos_iff.2 (hz.ne_zero p hp _ (by norm_num))) 2)
  exact ⟨fun p => log (F.pagePhase d z z p), h1.clog h2,
    fun p hp => (exp_log (slitPlane_ne_zero (h2 p hp))).symm⟩

/-- **The phase on another page** is the same up to the exponential of a function. -/
theorem IsClear.hasLogOn_div (hA : IsCompact A) (hz : F.IsClear d A z) (hw : F.IsClear d A w)
    {t : ℝ} (ht : t ∈ Icc (11 / 8 : ℝ) (13 / 8)) :
    HasLogOn (fun p => F.pagePhase d z w p / phase F.field d z w (F.page (p, t))) A :=
  have h1 : uIcc t (3 / 2) ⊆ Icc (11 / 8 : ℝ) (13 / 8) := uIcc_subset_Icc ht (by norm_num)
  hasLogOn_div_of_uIcc (F := fun t p => phase F.field d z w (F.page (p, t))) hA
    ((continuousOn_phase hA0 hd hz.continuous hw.continuous).mono (prod_mono h1 Subset.rfl))
    fun _ ht _ hp => hz.phase_ne_zero hF hA0 hd1 hw hp (h1 ht)

end PlugField

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- Late fields have no handles near the middle page. -/
theorem IsThinning.eventually_isThin (hF : IsThinning F) (hT : 6 < T) :
    ∀ᶠ n in atTop, (F n).IsThin := by
  filter_upwards [hF.eventually_handles (1 / 8) (by norm_num)] with n hn p hp t ht hpt
  obtain ⟨t', ht', he⟩ := hn _ hpt
  rw [← hF.winding_eq n, (F n).winding_page _ ((F n).mk_mem_source hp
    ⟨by linarith [ht.1], by linarith [ht.2]⟩), ← zero_add (t' * I : ℂ), ← ofReal_zero] at he
  have h1 : |t' - 1| < 1 / 8 ∨ |t' - 2| < 1 / 8 := ht'
  rw [abs_lt, abs_lt] at h1
  have h2 := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨?_, ?_⟩) he
  · subst h2
    rcases h1 with h1 | h1 <;> linarith [ht.1, ht.2]
  all_goals rcases h1 with h1 | h1 <;> linarith [ht.1, ht.2]

/-- Near a point of the pages late fields are equal. -/
theorem IsThinning.exists_eventually_field_eq (hF : IsThinning F) {y : M}
    (hy : y ∈ (F 0).page.target) : ∃ v : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧
      ∃ U ∈ 𝓝 y, ∀ᶠ n in atTop, ∀ y ∈ U, (F n).field y = v y ∧ v y ⬝ᵥ v y = 1 := by
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    eventually_prod_iff.1 (hF.eventually_notMem_handles y (.inl (.inl hy)))
  obtain ⟨N, hN⟩ := hF.exists_frame_eq y (.inl (.inl hy))
  obtain ⟨n, hn, hnN⟩ := (hp.and (eventually_ge_atTop N)).exists
  refine ⟨(F n).field, (F n).contMDiff, _, inter_mem hq hN, ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm x hx
  exact ⟨ExactField.field_eq ((hF.form_eq m).trans (hF.form_eq n).symm) fun k =>
    (hx.2 m hm k).trans (hx.2 n hnN k).symm, (F n).dotProduct_self x (hpq hn hx.1)⟩

/-- The coordinates on the pages are smooth. -/
theorem IsThinning.exists_contMDiffOn_pageMap [IsManifold 𝓘(ℂ) ω S] (hF : IsThinning F) {q : ℂ × S}
    (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) :
    ∃ W, IsOpen W ∧ (q.1, chartAt ℂ q.2 q.2) ∈ W ∧ ContMDiffOn 𝓘(ℝ, ℂ × ℂ)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun y => (F 0).pageMap (y.1, (chartAt ℂ q.2).symm y.2)) W := by
  obtain ⟨n, hn, hn'⟩ := ((hF.eventually_notMem_handles _ (.inl (.inl
    ((F 0).page.map_source hq)))).curry.and (hF.eventually_notMem _ hq)).exists
  obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
    ((((F 0).page.continuousAt hq).eventually hn).and (inter_mem hn'
      ((F 0).page.open_source.mem_nhds hq)))
  have hκ := (chartAt ℂ q.2).continuousOn_symm
  refine ⟨_, ?_, ?_, ((F n).isBox_discMap (F 0).isSmoothChart_page (h := (F 0).height) (U := U)
    (fun x hx => (hU x hx).2.2) (fun x hx => ?_) (fun x hx => (F n).dotProduct_self _ (hU x hx).1)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.2)).contMDiffOn⟩
  · exact ((hκ.comp continuousOn_snd fun x hx => hx).prodMk (by fun_prop)).isOpen_inter_preimage
      ((chartAt ℂ q.2).open_target.preimage continuous_snd) hUo
  · refine ⟨(chartAt ℂ q.2).map_source (mem_chart_source ℂ q.2), ?_⟩
    change ((chartAt ℂ q.2).symm (chartAt ℂ q.2 q.2), _) ∈ U
    rwa [(chartAt ℂ q.2).left_inv (mem_chart_source ℂ q.2)]
  · rw [← hF.page_eq n, ← hF.height_eq n]
    exact (F n).isProductAt_page x (hF.page_eq n ▸ (hU x hx).2.2) (hU x hx).2.1

end SeibergWitten.HeegaardPlug
