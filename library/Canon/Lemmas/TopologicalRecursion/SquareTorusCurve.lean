/-
The square torus with the function `℘`.
-/
import Canon.Lemmas.Manifold.SquareTorus
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Topology.Compactness.Lindelof

/-!
# The curve `ℂ / (ℤ + iℤ)` with `m = ℘`

The points where `log ℘` is a coordinate, loops that avoid the others, and the space of
holomorphic one-forms, written against `d log ℘`: the multiples of `dz`.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ComplexConjugate

namespace TopologicalRecursion.SquareTorusCurve

open Manifold.SquareTorus Manifold

/-- The square torus is connected. -/
instance connectedSpace : ConnectedSpace SquareTorus :=
  inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- The periods `1` and `i`. -/
def periods : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩


/-- The Gaussian integers are periods. -/
theorem int_add_int_mem_lattice (a b : ℤ) : (a : ℂ) + b * Complex.I ∈ periods.lattice :=
  PeriodPair.mem_lattice.2 ⟨a, b, by simp [periods]⟩

/-- Two points with one image differ by a period. -/
theorem exists_int_of_proj_eq {z w : ℂ} (h : proj z = proj w) :
    ∃ a b : ℤ, w = z + ((a : ℂ) + b * Complex.I) := by
  have h1 : ((w.re - z.re : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact (congrArg Prod.fst h).symm
  have h2 : ((w.im - z.im : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact (congrArg Prod.snd h).symm
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  simp only [zsmul_eq_mul, mul_one] at ha hb
  exact ⟨a, b, Complex.ext (by simp; linarith) (by simp; linarith)⟩

/-- A translation by a period does not move the image. -/
theorem proj_add_int (z : ℂ) (a b : ℤ) : proj (z + ((a : ℂ) + b * Complex.I)) = proj z :=
  Prod.ext (by simp [proj]) (by simp [proj])

/-- An elliptic function descends. -/
theorem periodic_of_proj_eq {α : Type*} {f : ℂ → α}
    (hf : ∀ z : ℂ, ∀ l : periods.lattice, f (z + l) = f z) {z w : ℂ} (h : proj z = proj w) :
    f w = f z := by
  obtain ⟨a, b, rfl⟩ := exists_int_of_proj_eq h
  exact hf z ⟨_, int_add_int_mem_lattice a b⟩

/-- The function `m = ℘`. -/
def torusM (q : SquareTorus) : ℂ :=
  periods.weierstrassP (lift q)

/-- The form `dz`, against `du = d℘ / ℘`. -/
def torusEta (q : SquareTorus) : ℂ :=
  periods.weierstrassP (lift q) / periods.derivWeierstrassP (lift q)

/-- `log ℘` is a coordinate at `q`: `℘` is finite, not `0` and has non-zero differential. -/
def IsCoordinatePoint (q : SquareTorus) : Prop :=
  AnalyticAt ℂ (torusM ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ∧ torusM q ≠ 0 ∧
    deriv (torusM ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0

/-- `m` upstairs is `℘`. -/
theorem torusM_proj (z : ℂ) : torusM (proj z) = periods.weierstrassP z :=
  (periodic_of_proj_eq periods.weierstrassP_add_coe (proj_lift (proj z))).symm

/-- `dz` upstairs is `℘ / ℘'` against `du`. -/
theorem torusEta_proj (z : ℂ) : torusEta (proj z) = periods.weierstrassP z /
    periods.derivWeierstrassP z := by
  rw [torusEta, ← periodic_of_proj_eq periods.weierstrassP_add_coe (proj_lift (proj z)),
    ← periodic_of_proj_eq periods.derivWeierstrassP_add_coe (proj_lift (proj z))]

/-- The inverse charts are the projection. -/
theorem chartAt_symm (q : SquareTorus) : ⇑(chartAt ℂ q).symm = proj := by
  rw [chartAt_eq]
  simp [isLocalHomeomorph_proj.localInverseAt_symm]

/-- A chart gives a point over its point. -/
theorem proj_chartAt_self (q : SquareTorus) : proj (chartAt ℂ q q) = q := by
  rw [← chartAt_symm q]
  exact (chartAt ℂ q).left_inv (mem_chart_source ℂ q)

/-- `m` in a chart is `℘`. -/
theorem comp_chartAt_symm (q : SquareTorus) : torusM ∘ (chartAt ℂ q).symm = periods.weierstrassP :=
  funext fun z => by rw [Function.comp_apply, chartAt_symm, torusM_proj]

/-- `℘'` is `0` on the lattice by convention. -/
theorem notMem_lattice_of_deriv_ne_zero {z : ℂ} (h : periods.derivWeierstrassP z ≠ 0) : z ∉
    periods.lattice := fun hz =>
  h (periods.derivWeierstrassP_coe ⟨z, hz⟩)

/-- The points where `log ℘` is a coordinate. -/
theorem mem_logRegularSet_proj {z : ℂ} :
    IsCoordinatePoint (proj z) ↔
      periods.weierstrassP z ≠ 0 ∧ periods.derivWeierstrassP z ≠ 0 := by
  have hp : proj (chartAt ℂ (proj z) (proj z)) = proj z := proj_chartAt_self _
  show (AnalyticAt ℂ (torusM ∘ (chartAt ℂ (proj z)).symm) (chartAt ℂ (proj z) (proj z)) ∧
    torusM (proj z) ≠ 0 ∧ deriv (torusM ∘ (chartAt ℂ (proj z)).symm)
      (chartAt ℂ (proj z) (proj z)) ≠ 0) ↔ _
  rw [comp_chartAt_symm, torusM_proj, periods.deriv_weierstrassP,
    ← periodic_of_proj_eq periods.derivWeierstrassP_add_coe hp]
  refine ⟨fun h => h.2, fun h => ⟨periods.analyticOnNhd_weierstrassP _
    (notMem_lattice_of_deriv_ne_zero ?_), h⟩⟩
  rw [← periodic_of_proj_eq periods.derivWeierstrassP_add_coe hp]
  exact h.2

/-- The lattice is countable. -/
theorem countable_lattice : (periods.lattice : Set ℂ).Countable :=
  (countable_range fun n : ℤ × ℤ => (n.1 : ℂ) * periods.ω₁ + n.2 * periods.ω₂).mono fun z hz => by
    obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 hz
    exact ⟨(a, b), h⟩

/-- The plane without the lattice is connected. -/
theorem isPreconnected_compl_lattice : IsPreconnected (periods.latticeᶜ : Set ℂ) :=
  (countable_lattice.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]
    norm_num)).isPreconnected

/-- The zeros of a function that is analytic and not identically zero off the lattice are
countable. -/
theorem countable_zeros {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f periods.latticeᶜ)
    (hne : ¬EqOn f 0 periods.latticeᶜ) :
    {z | z ∉ periods.lattice ∧ f z = 0}.Countable := by
  refine IsLindelof.countable_of_isDiscrete (HereditarilyLindelofSpace.isLindelof _) ?_
  rw [isDiscrete_iff_nhdsNE]
  rintro a ⟨ha, -⟩
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  rcases (hf a ha).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_compl_lattice ha
      h) hne
  · filter_upwards [h] with z hz hz' using hz hz'.2

/-- `℘` is not constant. -/
theorem not_eqOn_const (c : ℂ) : ¬EqOn (fun z => periods.weierstrassP z - c) 0 periods.latticeᶜ :=
    by
  intro h
  have h1 : periods.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (periods.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hz0
    exact sub_eq_zero.1 (h fun hl => hz ⟨hl, hz0⟩)
  have h2 := periods.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr h1] at h2
  by_cases hc : c = 0
  · subst hc
    rw [meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)] at h2
    exact absurd h2 (by decide)
  · rw [(analyticAt_const (v := c) (x := (0 : ℂ))).meromorphicOrderAt_eq,
      analyticAt_const.analyticOrderAt_eq_zero.2 hc] at h2
    simp at h2

/-- `℘'` is not zero. -/
theorem not_eqOn_deriv : ¬EqOn periods.derivWeierstrassP 0 periods.latticeᶜ := by
  intro h
  refine not_eqOn_const (periods.weierstrassP (periods.ω₁ / 2)) fun z hz => sub_eq_zero.2 ?_
  exact periods.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero
    isPreconnected_compl_lattice periods.differentiableOn_weierstrassP
    (fun w hw => by rw [periods.deriv_weierstrassP]; exact h hw) hz
    periods.ω₁_div_two_notMem_lattice

/-- The special points of `m` upstairs: its poles and zeros and those of `dm`. -/
def special : Set ℂ :=
  {z | periods.weierstrassP z = 0 ∨ periods.derivWeierstrassP z = 0}

/-- There are countably many special points. -/
theorem countable_special : special.Countable := by
  refine ((countable_lattice.union (countable_zeros periods.analyticOnNhd_weierstrassP ?_)).union
    (countable_zeros periods.analyticOnNhd_derivWeierstrassP not_eqOn_deriv)).mono ?_
  · simpa using not_eqOn_const 0
  · intro z hz
    by_cases hl : z ∈ periods.lattice
    · exact Or.inl (Or.inl hl)
    · exact hz.elim (fun h => Or.inl (Or.inr ⟨hl, h⟩)) fun h => Or.inr ⟨hl, h⟩

/-- Off them `log ℘` is a coordinate. -/
theorem mem_regular {z : ℂ} (hz : z ∉ special) :
    IsCoordinatePoint (proj z) :=
  mem_logRegularSet_proj.2 ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩

/-- General offsets exist. -/
theorem exists_offset : ∃ x y y' : ℝ, (∀ z ∈ special, z.re ≠ x) ∧ (∀ z ∈ special, z.im ≠ y) ∧
    (∀ z ∈ special, z.im ≠ y') ∧ ∀ n : ℤ, y' ≠ y + n := by
  obtain ⟨x, hx⟩ := ((countable_special.image Complex.re).dense_compl ℝ).nonempty
  obtain ⟨y, hy⟩ := ((countable_special.image Complex.im).dense_compl ℝ).nonempty
  obtain ⟨y', hy'⟩ := (((countable_special.image Complex.im).union
    (countable_range fun n : ℤ => y + n)).dense_compl ℝ).nonempty
  exact ⟨x, y, y', fun z hz h => hx ⟨z, hz, h⟩, fun z hz h => hy ⟨z, hz, h⟩,
    fun z hz h => hy' (Or.inl ⟨z, hz, h⟩), fun n h => hy' (Or.inr ⟨n, h.symm⟩)⟩

/-- The loop through `c` with velocity `v`. -/
def loop (c v : ℂ) (t : ℝ) : SquareTorus :=
  proj (c + t * v)

/-- Loops are of class `C¹`. -/
theorem contMDiff_loop (c v : ℂ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (loop c v) := by
  have hproj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 proj :=
    isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl fun x y h =>
      ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
        Eventually.of_forall (exists_translation h)⟩
  exact hproj.comp
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff

/-- The velocity of a loop in the chart. -/
theorem deriv_chartAt_loop (c v : ℂ) (s : ℝ) :
    deriv (chartAt ℂ (loop c v s) ∘ loop c v) s = v := by
  set q := loop c v s
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := c + s * v) (proj_chartAt_self q).symm
  have htarget : chartAt ℂ q q ∈ (isLocalHomeomorph_proj.localInverseAt (lift q)).target := by
    have := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    simpa [chartAt_eq] using this
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := c + s * v)
    (φ := fun w => w + ((a : ℂ) + b * Complex.I)) (continuous_id.add continuous_const).continuousAt
    he.symm (Eventually.of_forall fun w => proj_add_int w a b) htarget
  have hline : HasDerivAt (fun t : ℝ => c + t * v + ((a : ℂ) + b * Complex.I)) v s := by
    simpa using ((((hasDerivAt_id s).ofReal_comp).mul_const v).const_add c).add_const
      ((a : ℂ) + b * Complex.I)
  refine (hline.congr_of_eventuallyEq ?_).deriv
  have hc : ContinuousAt (fun t : ℝ => c + t * v) s := by fun_prop
  filter_upwards [hc.eventually key] with t ht
  simpa [chartAt_eq, loop] using ht

/-- The speed of `u = log ℘` along a loop. -/
theorem deriv_torusM_loop {c v : ℂ} {t : ℝ} (h : c + t * v ∉ special) :
    deriv (torusM ∘ loop c v) t = periods.derivWeierstrassP (c + t * v) * v := by
  have hl := notMem_lattice_of_deriv_ne_zero fun h' => h (Or.inr h')
  have e : torusM ∘ loop c v = fun s : ℝ => periods.weierstrassP (c + s * v) := funext fun s =>
      torusM_proj _
  have h1 : HasDerivAt periods.weierstrassP (periods.derivWeierstrassP (c + t * v)) (c + t * v) :=
      by
    rw [← periods.deriv_weierstrassP]
    exact (periods.analyticOnNhd_weierstrassP _ hl).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => c + s * v) v t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const v).const_add c
  rw [e]
  exact (h1.comp t h2).deriv

/-- `dz` is holomorphic. -/
theorem isHolomorphicLogForm_torusEta :
    (∀ p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝 (chartAt ℂ p p),
    IsCoordinatePoint ((chartAt ℂ p).symm z) →
      torusEta ((chartAt ℂ p).symm z) * logDeriv (torusM ∘ (chartAt ℂ p).symm) z = h z) :=
  fun q => by
  refine ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun z hz => ?_⟩
  rw [chartAt_symm] at hz ⊢
  have h := mem_logRegularSet_proj.1 hz
  rw [torusEta_proj, show torusM ∘ proj = periods.weierstrassP from funext torusM_proj,
      logDeriv_apply,
    periods.deriv_weierstrassP]
  field_simp [h.1, h.2]

/-- A holomorphic form is a multiple of `dz`. -/
theorem exists_const {f : SquareTorus → ℂ}
    (hf : (∀ p, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝 (chartAt ℂ p p),
    IsCoordinatePoint ((chartAt ℂ p).symm z) →
      f ((chartAt ℂ p).symm z) * logDeriv (torusM ∘ (chartAt ℂ p).symm) z = h z)) :
    ∃ c, ∀ q, IsCoordinatePoint q → f q = c * torusEta q := by
  set g : ℂ → ℂ := fun z => f (proj z) * (periods.derivWeierstrassP z / periods.weierstrassP z)
      with hg
  have hgper : ∀ z : ℂ, ∀ a b : ℤ, g (z + ((a : ℂ) + b * Complex.I)) = g z := fun z a b => by
    simp only [hg, proj_add_int,
      periods.weierstrassP_add_coe z ⟨_, int_add_int_mem_lattice a b⟩,
      periods.derivWeierstrassP_add_coe z ⟨_, int_add_int_mem_lattice a b⟩]
  let Germ : ℂ → (ℂ → ℂ) → Prop := fun a h =>
    AnalyticAt ℂ h a ∧ ∀ᶠ z in 𝓝 a, z ∉ special → g z = h z
  have shift : ∀ (a : ℂ) (h : ℂ → ℂ) (j k : ℤ), Germ (a + ((j : ℂ) + k * Complex.I)) h →
      Germ a fun z => h (z + ((j : ℂ) + k * Complex.I)) := by
    intro a h j k hh
    refine ⟨hh.1.comp (f := fun z => z + ((j : ℂ) + k * Complex.I))
      (analyticAt_id.add analyticAt_const), ?_⟩
    have hc : Continuous fun z : ℂ => z + ((j : ℂ) + k * Complex.I) := by fun_prop
    filter_upwards [(hc.tendsto a).eventually hh.2] with z hz hzs
    rw [← hgper z j k]
    refine hz fun hs => hzs ?_
    rcases hs with hs | hs
    · exact Or.inl (by rwa [periods.weierstrassP_add_coe z ⟨_, int_add_int_mem_lattice j k⟩] at hs)
    · exact Or.inr
        (by rwa [periods.derivWeierstrassP_add_coe z ⟨_, int_add_int_mem_lattice j k⟩] at hs)
  have hex : ∀ a : ℂ, ∃ h, Germ a h := by
    intro a
    obtain ⟨j, k, he⟩ := exists_int_of_proj_eq (z := a) (proj_chartAt_self (proj a)).symm
    obtain ⟨h, ha, hev⟩ := hf (proj a)
    rw [he] at ha hev
    refine ⟨_, shift a h j k ⟨ha, hev.mono fun z hz hzs => ?_⟩⟩
    rw [chartAt_symm] at hz
    have := hz (mem_regular hzs)
    rwa [show torusM ∘ proj = periods.weierstrassP from funext torusM_proj, logDeriv_apply,
      periods.deriv_weierstrassP] at this
  have huniq : ∀ a h h', Germ a h → Germ a h' → h a = h' a := by
    intro a h h' H H'
    have hne : (𝓝[specialᶜ] a).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 ((countable_special.dense_compl ℝ) a)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[specialᶜ] a)
      (H.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (H'.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (H.2.and H'.2), self_mem_nhdsWithin] with z hz hzs
    exact (hz.1 hzs).symm.trans (hz.2 hzs)
  choose h hh using hex
  set F : ℂ → ℂ := fun z => h z z with hF
  have hnear : ∀ a, F =ᶠ[𝓝 a] h a := fun a => by
    filter_upwards [(hh a).1.eventually_analyticAt, (hh a).2.eventually_nhds] with z h1 h2
    exact huniq z (h z) (h a) (hh z) ⟨h1, h2⟩
  have hd : Differentiable ℂ F := fun a =>
    (hh a).1.differentiableAt.congr_of_eventuallyEq (hnear a)
  have hper : ∀ (z : ℂ) (a b : ℤ), F (z + ((a : ℂ) + b * Complex.I)) = F z := fun z a b =>
    (huniq z (h z) _ (hh z) (shift z _ a b (hh _))).symm
  have hbd : Bornology.IsBounded (range F) := by
    have hK : Bornology.IsBounded
        ((F ∘ Complex.equivRealProdCLM.symm) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
      ((isCompact_Icc.prod isCompact_Icc).image
        (hd.continuous.comp Complex.equivRealProdCLM.symm.continuous)).isBounded
    refine hK.subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (proj_lift (proj z))
    refine ⟨((lift (proj z)).re, (lift (proj z)).im), ⟨?_, ?_⟩, ?_⟩
    · have := (AddCircle.equivIco (1 : ℝ) 0 (proj z).1).2
      simp only [zero_add, mem_Ico] at this
      exact ⟨this.1, this.2.le⟩
    · have := (AddCircle.equivIco (1 : ℝ) 0 (proj z).2).2
      simp only [zero_add, mem_Ico] at this
      exact ⟨this.1, this.2.le⟩
    · have e : Complex.equivRealProdCLM.symm ((lift (proj z)).re, (lift (proj z)).im) =
          lift (proj z) := Complex.equivRealProdCLM.symm_apply_apply _
      rw [Function.comp_apply, e]
      conv_rhs => rw [he, hper]
  refine ⟨F 0, fun q hq => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, proj z = q := ⟨_, proj_lift q⟩
  have hz := mem_logRegularSet_proj.1 hq
  have hzs : z ∉ special := fun hs => hs.elim hz.1 hz.2
  rw [← hd.apply_eq_apply_of_bounded hbd z 0, hF, torusEta_proj]
  show f (proj z) = h z z * _
  rw [← (hh z).2.self_of_nhds hzs, hg]
  field_simp [hz.1, hz.2]

/-- The horizontal loop at height `y`. -/
def cycleA (y : ℝ) : Fin 1 → ℝ → SquareTorus :=
  fun _ => loop ((y : ℂ) * Complex.I) 1

/-- The vertical loop at abscissa `x`. -/
def cycleB (x : ℝ) : Fin 1 → ℝ → SquareTorus :=
  fun _ => loop (x : ℂ) Complex.I

/-- The unit loops are closed. -/
theorem loop_periodic {c v : ℂ} (hv : v = 1 ∨ v = Complex.I) : Function.Periodic (loop c v) 1 :=
  fun t => by
    rcases hv with rfl | rfl
    · show proj _ = proj _
      rw [show c + ((t + 1 : ℝ) : ℂ) * 1 = c + t * 1 + ((1 : ℤ) + (0 : ℤ) * Complex.I) by
        push_cast; ring, proj_add_int]
    · show proj _ = proj _
      rw [show c + ((t + 1 : ℝ) : ℂ) * Complex.I =
        c + t * Complex.I + ((0 : ℤ) + (1 : ℤ) * Complex.I) by push_cast; ring, proj_add_int]

/-- They are simple. -/
theorem loop_injOn {c v : ℂ} (hv : v = 1 ∨ v = Complex.I) : InjOn (loop c v) (Ico 0 1) := by
  intro s hs t ht h
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq h
  have hk : ∃ k : ℤ, t - s = k := by
    rcases hv with rfl | rfl
    · exact ⟨a, by have := congrArg Complex.re he; simp at this; linarith⟩
    · exact ⟨b, by have := congrArg Complex.im he; simp at this; linarith⟩
  obtain ⟨k, hk⟩ := hk
  have : |(k : ℝ)| < 1 := by rw [← hk, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [this, Int.cast_zero, sub_eq_zero] at hk
  exact hk.symm

/-- Loops at general offsets avoid the special points. -/
theorem regular_cycles {x y : ℝ} (hx : ∀ z ∈ special, z.re ≠ x) (hy : ∀ z ∈ special, z.im ≠ y)
    (t : ℝ) :
    (y : ℂ) * Complex.I + t * 1 ∉ special ∧ (x : ℂ) + t * Complex.I ∉ special :=
  ⟨fun h => hy _ h (by simp), fun h => hx _ h (by simp)⟩

/-- The horizontal loop traversed at half speed: on `[0, 1]` it is not closed. -/
def halfA (y : ℝ) : Fin 1 → ℝ → SquareTorus :=
  fun _ => loop ((y : ℂ) * Complex.I) (1 / 2)

/-- The parameter with the classes of `0` and `1 / 2` exchanged. -/
def jumpShift (t : ℝ) : ℝ :=
  if Int.fract t = 0 ∨ Int.fract t = 1 / 2 then t + 1 / 2 else t

/-- The horizontal loop in this parameter: a discontinuous closed curve. -/
def jumpA (y : ℝ) : Fin 1 → ℝ → SquareTorus :=
  fun i t => cycleA y i (jumpShift t)

/-- The parameter exchange commutes with integer translations. -/
theorem jumpShift_add_one (t : ℝ) : jumpShift (t + 1) = jumpShift t + 1 := by
  simp only [jumpShift, Int.fract_add_one]
  split_ifs <;> ring

/-- It is its own inverse up to a period. -/
theorem jumpShift_twice (t : ℝ) : ∃ n : ℤ, jumpShift (jumpShift t) = t + n := by
  unfold jumpShift
  split_ifs with h1 h2
  · exact ⟨1, by push_cast; ring⟩
  · exfalso
    apply h2
    rcases h1 with h1 | h1
    · exact Or.inr (Int.fract_eq_iff.2 ⟨by norm_num, by norm_num, ⌊t⌋, by
        rw [← Int.self_sub_fract t, h1]; ring⟩)
    · exact Or.inl (Int.fract_eq_iff.2 ⟨le_rfl, one_pos, ⌊t⌋ + 1, by
        push_cast; rw [← Int.self_sub_fract t, h1]; ring⟩)
  · exact ⟨0, by simp⟩

end TopologicalRecursion.SquareTorusCurve

end
