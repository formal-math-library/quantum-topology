/-
Half cylinders over the ends of a bifold have bounded geometry.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Pieces
import Canon.Lemmas.GaugeAnalysis.ExcisionWeights

/-!
# Bounded geometry of a bifold with cylindrical ends

The compact parts of the charts of a bifold have bounded geometry, and so do the half cylinders over
the compact parts of the charts of a cylindrical end, for a connection which has a limit there.

## Main results

* `FarTopology.Excision.CovariantNorm.isTame_of_isCompact`: compact parts.
* `FarTopology.Excision.CovariantNorm.isTame_halfCylinder`: half cylinders.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb
open InstantonFloer (christoffel partialDeriv)

noncomputable section

namespace FarTopology.Excision.CovariantNorm

open FourTorus (toTriple)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S w₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {P : BifoldBundle A} {g : BifoldMetric A} {B : FrameOneForm A}
  {i : A.Index} {D : Set (Coord 4)}

theorem contDiffOn_christoffel (g : BifoldMetric A) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun z : Coord 4 => fun μ ν ρ => christoffel (chartGram g i) z.ofLp μ ν ρ)
      (A.domain i) :=
  contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => contDiffOn_pi.2 fun ρ =>
    contDiffOn_ofLp (D := chartDomain A i) (InstantonFloer.contDiffOn_christoffel
      (isOpen_chartDomain i) (contDiffOn_chartGram g i) (fun _ hx => g.posDef_gram i _ hx) μ ν ρ)

theorem contDiffOn_chartForm_ofLp (hB : P.IsConnection B) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun z : Coord 4 => chartForm B i z.ofLp) (A.domain i) :=
  contDiffOn_pi.2 fun μ => toTriple.contDiff.comp_contDiffOn (hB.1 i μ)

/-- Bounds of the connection and of the Christoffel symbols. -/
theorem exists_bound_coefficients (hB : P.IsConnection B) (hD : D ⊆ A.domain i) (j : ℕ)
    (h1 : ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (fun z => chartForm B i z.ofLp) z‖ ≤ c)
    (h2 : ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (fun z : Coord 4 => fun μ ν ρ =>
      christoffel (chartGram g i) z.ofLp μ ν ρ) z‖ ≤ c) :
    ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (coefficients g B i) z‖ ≤ c := by
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2
  refine ⟨max b c, fun z hz => ?_⟩
  have hn := (A.isOpen_domain i).mem_nhds (hD hz)
  have e := iteratedFDeriv_prodMk (i := j) (((contDiffOn_chartForm_ofLp hB i).contDiffAt hn).of_le
    (mod_cast le_top)) (((contDiffOn_christoffel g i).contDiffAt hn).of_le (mod_cast le_top)) le_rfl
  refine (congrArg norm e).trans_le ?_
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hb z hz) (hc z hz)

/-- **Compact parts** of a chart are tame. -/
theorem isTame_of_isCompact (g : BifoldMetric A) (hB : P.IsConnection B) (hD : IsCompact D)
    (h : D ⊆ A.domain i) : IsTame g B i D where
  measurableSet := hD.measurableSet
  subset := h
  exists_bound j := exists_bound_coefficients hB h j
    (exists_bound_of_isCompact (A.isOpen_domain i) h hD (contDiffOn_chartForm_ofLp hB i) j)
    (exists_bound_of_isCompact (A.isOpen_domain i) h hD (contDiffOn_christoffel g i) j)
  exists_isCompact := ⟨D, h, hD, fun z hz => ⟨z, hz, rfl⟩⟩

/-! ### Half cylinders -/

section Time

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T T' : Set ℝ} (hT : IsOpen T)
  (hT' : T' ⊆ T) {U C : Set (Coord 3)} (hU : IsOpen U) (hC : C ⊆ U)
include hT hT' hU hC

/-- Bounds in the coordinates of time and place. -/
theorem exists_bound_timeSpace {f : Coord 4 → F}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => f (timeCons q.1 q.2)) (T ×ˢ U)) (j : ℕ)
    (h : ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => f (timeCons q.1 q.2)) p‖ ≤ c) :
    ∃ c : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C}, ‖iteratedFDeriv ℝ j f z‖ ≤ c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun z hz => ?_⟩
  have hΩ : IsOpen (T ×ˢ U) := hT.prod hU
  have hΩ' : IsOpen (timeSpaceCLM ⁻¹' (T ×ˢ U)) := hΩ.preimage timeSpaceCLM.continuous
  have hz' : z ∈ timeSpaceCLM ⁻¹' (T ×ˢ U) := ⟨hT' hz.1, hC hz.2⟩
  have e : f = (fun q : ℝ × Coord 3 => f (timeCons q.1 q.2)) ∘ timeSpaceCLM :=
    funext fun z => congrArg f (timeCons_spacePart z).symm
  have h1 := timeSpaceCLM.iteratedFDerivWithin_comp_right hf hΩ.uniqueDiffOn hΩ'.uniqueDiffOn hz'
    (i := j) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hΩ' hz', iteratedFDerivWithin_of_isOpen _ hΩ hz', ← e] at h1
  refine (congrArg norm h1).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => norm_timeSpaceCLM_le)).trans (hc _ ⟨hz.1, hz.2⟩)

end Time

/-- The Christoffel symbols of a metric which a translation preserves. -/
theorem christoffel_add {G : InstantonFloer.Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {x v : InstantonFloer.Coord} (h : G =ᶠ[𝓝 x] fun y => G (y + v)) (μ ν ρ : Fin 4) :
    christoffel G x μ ν ρ = christoffel G (x + v) μ ν ρ := by
  have h1 (a b c : Fin 4) :
      partialDeriv a (fun y => G y b c) x = partialDeriv a (fun y => G y b c) (x + v) := by
    have h2 : (fun y => G y b c) =ᶠ[𝓝 x] fun y => G (y + v) b c := h.fun_comp fun M => M b c
    rw [partialDeriv, h2.fderiv_eq, fderiv_comp_add_right (f := fun y => G y b c), partialDeriv]
  simp only [christoffel, h1, h.eq_of_nhds]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S₃ w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S₃} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
  {T T' : Set ℝ} (e : CylindricalEnd g g₃ collar T)
include e

/-- The Christoffel symbols on an end do not depend on the time. -/
theorem christoffel_timeCons {i : A₃.Index} {t t' : ℝ} (ht : t ∈ T) (ht' : t' ∈ T) {x : Coord 3}
    (hx : x ∈ A₃.domain i) (μ ν ρ : Fin 4) :
    christoffel (chartGram g (e.index i)) (timeCons t x).ofLp μ ν ρ =
      christoffel (chartGram g (e.index i)) (timeCons t' x).ofLp μ ν ρ := by
  set v : Coord 4 := timeCons (t' - t) 0 with hv
  have hxv : (timeCons t x).ofLp + v.ofLp = (timeCons t' x).ofLp := funext fun k => by
    cases k using Fin.cases <;> simp [timeCons, hv]
  have h1 {y : InstantonFloer.Coord} (hy : y ∈ chartDomain A (e.index i)) :
      chartGram g (e.index i) y = productGram (g₃.gram i (spacePart (WithLp.toLp 2 y))) := by
    have hy' : WithLp.toLp 2 y ∈ A.domain (e.index i) := hy
    rw [e.domain_index] at hy'
    rw [← e.gram_index i _ hy'.1 _ hy'.2, timeCons_spacePart, chartGram]
  have h2 {s : ℝ} (hs : s ∈ T) : (timeCons s x).ofLp ∈ chartDomain A (e.index i) := by
    show timeCons s x ∈ A.domain (e.index i)
    rw [e.domain_index]
    exact ⟨hs, (spacePart_timeCons s x).symm ▸ hx⟩
  rw [← hxv]
  refine christoffel_add ?_ μ ν ρ
  filter_upwards [(isOpen_chartDomain (e.index i)).mem_nhds (h2 ht),
    (continuous_add_const v.ofLp).continuousAt.preimage_mem_nhds
      ((isOpen_chartDomain (e.index i)).mem_nhds (hxv ▸ h2 ht'))] with y hy hy'
  rw [h1 hy, h1 hy']
  congr 2
  ext k
  simp [spacePart, hv, timeCons]

variable {c : MarkedConnection A univ w₄} {α : MarkedConnection A₃ univ w}
  (hc : e.IsAsymptotic c α T')
include hc

/-- The components of the connection are bounded over the half cylinders, with all derivatives. -/
theorem exists_bound_form (hT : IsOpen T) (hT' : T' ⊆ T) {i : A₃.Index} {C : Set (Coord 3)}
    (hC : IsCompact C) (h : C ⊆ A₃.domain i) (j : ℕ) (μ : Fin 4) :
    ∃ b : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C},
      ‖iteratedFDeriv ℝ j (fun z => c.form (e.index i) z μ) z‖ ≤ b := by
  have hs (μ : Fin 4) : ContDiffOn ℝ ∞
      (fun q : ℝ × Coord 3 => c.form (e.index i) (timeCons q.1 q.2) μ) (T ×ˢ A₃.domain i) := by
    refine (c.isConnection.1 (e.index i) μ).comp (f := fun q : ℝ × Coord 3 => timeCons q.1 q.2)
      ((contDiff_euclidean.2 fun k => ?_).contDiffOn) fun q hq => ?_
    · cases k using Fin.cases <;> simp [timeCons] <;> fun_prop
    · rw [e.domain_index]
      exact ⟨hq.1, (spacePart_timeCons q.1 q.2).symm ▸ hq.2⟩
  refine exists_bound_timeSpace hT hT' (A₃.isOpen_domain i) h (hs μ) j ?_
  obtain ⟨δ, hδ, hb⟩ := hc.2.2.2
  obtain ⟨b, hb⟩ := hb i C hC h j
  have h2 {r t : ℝ} (hr : r ≤ b * Real.exp (-δ * |t|)) : r ≤ |b| :=
    hr.trans ((mul_le_mul_of_nonneg_right (le_abs_self b) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg b) (Real.exp_le_one_iff.2 (by
        have := abs_nonneg t
        nlinarith))))
  cases μ using Fin.cases with
  | zero =>
    refine ⟨|b|, fun p hp => h2 (t := p.1) (Eq.trans_le ?_ (hb p.1 hp.1 p.2 hp.2).1)⟩
    refine congrArg (fun f : ℝ × Coord 3 → End3 => ‖iteratedFDeriv ℝ j f p‖) (funext fun q => ?_)
    exact (sub_zero _).symm
  | succ k =>
    obtain ⟨b', hb'⟩ := GaugeAnalysis.ExcisionWeights.exists_bound_comp_snd T' (A₃.isOpen_domain i) h
      hC (α.isConnection.1 i k) j
    refine ⟨|b| + b', fun p hp => ?_⟩
    have hn : T ×ˢ A₃.domain i ∈ 𝓝 p :=
      (hT.prod (A₃.isOpen_domain i)).mem_nhds ⟨hT' hp.1, h hp.2⟩
    have hα : ContDiffAt ℝ ∞ (fun q : ℝ × Coord 3 => α.form i q.2 k) p :=
      ((α.isConnection.1 i k).contDiffAt ((A₃.isOpen_domain i).mem_nhds (h hp.2))).comp p
        contDiff_snd.contDiffAt
    have e1 : (fun q : ℝ × Coord 3 => c.form (e.index i) (timeCons q.1 q.2) k.succ) =
        (fun q => c.form (e.index i) (timeCons q.1 q.2) k.succ - α.form i q.2 k) +
          fun q => α.form i q.2 k := funext fun q => (sub_add_cancel _ _).symm
    rw [e1, iteratedFDeriv_add_apply ((((hs k.succ).contDiffAt hn).sub hα).of_le (mod_cast le_top))
      (hα.of_le (mod_cast le_top))]
    exact (norm_add_le _ _).trans (add_le_add (h2 (t := p.1) ((hb p.1 hp.1 p.2 hp.2).2 k))
      (hb' p hp))

/-- The connection is bounded over the half cylinders, with all derivatives. -/
theorem exists_bound_chartForm (hT : IsOpen T) (hT' : T' ⊆ T) {i : A₃.Index} {C : Set (Coord 3)}
    (hC : IsCompact C) (h : C ⊆ A₃.domain i) (j : ℕ) :
    ∃ b : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C},
      ‖iteratedFDeriv ℝ j (fun z => chartForm c.form (e.index i) z.ofLp) z‖ ≤ b := by
  choose b hb using exists_bound_form e hc hT hT' hC h j
  refine ⟨‖toTriple‖ * ∑ μ, |b μ|, fun z hz => ?_⟩
  have hn := (A.isOpen_domain (e.index i)).mem_nhds (halfCylinder_subset e hT' h hz)
  refine GaugeAnalysis.ExcisionWeights.norm_iteratedFDeriv_le_of_apply (fun μ => (contDiffOn_pi.1
    (contDiffOn_chartForm_ofLp c.isConnection (e.index i)) μ).contDiffAt hn)
      (mul_nonneg toTriple.opNorm_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun μ => ?_
  have h1 := toTriple.norm_iteratedFDeriv_comp_left
    ((c.isConnection.1 (e.index i) μ).contDiffAt hn) (n := j) (mod_cast le_top)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ toTriple.opNorm_nonneg)
  exact (hb μ z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun μ _ => abs_nonneg (b μ)) (Finset.mem_univ μ)))

/-- **Half cylinders** over the compact parts of the charts of an end are tame for a connection with
a limit. -/
theorem isTame_halfCylinder (hT : IsOpen T) (hT' : T' ⊆ T) (hTc : IsClosed T') {i : A₃.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (h : C ⊆ A₃.domain i) :
    IsTame g c.form (e.index i) {z | z 0 ∈ T' ∧ spacePart z ∈ C} where
  measurableSet := measurableSet_halfCylinder hTc hC
  subset := halfCylinder_subset e hT' h
  exists_bound j := by
    refine exists_bound_coefficients c.isConnection (halfCylinder_subset e hT' h) j
      (exists_bound_chartForm e hc hT hT' hC h j) ?_
    exact exists_bound_of_time hT hT' (A₃.isOpen_domain i) h hC
      (e.domain_index i ▸ contDiffOn_christoffel g (e.index i))
      (fun t ht t' ht' x hx => funext₃ fun μ ν ρ => christoffel_timeCons e ht ht' hx μ ν ρ) j
  exists_isCompact := by
    obtain rfl | ⟨t, ht⟩ := T'.eq_empty_or_nonempty
    · exact ⟨∅, empty_subset _, isCompact_empty, fun z hz => hz.1.elim⟩
    have h1 : Continuous (timeCons t) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
      cases k using Fin.cases <;> simp <;> fun_prop)
    refine ⟨timeCons t '' C, ?_, hC.image h1, fun z hz => ⟨_, mem_image_of_mem _ hz.2, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [e.domain_index]
      exact ⟨hT' ht, (spacePart_timeCons t x).symm ▸ h hx⟩
    · rw [e.gram_index i _ (hT' ht) _ (h hz.2), ← e.gram_index i _ (hT' hz.1) _ (h hz.2),
        timeCons_spacePart]

end FarTopology.Excision.CovariantNorm
