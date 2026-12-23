/-
The shadow diagrams of a standard skein triple of relative band germs.
-/
import Canon.Lemmas.Skein.Fibred.StandardShadow
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.ShadowUnique
import Canon.Lemmas.Skein.RelFibred.StandardGerm

/-!
# The shadow diagrams of a standard skein triple of relative band germs

Let three relative band germs of a fibred three-manifold over a surface with boundary be, over a
square of a fibre chart, the standard crossing and its two standard smoothings
(`Skein.RelFibred.IsCrossingGermOn`, `Skein.RelFibred.IsSmoothingGermOn`), with the same germs
away from the square.  Then their shadow diagrams on the marked surface form a Kauffman triple.
This is the step from the skein relation of relative links to the Kauffman relation of diagrams
with arcs; for closed band germs it is `Skein.Fibred.IsCrossingGerm.isKauffmanTriple`.

## Main results

* `Skein.RelFibred.IsCrossingGermOn.exists_shadow_eq_iff`,
  `Skein.RelFibred.IsSmoothingGermOn.exists_shadow_eq_iff`: over the square the shadow of a
  standard crossing is the pair of axes, and the shadow of a standard smoothing is the shadow of
  its arcs.
* `Skein.RelFibred.IsCrossingGermOn.apply_eq_zero_of_not_sameParam`,
  `Skein.RelFibred.IsSmoothingGermOn.sameParam_of_proj_eq`: over the square the only double
  point of a standard crossing is the centre, and a standard smoothing with flat arcs has none.
* `Skein.RelFibred.IsShadowDiagramOn.mark_eq_of_forall_sameParam`: a shadow diagram marks
  nothing off the double points of the shadows.
* `Skein.RelFibred.IsCrossingGermOn.mark_eq`: the mark of the shadow diagram of a standard
  crossing at the centre.
* `Skein.RelFibred.IsCrossingGermOn.isKauffmanTriple`: the shadow diagrams of a standard
  crossing and of its two standard smoothings form a Kauffman triple.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
  {ρ δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### Points of the centre lines in a fibre chart -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point of a centre line of a relative band germ with ends in standard position whose
shadow lies in the domain of the base chart of a fibre chart is a point `ψ q` of the chart, and
the first two coordinates of `q` are the chart coordinates of the shadow. -/
theorem IsRelBandGerm.exists_eq_apply (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) (hψ : IsFibreChart o p e ψ)
    {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) :
    ∃ q, relGerm b a x (σ, 0) = ψ q ∧ q 0 = e (p (relGerm b a x (σ, 0))) 0 ∧
      q 1 = e (p (relGerm b a x (σ, 0))) 1 :=
  hψ.exists_eq_apply
    (hba.isInteriorPoint_relGerm (hba.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc)) hsrc

/-! ### The centre lines of a standard crossing over the square -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Near a parameter of a centre line of a standard crossing whose point `ψ q` lies over the
square, the centre line is the upper or the lower strand of the standard crossing run through
at constant speed. -/
theorem IsCrossingGermOn.exists_eventually_core {N : ℕ} {g : Fin N → ℝ × ℝ → W}
    {per : Fin N → Bool} (h : IsCrossingGermOn o p e ψ ρ g per) {x : Fin N} {σ : ℝ}
    (hσ : σ ∈ window per x) {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < ρ) (h1 : |q 1| < ρ)
    (hq : g x (σ, 0) = ψ q) :
    ∃ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (c w : ℝ), (S = overStrip ∨ S = underStrip) ∧
      w ≠ 0 ∧ q = S (c + w * σ, 0) ∧ ∀ᶠ r in 𝓝 σ, g x (r, 0) = ψ (S (c + w * r, 0)) := by
  obtain ⟨S, c, w, ε, hS, hw, -, hev⟩ := h.strip x σ hσ q h0 h1 hq
  have hcont : Filter.Tendsto (fun r : ℝ => ((r, 0) : ℝ × ℝ)) (𝓝 σ) (𝓝 (σ, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto σ
  have hev' : ∀ᶠ r in 𝓝 σ, g x (r, 0) = ψ (S (c + w * r, 0)) := by
    filter_upwards [hcont.eventually hev] with r hr
    simpa using hr
  exact ⟨S, c, w, hS, hw, h.chart.injective (hq.symm.trans hev'.self_of_nhds), hev'⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The shadow of a standard crossing over the square is the pair of axes.** -/
theorem IsCrossingGermOn.exists_shadow_eq_iff
    (h : IsCrossingGermOn o p e ψ ρ (relGerm b a) (relPer n m))
    (hba : IsRelBandGerm I s χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {y : F} (hy : y ∈ e.source) (h0 : |e y 0| < ρ)
    (h1 : |e y 1| < ρ) :
    (∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y) ↔
      e y 0 = 0 ∨ e y 1 = 0 := by
  constructor
  · rintro ⟨x, σ, hσ, rfl⟩
    obtain ⟨q, hq, hq0, hq1⟩ := hba.exists_eq_apply hps hst h.chart hσ hy
    obtain ⟨S, c, w, hS, -, hqS, -⟩ :=
      h.exists_eventually_core hσ (hq0 ▸ h0) (hq1 ▸ h1) hq
    rcases hS with rfl | rfl
    · right
      rw [← hq1, hqS, overStrip_apply_one]
      simp
    · left
      rw [← hq0, hqS, underStrip_apply_zero]
      simp
  · rintro (h0' | h1')
    · obtain ⟨x, σ, hσ, hxσ⟩ := h.under_mem (e y 1) h1
      refine ⟨x, σ, hσ, ?_⟩
      rw [hxσ]
      exact h.chart.proj_eq_of_apply_eq hy (by rw [underStrip_apply_zero, h0']; simp)
        (by rw [underStrip_apply_one])
    · obtain ⟨x, σ, hσ, hxσ⟩ := h.over_mem (e y 0) h0
      refine ⟨x, σ, hσ, ?_⟩
      rw [hxσ]
      exact h.chart.proj_eq_of_apply_eq hy (by rw [overStrip_apply_zero])
        (by rw [overStrip_apply_one, h1']; simp)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The only double point of a standard crossing over the square is the centre.** -/
theorem IsCrossingGermOn.apply_eq_zero_of_not_sameParam
    (h : IsCrossingGermOn o p e ψ ρ (relGerm b a) (relPer n m))
    (hba : IsRelBandGerm I s χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {x x' : Fin (n + m)} {σ σ' : ℝ}
    (hσ : σ ∈ window (relPer n m) x) (hσ' : σ' ∈ window (relPer n m) x')
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) (h0 : |e (p (relGerm b a x (σ, 0))) 0| < ρ)
    (h1 : |e (p (relGerm b a x (σ, 0))) 1| < ρ)
    (heq : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)))
    (hne : ¬ SameParam (relPer n m) x x' σ σ') :
    e (p (relGerm b a x (σ, 0))) 0 = 0 ∧ e (p (relGerm b a x (σ, 0))) 1 = 0 := by
  obtain ⟨q, hq, hq0, hq1⟩ := hba.exists_eq_apply hps hst h.chart hσ hsrc
  obtain ⟨q', hq', hq0', hq1'⟩ := hba.exists_eq_apply hps hst h.chart hσ' (heq ▸ hsrc)
  rw [← heq] at hq0' hq1'
  obtain ⟨S, c, w, hS, -, hqS, -⟩ := h.exists_eventually_core hσ (hq0 ▸ h0) (hq1 ▸ h1) hq
  obtain ⟨S', c', w', hS', -, hqS', -⟩ :=
    h.exists_eventually_core hσ' (hq0' ▸ h0) (hq1' ▸ h1) hq'
  have hne' : q ≠ q' := by
    rintro rfl
    exact hne (hba.sameParam hσ hσ' (hq.trans hq'.symm))
  rcases hS with rfl | rfl <;> rcases hS' with rfl | rfl
  · exfalso
    apply hne'
    have ht : c + w * σ = c' + w' * σ' := by
      have := hq0.trans hq0'.symm
      rwa [hqS, hqS', overStrip_apply_zero, overStrip_apply_zero] at this
    rw [hqS, hqS', ht]
  · refine ⟨?_, ?_⟩
    · rw [← hq0', hqS', underStrip_apply_zero]
      simp
    · rw [← hq1, hqS, overStrip_apply_one]
      simp
  · refine ⟨?_, ?_⟩
    · rw [← hq0, hqS, underStrip_apply_zero]
      simp
    · rw [← hq1', hqS', overStrip_apply_one]
      simp
  · exfalso
    apply hne'
    have ht : c + w * σ = c' + w' * σ' := by
      have := hq1.trans hq1'.symm
      rwa [hqS, hqS', underStrip_apply_one, underStrip_apply_one] at this
    rw [hqS, hqS', ht]

/-! ### The centre lines of a standard smoothing -/

section Smoothing

variable {C : Set (EuclideanSpace ℝ (Fin 3))} {N : ℕ} {g : Fin N → ℝ × ℝ → W}
  {per : Fin N → Bool} {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
  {δ' : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The shadow of a standard smoothing over the square is the shadow of its arcs.** -/
theorem IsSmoothingGermOn.exists_shadow_eq_iff (hψ : IsFibreChart o p e ψ)
    (h : IsSmoothingGermOn p e ψ ρ C g per (relGerm b' a') (relPer n' m'))
    (hba' : IsRelBandGerm I s χ δ' b' a') (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {y : F} (hy : y ∈ e.source) (h0 : |e y 0| < ρ)
    (h1 : |e y 1| < ρ) :
    (∃ x, ∃ σ ∈ window (relPer n' m') x, p (relGerm b' a' x (σ, 0)) = y) ↔
      ∃ q ∈ C, q 0 = e y 0 ∧ q 1 = e y 1 := by
  constructor
  · rintro ⟨x, σ, hσ, rfl⟩
    obtain ⟨q, hq, hq0, hq1⟩ := hba'.exists_eq_apply hps hst hψ hσ hy
    exact ⟨q, h.arc x σ hσ q (hq0 ▸ h0) (hq1 ▸ h1) hq, hq0, hq1⟩
  · rintro ⟨q, hqC, hq0, hq1⟩
    obtain ⟨x, σ, hσ, hxσ⟩ := h.arc_mem q hqC (hq0 ▸ h0) (hq1 ▸ h1)
    exact ⟨x, σ, hσ, by rw [hxσ]; exact hψ.proj_eq_of_apply_eq hy hq0 hq1⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A standard smoothing with flat arcs has no double point over the square.** -/
theorem IsSmoothingGermOn.sameParam_of_proj_eq (hψ : IsFibreChart o p e ψ)
    (h : IsSmoothingGermOn p e ψ ρ C g per (relGerm b' a') (relPer n' m'))
    (hC : ∀ q ∈ C, q 2 = 0) (hba' : IsRelBandGerm I s χ δ' b' a')
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {x x' : Fin (n' + m')}
    {σ σ' : ℝ} (hσ : σ ∈ window (relPer n' m') x) (hσ' : σ' ∈ window (relPer n' m') x')
    (hsrc : p (relGerm b' a' x (σ, 0)) ∈ e.source)
    (h0 : |e (p (relGerm b' a' x (σ, 0))) 0| < ρ) (h1 : |e (p (relGerm b' a' x (σ, 0))) 1| < ρ)
    (heq : p (relGerm b' a' x (σ, 0)) = p (relGerm b' a' x' (σ', 0))) :
    SameParam (relPer n' m') x x' σ σ' := by
  obtain ⟨q, hq, hq0, hq1⟩ := hba'.exists_eq_apply hps hst hψ hσ hsrc
  obtain ⟨q', hq', hq0', hq1'⟩ := hba'.exists_eq_apply hps hst hψ hσ' (heq ▸ hsrc)
  rw [← heq] at hq0' hq1'
  have hqC := h.arc x σ hσ q (hq0 ▸ h0) (hq1 ▸ h1) hq
  have hqC' := h.arc x' σ' hσ' q' (hq0' ▸ h0) (hq1' ▸ h1) hq'
  have hqq : q = q' := by
    ext j
    fin_cases j
    · exact hq0.trans hq0'.symm
    · exact hq1.trans hq1'.symm
    · exact (hC q hqC).trans (hC q' hqC').symm
  exact hba'.sameParam hσ hσ' (by rw [hq, hq', hqq])

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Away from the closed square of half side `5/2` the shadow of a standard smoothing is the
shadow of the system that is smoothed. -/
theorem IsSmoothingGermOn.exists_shadow_eq_iff_of_notMem {N' : ℕ} {g' : Fin N' → ℝ × ℝ → W}
    {per' : Fin N' → Bool} (h : IsSmoothingGermOn p e ψ ρ C g per g' per') {y : F}
    (hy : y ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) :
    (∃ x, ∃ σ ∈ window per' x, p (g' x (σ, 0)) = y) ↔
      ∃ x, ∃ σ ∈ window per x, p (g x (σ, 0)) = y := by
  constructor
  · rintro ⟨x, σ, hσ, rfl⟩
    obtain ⟨x', σ', hσ', hpt⟩ := h.sameGermsOver.1.exists_core_eq hσ hy
    exact ⟨x', σ', hσ', by rw [hpt]⟩
  · rintro ⟨x, σ, hσ, rfl⟩
    obtain ⟨x', σ', hσ', hpt⟩ := h.sameGermsOver.2.exists_core_eq hσ hy
    exact ⟨x', σ', hσ', by rw [hpt]⟩

end Smoothing

/-! ### Marks -/

/-- **A shadow diagram marks nothing off the double points.**  At a point of the surface which
is not the shadow of two different parameter points of the centre lines, a shadow diagram of a
relative band germ with ends in standard position and regular shadows marks nothing. -/
theorem IsShadowDiagramOn.mark_eq_of_forall_sameParam [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {Bd : Set F} {D : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D) {y : F}
    (hy : ∀ x x', ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) x',
      p (relGerm b a x (σ, 0)) = y → p (relGerm b a x' (σ', 0)) = y →
        SameParam (relPer n m) x x' σ σ') :
    D.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
  refine D.mark_eq y fun hcr => ?_
  have hmem : y ∈ D.carrier := hcr.mem
  rw [hD.1] at hmem hcr
  obtain ⟨x, σ, hσ, rfl⟩ := hmem
  by_cases hσn : window (relPer n m) x ∈ 𝓝 σ
  · exact not_isCrossingAt_of_isArcAt
      (hba.isArcAt_shadow hp hps.contMDiff_proj.continuous hreg hσn fun x' σ' hσ' hxx =>
        hy x x' σ hσ σ' hσ' rfl hxx) _ hcr
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isCrossingAt hcr)
      (hba.isBoundaryPoint_proj_of_window_notMem_nhds hps.proj_section hst hσ hσn)

/-- **The mark of the shadow diagram of a standard crossing.**  At the shadow of the crossing
the shadow diagram of a standard crossing marks the two quadrants of the chart on which the
product of the coordinates is positive: the upper strand runs along the first axis, the lower
strand along the second. -/
theorem IsCrossingGermOn.mark_eq (h : IsCrossingGermOn o p e ψ ρ (relGerm b a) (relPer n m))
    (hba : IsRelBandGerm I s χ δ b a) (hρ : 0 < ρ) {Bd : Set F} {D : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D)
    {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    (hxσ : relGerm b a x (σ, 0) = ψ (overStrip (0, 0))) :
    D.mark (p (relGerm b a x (σ, 0))) =
      ((fun q => 0 < e q 0 * e q 1 : F → Prop) :
        Filter.Germ (𝓝 (p (relGerm b a x (σ, 0)))) Prop) := by
  have hψ := h.chart
  have hρ' : |(0 : ℝ)| < ρ := by simpa using hρ
  obtain ⟨y, σ', hσ', hyσ⟩ := h.under_mem 0 hρ'
  have hsrc : p (relGerm b a x (σ, 0)) ∈ e.source := by
    rw [hxσ]
    exact hψ.proj_mem_source _
  have he0 : e (p (relGerm b a x (σ, 0))) = 0 := by
    rw [hxσ, hψ.chart_proj]
    ext j
    fin_cases j
    · simp [overStrip_apply_zero]
    · simp [overStrip_apply_one]
  have heq : p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) := by
    rw [hyσ]
    refine (hψ.proj_eq_of_apply_eq hsrc ?_ ?_).symm
    · rw [he0, underStrip_apply_zero]
      simp
    · rw [he0, underStrip_apply_one]
      simp
  have hne : ¬ SameParam (relPer n m) x y σ σ' := by
    intro hsp
    have h1 : relGerm b a x (σ, 0) = relGerm b a y (σ', 0) :=
      hsp.core_eq hba.isGermSystem.periodic
    rw [hyσ, hxσ] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hψ.injective h1)
    simp only [underStrip_apply_two, overStrip_apply_two, hill_zero] at h2
    norm_num at h2
  have hlt : chartHeight ψ (relGerm b a y (σ', 0)) < chartHeight ψ (relGerm b a x (σ, 0)) := by
    rw [hyσ, hxσ, hψ.chartHeight_eq (mem_range_self _), hψ.chartHeight_eq (mem_range_self _),
      hψ.fibreInv_apply, hψ.fibreInv_apply, underStrip_apply_two, overStrip_apply_two, hill_zero]
    norm_num
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ x y σ hσ σ' hσ' heq hsrc hne hlt
  -- the two branches are the axes run through at constant speed
  obtain ⟨S, c, w, hS, hw, hqS, hev⟩ := h.exists_eventually_core hσ
    (q := overStrip (0, 0)) (by rw [overStrip_apply_zero]; exact hρ')
    (by rw [overStrip_apply_one]; simpa using hρ) hxσ
  obtain ⟨S', c', w', hS', hw', hqS', hev'⟩ := h.exists_eventually_core hσ'
    (q := underStrip (0, 0)) (by rw [underStrip_apply_zero]; simpa using hρ)
    (by rw [underStrip_apply_one]; exact hρ') hyσ
  have hSo : S = overStrip := by
    rcases hS with rfl | rfl
    · rfl
    · exfalso
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hqS
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hqS
      simp only [underStrip_apply_one, overStrip_apply_one, underStrip_apply_two,
        overStrip_apply_two, hill_zero] at h1 h2
      rw [← h1] at h2
      norm_num [hill_zero] at h2
  have hSu : S' = underStrip := by
    rcases hS' with rfl | rfl
    · exfalso
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hqS'
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hqS'
      simp only [underStrip_apply_zero, overStrip_apply_zero, underStrip_apply_two,
        overStrip_apply_two, hill_zero] at h1 h2
      rw [← h1] at h2
      norm_num [hill_zero] at h2
    · rfl
  subst hSo hSu
  have hc : c + w * σ = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hqS
    simp only [overStrip_apply_zero] at h1
    exact h1.symm
  have hc' : c' + w' * σ' = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hqS'
    simp only [underStrip_apply_one] at h1
    exact h1.symm
  have h₁ : (fun t => e (p (relGerm b a x (t, 0)))) =ᶠ[𝓝 σ]
      fun t => (t - σ) • (!₂[w, 0] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hev] with t ht
    rw [ht, hψ.chart_proj]
    ext j
    fin_cases j
    · simp [overStrip_apply_zero]
      linear_combination hc
    · simp [overStrip_apply_one]
  have h₂ : (fun t => e (p (relGerm b a y (t, 0)))) =ᶠ[𝓝 σ']
      fun t => (t - σ') • (!₂[0, w'] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hev'] with t ht
    rw [ht, hψ.chart_proj]
    ext j
    fin_cases j
    · simp [underStrip_apply_zero]
    · simp [underStrip_apply_one]
      linear_combination hc'
  obtain ⟨η₁, hη₁, hloc⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e h₁ h₂
  have hη : 0 < min η₀ η₁ / 2 := half_pos (lt_min hη₀ hη₁)
  have hη' : min η₀ η₁ / 2 < min η₀ η₁ := half_lt_self (lt_min hη₀ hη₁)
  rw [hm _ ⟨hη, hη'.trans_le (min_le_left _ _)⟩, hloc _ (hη'.le.trans (min_le_right _ _))]
  refine Filter.Germ.coe_eq.2 ?_
  have hcont : ContinuousAt e (p (relGerm b a x (σ, 0))) := e.continuousAt hsrc
  have hU : {v : EuclideanSpace ℝ (Fin 2) | |v 0| < |w| * (min η₀ η₁ / 2) ∧
      |v 1| < |w'| * (min η₀ η₁ / 2)} ∈ 𝓝 (e (p (relGerm b a x (σ, 0)))) := by
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 2) | |v 0| < |w| * (min η₀ η₁ / 2) ∧
        |v 1| < |w'| * (min η₀ η₁ / 2)} := by
      have c0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 0| := by fun_prop
      have c1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => |x 1| := by fun_prop
      exact (isOpen_lt c0 continuous_const).inter (isOpen_lt c1 continuous_const)
    refine hopen.mem_nhds ?_
    rw [he0]
    exact ⟨by simpa using mul_pos (abs_pos.2 hw) hη, by simpa using mul_pos (abs_pos.2 hw') hη⟩
  filter_upwards [e.open_source.mem_nhds hsrc, hcont hU] with q hqs hq
  exact propext (mem_cornerSet_axes_iff hw hw' σ σ' hqs hq.1 hq.2)

/-! ### The Kauffman triple -/

/-- **The shadow diagrams of a standard skein triple of relative band germs form a Kauffman
triple.**  Let three relative band germs with ends in standard position and regular shadows be,
over the open square of half side `ρ > 5/2` of a fibre chart, the standard crossing and its two
standard smoothings.  Then their shadow diagrams form a Kauffman triple. -/
theorem IsCrossingGermOn.isKauffmanTriple [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) (hρ : 5 / 2 < ρ)
    {np mp n0 m0 ni mi : ℕ} {bp : Fin np → ℝ × ℝ → W} {ap : Fin mp → ℝ × ℝ → W}
    {b0 : Fin n0 → ℝ × ℝ → W} {a0 : Fin m0 → ℝ × ℝ → W} {bi : Fin ni → ℝ × ℝ → W}
    {ai : Fin mi → ℝ × ℝ → W} {δp δ0 δi : ℝ} (hbp : IsRelBandGerm I s χ δp bp ap)
    (hb0 : IsRelBandGerm I s χ δ0 b0 a0) (hbi : IsRelBandGerm I s χ δi bi ai)
    (hc : IsCrossingGermOn o p e ψ ρ (relGerm bp ap) (relPer np mp))
    (h0 : IsSmoothingGermOn p e ψ ρ zeroArcs (relGerm bp ap) (relPer np mp) (relGerm b0 a0)
      (relPer n0 m0))
    (hi : IsSmoothingGermOn p e ψ ρ inftyArcs (relGerm bp ap) (relPer np mp) (relGerm bi ai)
      (relPer ni mi))
    (hrp : IsRegularOverOn o p (fun x σ => relGerm bp ap x (σ, 0)) (relPer np mp) univ)
    (hr0 : IsRegularOverOn o p (fun x σ => relGerm b0 a0 x (σ, 0)) (relPer n0 m0) univ)
    (hri : IsRegularOverOn o p (fun x σ => relGerm bi ai x (σ, 0)) (relPer ni mi) univ)
    {Bd : Set F} {Dp D0 Di : SurfaceDiagram Bd}
    (hDp : IsShadowDiagramOn o p (fun x σ => relGerm bp ap x (σ, 0)) (relPer np mp) Dp)
    (hD0 : IsShadowDiagramOn o p (fun x σ => relGerm b0 a0 x (σ, 0)) (relPer n0 m0) D0)
    (hDi : IsShadowDiagramOn o p (fun x σ => relGerm bi ai x (σ, 0)) (relPer ni mi) Di) :
    Dp.IsKauffmanTriple D0 Di := by
  have hψ := hc.chart
  have he : IsSmoothChart (𝓡 2) e := hp.2 e ψ hψ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hSo : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |x 0| < ρ ∧ |x 1| < ρ} :=
    isOpen_plane_box ρ
  -- the crossing
  obtain ⟨x₁, σ₁, hσ₁, h₁⟩ := hc.over_mem 0 (by simpa using hρ0)
  have hp₀s : p (relGerm bp ap x₁ (σ₁, 0)) ∈ e.source := by
    rw [h₁]
    exact hψ.proj_mem_source _
  have hp₀0 : e (p (relGerm bp ap x₁ (σ₁, 0))) = 0 := by
    rw [h₁, hψ.chart_proj]
    ext j
    fin_cases j
    · simp [overStrip_apply_zero]
    · simp [overStrip_apply_one]
  -- the closed square of half side `5/2` lies in the open square
  have hU : ∀ y, y ∈ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} →
      y ∈ e.source ∧ |e y 0| < ρ ∧ |e y 1| < ρ := by
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := hψ.mem_symm_image_iff.1 hy
    exact ⟨hys, hy0.trans_lt hρ, hy1.trans_lt hρ⟩
  have hU' : ∀ y, y ∉ (restrPreimage e {x | |x 0| < ρ ∧ |x 1| < ρ} hSo).source →
      y ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := fun y hy hyU =>
    hy ((mem_restrPreimage_source e hSo).2 ⟨(hU y hyU).1, (hU y hyU).2⟩)
  -- away from the closed square the three diagrams agree
  have hΩ : IsOpen (e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2})ᶜ :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed.isOpen_compl
  have hA0 : Dp.AgreeOn (e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2})ᶜ D0 :=
    IsShadowDiagramOn.agreeOn_of_forall_eq hp hps hst hbp hrp hΩ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) hDp
      (hbp.isShadowDiagramOnOver_of_sameGermsOver hps hst h0.sameGermsOver.symm hb0.isGermSystem
        ((isShadowDiagramOnOver_univ.2 hD0).mono (subset_univ _)))
  have hAi : Dp.AgreeOn (e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2})ᶜ Di :=
    IsShadowDiagramOn.agreeOn_of_forall_eq hp hps hst hbp hrp hΩ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) hDp
      (hbp.isShadowDiagramOnOver_of_sameGermsOver hps hst hi.sameGermsOver.symm hbi.isGermSystem
        ((isShadowDiagramOnOver_univ.2 hDi).mono (subset_univ _)))
  refine ⟨p (relGerm bp ap x₁ (σ₁, 0)), restrPreimage e {x | |x 0| < ρ ∧ |x 1| < ρ} hSo,
    he.restrPreimage hSo, ?_, hp₀0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mem_restrPreimage_source e hSo).2 ⟨hp₀s, ?_⟩
    rw [hp₀0]
    exact ⟨by simpa using hρ0, by simpa using hρ0⟩
  · intro z hz
    exact mem_restrPreimage_target e hSo (by rw [hψ.target_eq]; exact mem_univ _)
      (closedBall_subset_plane_box (by linarith) hz)
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hDp.1]
    exact hc.exists_shadow_eq_iff hbp hps hst hys hy0 hy1
  · exact hc.mark_eq hbp hρ0 hDp hσ₁ h₁
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hD0.1]
    exact (h0.exists_shadow_eq_iff hψ hb0 hps hst hys hy0 hy1).trans exists_mem_zeroArcs_iff
  · rw [image_inter_source_eq_iff]
    intro y hy
    obtain ⟨hys, hy0, hy1⟩ := (mem_restrPreimage_source e hSo).1 hy
    rw [hDi.1]
    exact (hi.exists_shadow_eq_iff hψ hbi hps hst hys hy0 hy1).trans exists_mem_inftyArcs_iff
  · ext y
    rw [mem_sdiff, mem_sdiff, hD0.1, hDp.1]
    exact and_congr_left fun hy => h0.exists_shadow_eq_iff_of_notMem (hU' y hy)
  · ext y
    rw [mem_sdiff, mem_sdiff, hDi.1, hDp.1]
    exact and_congr_left fun hy => hi.exists_shadow_eq_iff_of_notMem (hU' y hy)
  · intro y hy
    by_cases hyU : y ∈ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}
    · obtain ⟨hys, hy0, hy1⟩ := hU y hyU
      have mp : Dp.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hDp.mark_eq_of_forall_sameParam hp hps hst hbp hrp
          fun x x' σ hσ σ' hσ' hx hx' => ?_
        by_contra hne
        subst hx
        obtain ⟨z0, z1⟩ := hc.apply_eq_zero_of_not_sameParam hbp hps hst hσ hσ' hys hy0 hy1
          hx'.symm hne
        exact hy (by rw [eq_symm_zero_of_apply_eq_zero hys z0 z1, eq_symm_zero_of_apply_eq_zero
          hp₀s (by rw [hp₀0]; rfl) (by rw [hp₀0]; rfl)])
      have m0 : D0.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hD0.mark_eq_of_forall_sameParam hp hps hst hb0 hr0
          fun x x' σ hσ σ' hσ' hx hx' => ?_
        subst hx
        exact h0.sameParam_of_proj_eq hψ (fun q => apply_two_eq_zero_of_mem_zeroArcs) hb0 hps
          hst hσ hσ' hys hy0 hy1 hx'.symm
      have mi : Di.mark y = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
        refine hDi.mark_eq_of_forall_sameParam hp hps hst hbi hri
          fun x x' σ hσ σ' hσ' hx hx' => ?_
        subst hx
        exact hi.sameParam_of_proj_eq hψ (fun q => apply_two_eq_zero_of_mem_inftyArcs) hbi hps
          hst hσ hσ' hys hy0 hy1 hx'.symm
      exact ⟨m0.trans mp.symm, mi.trans mp.symm⟩
    · exact ⟨((hA0 y hyU).2).symm, ((hAi y hyU).2).symm⟩

end Skein.RelFibred
