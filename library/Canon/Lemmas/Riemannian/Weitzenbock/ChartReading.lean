/-
Sections read in Dirac frame data, and sections made from functions of small support.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Push
import Canon.Lemmas.Analysis.HeatTrace.GradedPart
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Chart readings of a space of sections

An operator `T` on a real inner product space of sections is read in Dirac frame data `F` with a
density `m` when every section has a continuous reading, every smooth function with compact
support in the domain is the reading of a section, its products with the others being integrals,
and `T` acts on such sections as the Dirac operator of `F`.  The section of a function pushed
from the coordinates of a centre has products and norms given by integrals there.
-/

open Finset Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W S : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The products of the section `s` with all others are the integrals of their readings with
`f`. -/
def IsPut (read : S →ₗ[ℝ] E → W) (m : E → ℝ) (μ : Measure E) (f : E → W) (s : S) : Prop :=
  ∀ s', ⟪s', s⟫_ℝ = ∫ y, m y * ⟪read s' y, f y⟫_ℝ ∂μ

/-- The operator `T` is read in the data `F` with the density `m`. -/
structure IsChartReading (T : Module.End ℝ S) (read : S →ₗ[ℝ] E → W) (F : DiracFrame ι E W)
    (m : E → ℝ) (μ : Measure E) : Prop where
  /-- Readings are continuous. -/
  continuousOn_read : ∀ s, ContinuousOn (read s) F.domain
  /-- The density is continuous. -/
  continuousOn_density : ContinuousOn m F.domain
  /-- The density is positive. -/
  density_pos : ∀ y ∈ F.domain, 0 < m y
  /-- Functions with small support are readings. -/
  exists_put : ∀ f : E → W, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ F.domain →
    ∃ s, IsPut read m μ f s ∧ EqOn (read s) f F.domain
  /-- The operator is the Dirac operator of the data. -/
  map_put : ∀ (f : E → W) (s : S), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ F.domain →
    IsPut read m μ f s → IsPut read m μ (F.dirac f) (T s)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A function determines its section. -/
theorem IsPut.unique {read : S →ₗ[ℝ] E → W} {m : E → ℝ} {μ : Measure E} {f : E → W} {s t : S}
    (hs : IsPut read m μ f s) (ht : IsPut read m μ f t) : s = t :=
  ext_inner_left ℝ fun v => (hs v).trans (ht v).symm

namespace IsChartReading

variable [BorelSpace E] {T : Module.End ℝ S} {read : S →ₗ[ℝ] E → W} {F : DiracFrame ι E W}
  {m : E → ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts μ] (hR : IsChartReading T read F m μ)
  (hF : IsOpen F.domain)
include hR hF

/-- The integrands are integrable. -/
theorem integrable_inner (s' : S) {f : E → W} (hf : Continuous f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ F.domain) : Integrable (fun y => m y * ⟪read s' y, f y⟫_ℝ) μ := by
  have hts : tsupport (fun y => m y * ⟪read s' y, f y⟫_ℝ) ⊆ tsupport f :=
    closure_mono fun y hy h0 => hy (by simp [h0])
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hc.of_isClosed_subset (isClosed_tsupport _) hts)
  exact continuous_of_tsupport fun y hy =>
    ((hR.continuousOn_density.continuousAt (hF.mem_nhds (hsub (hts hy)))).mul
      (((hR.continuousOn_read s').continuousAt (hF.mem_nhds (hsub (hts hy)))).inner hf.continuousAt))

/-- The section of a sum. -/
theorem isPut_add {f g : E → W} {s t : S} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ F.domain) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ F.domain) (hs : IsPut read m μ f s) (ht : IsPut read m μ g t) :
    IsPut read m μ (fun y => f y + g y) (s + t) := fun s' => by
  rw [inner_add_right, hs s', ht s', ← integral_add (hR.integrable_inner hF s' hf hfc hfs)
    (hR.integrable_inner hF s' hg hgc hgs)]
  simp [inner_add_right, mul_add]

omit hF [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The section of a function is read as the function. -/
theorem eqOn_of_isPut {f : E → W} {s : S} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ F.domain) (hs : IsPut read m μ f s) : EqOn (read s) f F.domain := by
  obtain ⟨t, ht, heq⟩ := hR.exists_put f hf hc hsub
  rwa [hs.unique ht]

omit hF [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The squared norm of the section of a function. -/
theorem norm_sq_of_isPut {f : E → W} {s : S} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : tsupport f ⊆ F.domain) (hs : IsPut read m μ f s) :
    ‖s‖ ^ 2 = ∫ y, m y * ‖f y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, hs s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ F.domain
  · simp [hR.eqOn_of_isPut hf hc hsub hs hy]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)]

omit hF [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- The squared norm of the component in the first half of the section of a function: half the
integral of the squared norm and of the grading. -/
theorem norm_plusPart_sq_of_isPut {P M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P}
    {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S} (hg : HeatTrace.IsGradedOperator D D' T iP iM)
    {ε : W →L[ℝ] W} (hεP : ∀ a, ∀ y ∈ F.domain, ε (read (iP a) y) = read (iP a) y)
    (hεM : ∀ b, ∀ y ∈ F.domain, ε (read (iM b) y) = -read (iM b) y) {f : E → W} {s : S}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hsub : tsupport f ⊆ F.domain)
    (hs : IsPut read m μ f s) :
    ‖hg.plusPart s‖ ^ 2 = ∫ y, m y * ((‖f y‖ ^ 2 + ⟪ε (f y), f y⟫_ℝ) / 2) ∂μ := by
  rw [hg.norm_plusPart_sq, hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ F.domain
  · obtain ⟨b, hb⟩ := hg.exists_eq_plusPart_add s
    have e := hR.eqOn_of_isPut hf hc hsub hs hy
    rw [hb, map_add, Pi.add_apply] at e
    simp only [← e, map_add, hεP _ y hy, hεM _ y hy, norm_add_sq_real, inner_add_left,
      inner_add_right, inner_neg_left, real_inner_self_eq_norm_sq,
      real_inner_comm (read (iP (hg.plusPart s)) y) (read (iM b) y)]
    ring
  · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)]

end IsChartReading

namespace IsCentredModel

variable [DecidableEq ι] [BorelSpace E] {F : DiracFrame ι E W} {γ : ι → W →L[ℝ] W}
  {F' : E → DiracFrame ι (ι → ℝ) W} {R : E × (ι → ℝ) → ι → ι → ℝ}
  {G Ginv : E × (ι → ℝ) → W →L[ℝ] W} (h : IsCentredModel F γ F' R G Ginv)
  {T : Module.End ℝ S} {read : S →ₗ[ℝ] E → W} {m : E → ℝ} {μ : Measure E}
  [μ.IsAddRightInvariant] {x : E} {g : (ι → ℝ) → W} {c : ℝ} (hc0 : 0 < c)
  (hinv : (frameMap F x).IsInvertible)
  (hmap : Measure.map (frameMap F x) volume = ENNReal.ofReal c • μ) {s : S}
include h hc0 hinv hmap

/-- The products with the section of a pushed function. -/
theorem inner_put (hgsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F})
    (hs : IsPut read m μ (push F G x g) s) (s' : S) :
    ⟪s', s⟫_ℝ = c⁻¹ * ∫ z, m (centreMap F (x, z)) *
      ⟪Ginv (x, z) (read s' (centreMap F (x, z))), g z⟫_ℝ := by
  rw [hs s', integral_eq_integral_centreMap hc0 hinv hmap]
  simp_rw [h.inner_push hinv hgsub]

/-- The squared norm of the section of a pushed function. -/
theorem norm_sq_put (hR : IsChartReading T read F m μ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F})
    (hs : IsPut read m μ (push F G x g) s) :
    ‖s‖ ^ 2 = c⁻¹ * ∫ z, m (centreMap F (x, z)) * ‖g z‖ ^ 2 := by
  rw [hR.norm_sq_of_isPut (h.contDiff_push hg hgsub) (hasCompactSupport_push hinv hgc)
    (tsupport_push_subset_domain hinv hgc hgsub) hs, integral_eq_integral_centreMap hc0 hinv hmap]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [push_centreMap hinv]
  by_cases hz : (x, z) ∈ centreSet F
  · rw [← real_inner_self_eq_norm_sq, (h.lift _ hz).inner_map, real_inner_self_eq_norm_sq]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hgsub hm)]

/-- The squared norm of the component in the first half of the section of a pushed function, for
changes of spinor frame commuting with the grading. -/
theorem norm_plusPart_sq_put {P M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P}
    {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S} (hgr : HeatTrace.IsGradedOperator D D' T iP iM)
    {ε : W →L[ℝ] W} (hεP : ∀ a, ∀ y ∈ F.domain, ε (read (iP a) y) = read (iP a) y)
    (hεM : ∀ b, ∀ y ∈ F.domain, ε (read (iM b) y) = -read (iM b) y)
    (hεG : ∀ z, (x, z) ∈ centreSet F → Commute ε (G (x, z)))
    (hR : IsChartReading T read F m μ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F})
    (hs : IsPut read m μ (push F G x g) s) :
    ‖hgr.plusPart s‖ ^ 2 = c⁻¹ * ∫ z, m (centreMap F (x, z)) *
      ((‖g z‖ ^ 2 + ⟪ε (g z), g z⟫_ℝ) / 2) := by
  rw [hR.norm_plusPart_sq_of_isPut hgr hεP hεM (h.contDiff_push hg hgsub)
    (hasCompactSupport_push hinv hgc) (tsupport_push_subset_domain hinv hgc hgsub) hs,
    integral_eq_integral_centreMap hc0 hinv hmap]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [push_centreMap hinv]
  by_cases hz : (x, z) ∈ centreSet F
  · rw [← real_inner_self_eq_norm_sq (G (x, z) (g z)),
      show ε (G (x, z) (g z)) = G (x, z) (ε (g z)) from
        congrArg (fun L : W →L[ℝ] W => L (g z)) (hεG z hz).eq,
      (h.lift _ hz).inner_map, (h.lift _ hz).inner_map, real_inner_self_eq_norm_sq]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hgsub hm)]

end IsCentredModel

end Weitzenbock

end Riemannian
