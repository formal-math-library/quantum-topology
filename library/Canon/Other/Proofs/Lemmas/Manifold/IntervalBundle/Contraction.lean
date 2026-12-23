import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Sides
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shrinking the fibres of an interval bundle towards the zero section

In a fibre chart the heights are scaled down by a weight on the surface supported in the chart.
This moves the fibres along themselves smoothly and fixes the zero section.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M}

namespace FibreChart

variable (C : FibreChart I J p s) (ρ : F → ℝ)

open Classical in
/-- The fibres of a chart shrunk towards the section by the weight `ρ`, in the time from `0` to
`1`. -/
def shrink (q : ℝ × M) : M :=
  if p q.2 ∈ C.dom then
    C.point (p q.2, (1 - Real.smoothTransition q.1 * ρ (p q.2)) * C.height q.2)
  else q.2

variable {C ρ}

lemma shrink_of_mem {q : ℝ × M} (h : p q.2 ∈ C.dom) :
    C.shrink ρ q = C.point (p q.2, (1 - Real.smoothTransition q.1 * ρ (p q.2)) * C.height q.2) :=
  if_pos h

lemma shrink_of_weight_eq_zero {q : ℝ × M} (h : ρ (p q.2) = 0) : C.shrink ρ q = q.2 := by
  rw [shrink, h, mul_zero, sub_zero, one_mul]
  split_ifs with hC
  · exact C.point_height _ hC
  · rfl

variable (hρ : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
include hρ

lemma shrink_height_mem {q : ℝ × M} (h : p q.2 ∈ C.dom) :
    (1 - Real.smoothTransition q.1 * ρ (p q.2)) * C.height q.2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨h1, h2⟩ := C.height_mem _ h
  have h0 : Real.smoothTransition q.1 * ρ (p q.2) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hρ _).1,
      mul_le_one₀ (Real.smoothTransition.le_one _) (hρ _).1 (hρ _).2⟩
  constructor
  · nlinarith [h0.1, h0.2]
  · nlinarith [h0.1, h0.2]

lemma proj_shrink (q : ℝ × M) : p (C.shrink ρ q) = p q.2 := by
  by_cases h : p q.2 ∈ C.dom
  · rw [shrink_of_mem h, C.proj_point _ h _ (shrink_height_mem hρ h)]
  · rw [shrink, if_neg h]

omit hρ in
lemma shrink_section (hps : ∀ y, p (s y) = y) (r : ℝ) (y : F) : C.shrink ρ (r, s y) = s y := by
  by_cases h : y ∈ C.dom
  · rw [shrink_of_mem (by rwa [hps]), hps, C.height_section y h, mul_zero, C.point_zero h hps]
  · rw [shrink, if_neg (by rwa [hps])]

lemma contMDiff_shrink (hp : ContMDiff J I ∞ p) (hρs : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ C.dom) : ContMDiff (𝓘(ℝ).prod J) J ∞ (C.shrink ρ) := fun q => by
  by_cases h : p q.2 ∈ C.dom
  · have hsnd : ContMDiffAt (𝓘(ℝ).prod J) J ∞ Prod.snd q := contMDiffAt_snd
    refine ((C.contMDiffAt_point _ h _ (shrink_height_mem hρ h)).comp_of_eq
      ((hp.contMDiffAt.comp q hsnd).prodMk
        ((contMDiffAt_const.sub ((Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp q
          contMDiffAt_fst).mul ((hρs.comp hp).contMDiffAt.comp q hsnd))).mul
          ((C.contMDiffAt_height _ h).comp q hsnd))) rfl).congr_of_eventuallyEq ?_
    filter_upwards [((C.dom.isOpen.preimage hp.continuous).preimage continuous_snd).mem_nhds h]
      with x hx
    exact shrink_of_mem hx
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage
      (hp.continuous.comp continuous_snd)).mem_nhds (show p q.2 ∉ tsupport ρ from
        fun hc => h (hsupp hc))] with x hx
    exact shrink_of_weight_eq_zero (image_eq_zero_of_notMem_tsupport hx)

omit hρ in
lemma shrink_one (hps : ∀ y, p (s y) = y) {m : M} (h : p m ∈ C.dom) (h1 : ρ (p m) = 1) :
    C.shrink ρ (1, m) = s (p m) := by
  rw [shrink_of_mem h, h1, Real.smoothTransition.one, mul_one, sub_self, zero_mul,
    C.point_zero h hps]

end FibreChart

end Canon
