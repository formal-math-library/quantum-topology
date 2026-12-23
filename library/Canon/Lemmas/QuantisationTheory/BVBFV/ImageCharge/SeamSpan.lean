/-
Forms with one tangential limit from both sides of a seam, and their combinations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinReading
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideValues
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashLeaf

/-!
# Two-sided forms at a seam

Near each seam point, in one pair of collar coordinates, a form of a glued manifold may be on both
sides one side of a form regular along the strata, with one limit, and on the seam this limit.
Combinations of such forms are again such, so when the members of a family are, a combination
smooth off the seam whose differential there is one as well is regular along the seam.

## Main definitions

* `QuantisationTheory.BVBFV.SeamCharts`: collar coordinates of both sides at a seam point.
* `QuantisationTheory.BVBFV.SeamCharts.IsTwoSided`: the forms two-sided in them.
* `QuantisationTheory.BVBFV.formSpan`: the combinations of one degree of a family of forms.

## Main results

* `QuantisationTheory.BVBFV.exists_isLeafRegular_formSpan`: regularity along the seam.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P Q₁ Q₂ : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S]

/-- **Collar coordinates of both sides** over a neighbourhood in the chart at `s₀`, with a cut-off
equal to one up to a height. -/
structure SeamCharts (f₁ : Q₁.M → P.M) (f₂ : Q₂.M → P.M) (B : S × ℝ → P.M) (s₀ : S) where
  U : Set (SeamVector n)
  width : ℝ
  cutoff : PointVector n → ℝ
  base₁ : Q₁.M
  base₂ : Q₂.M
  coord₁ : PointVector n → PointVector n
  coord₂ : PointVector n → PointVector n
  dom₁ : Set (PointVector n)
  dom₂ : Set (PointVector n)
  isOpen : IsOpen U
  subset_target : U ⊆ (extChartAt (𝓡 n) s₀).target
  centre_mem : extChartAt (𝓡 n) s₀ s₀ ∈ U
  width_pos : 0 < width
  isSideChart₁ : IsSideChart f₁ B s₀ 1 base₁ coord₁ dom₁
  isSideChart₂ : IsSideChart f₂ B s₀ (-1) base₂ coord₂ dom₂
  near : ∀ a ∈ U, ∀ s : ℝ, 0 < s → s < width →
    polarPoint s a ∈ dom₁ ∧ polarPoint s a ∈ dom₂ ∧ cutoff (polarPoint s a) = 1

variable {f₁ : Q₁.M → P.M} {f₂ : Q₂.M → P.M} {B : S × ℝ → P.M} {s₀ : S}

/-- **Two-sided**: both pull-backs are one side with one smooth limit, which on the seam is the
form. -/
def SeamCharts.IsTwoSided (D : SeamCharts f₁ f₂ B s₀) (V : Set P.M) (p : P.M → S) (t : P.M → ℝ)
    (δo : ℝ) (K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∃ L : SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ, ContDiffOn ℝ ∞ L D.U ∧
    HasSideLimit (finBasis ℝ (SeamVector n)) D.U δo (collarForm D.cutoff D.base₁ D.coord₁
      (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ K)) L ∧
    HasSideLimit (finBasis ℝ (SeamVector n)) D.U δo (collarForm D.cutoff D.base₂ D.coord₂
      (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ K)) L ∧
    ∀ y ∈ V, t y = 0 → p y ∈ (extChartAt (𝓡 n) s₀).source →
      K y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
        (fun y => extChartAt (𝓡 n) s₀ (p y)) L y

variable {ι : Type*} {deg : ι → ℕ}

/-- The combinations of one degree of a family of forms. -/
def formSpan (χ : (i : ι) → (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (deg i)]→L[ℝ] ℝ)
    (q : ℕ) : Submodule ℝ ((y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) :=
  Submodule.span ℝ {K | ∃ (i : ι) (h : deg i = q), K = h ▸ χ i}

variable {V : Set P.M} {p : P.M → S} {t : P.M → ℝ} {δo : ℝ}

/-- Zero is two-sided. -/
theorem SeamCharts.isTwoSided_zero (D : SeamCharts f₁ f₂ B s₀) (hδ : 0 ≤ δo) :
    D.IsTwoSided V p t δo (0 : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) := by
  have hz : ∀ {Q : PolarisedManifold n} (f : Q.M → P.M) (x₀ : Q.M) (Φ : PointVector n →
      PointVector n) (z), collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
        (0 : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ)) z = 0 := fun f x₀ Φ z => by
    rw [Manifold.pullback_zero]
    exact ContinuousAlternatingMap.ext fun v => mul_zero _
  refine ⟨fun _ => 0, contDiffOn_const, (hasSideLimit_zero hδ).congr D.isOpen fun z _ => hz ..,
    (hasSideLimit_zero hδ).congr D.isOpen fun z _ => hz .., fun y _ _ _ => ?_⟩
  exact (congrFun (Manifold.pullback_zero (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, SeamVector n))
    (f := fun y => extChartAt (𝓡 n) s₀ (p y))) y).symm

/-- Sums of two-sided forms are two-sided. -/
theorem SeamCharts.IsTwoSided.add {D : SeamCharts f₁ f₂ B s₀}
    {K K' : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (h : D.IsTwoSided V p t δo K) (h' : D.IsTwoSided V p t δo K') :
    D.IsTwoSided V p t δo (K + K') := by
  obtain ⟨L, hL, h1, h2, hs⟩ := h
  obtain ⟨L', hL', h1', h2', hs'⟩ := h'
  have hz : ∀ {Q : PolarisedManifold n} (f : Q.M → P.M) (x₀ : Q.M)
      (Φ : PointVector n → PointVector n) (z),
      collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (K + K')) z =
        collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f K) z +
          collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f K') z :=
    fun f x₀ Φ z => by
      rw [Manifold.pullback_add]
      exact ContinuousAlternatingMap.ext fun v => mul_add _ _ _
  refine ⟨fun u => L u + L' u, hL.add hL', (h1.add D.isOpen h1').congr D.isOpen fun z _ => hz ..,
    (h2.add D.isOpen h2').congr D.isOpen fun z _ => hz .., fun y hy ht hp => ?_⟩
  rw [Pi.add_apply, hs y hy ht hp, hs' y hy ht hp]
  exact (congrFun (Manifold.pullback_add (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, SeamVector n))
    (fun y => extChartAt (𝓡 n) s₀ (p y)) L L') y).symm

/-- Multiples of two-sided forms are two-sided. -/
theorem SeamCharts.IsTwoSided.smul {D : SeamCharts f₁ f₂ B s₀} (a : ℝ)
    {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (h : D.IsTwoSided V p t δo K) : D.IsTwoSided V p t δo (a • K) := by
  obtain ⟨L, hL, h1, h2, hs⟩ := h
  have hz : ∀ {Q : PolarisedManifold n} (f : Q.M → P.M) (x₀ : Q.M)
      (Φ : PointVector n → PointVector n) (z),
      collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (a • K)) z =
        a • collarForm D.cutoff x₀ Φ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f K) z :=
    fun f x₀ Φ z => by
      rw [Manifold.pullback_smul]
      exact collarForm_smul a _ z
  refine ⟨fun u => a • L u, hL.const_smul a,
    (h1.const_smul D.isOpen a).congr D.isOpen fun z _ => hz ..,
    (h2.const_smul D.isOpen a).congr D.isOpen fun z _ => hz .., fun y hy ht hp => ?_⟩
  rw [Pi.smul_apply, hs y hy ht hp]
  exact (congrFun (Manifold.pullback_smul (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ, SeamVector n))
    (fun y => extChartAt (𝓡 n) s₀ (p y)) a L) y).symm

variable {χ : (i : ι) → (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (deg i)]→L[ℝ] ℝ}

/-- The combinations of two-sided forms are two-sided. -/
theorem SeamCharts.isTwoSided_of_mem {D : SeamCharts f₁ f₂ B s₀} (hδ : 0 ≤ δo)
    (hχ : ∀ i, D.IsTwoSided V p t δo (χ i))
    {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ} (hK : K ∈ formSpan χ q) :
    D.IsTwoSided V p t δo K := by
  induction hK using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨i, rfl, rfl⟩ := hK
    exact hχ i
  | zero => exact D.isTwoSided_zero hδ
  | add K K' _ _ h h' => exact h.add h'
  | smul a K _ h => exact h.smul a

variable [IsManifold (𝓡 n) ∞ S] [CompactSpace S] {seam : S → P.M} {δ : ℝ}

/-- **Regularity along the seam of the combinations.** -/
theorem exists_isLeafRegular_formSpan (hC : IsSeamCollar (k := n) seam V B p t δ) (hδo : 0 ≤ δo)
    (hδo1 : δo < 1)
    (hχ : ∀ s₀, ∃ D : SeamCharts f₁ f₂ B s₀, ∀ i, D.IsTwoSided V p t δo (χ i)) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ ∧ IsSeamCollar (k := n) seam (V ∩ {y | |t y| < δ₁}) B p t δ₁ ∧
      ∀ {q : ℕ} (R : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ)
        (R' : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ),
        R ∈ formSpan χ q → R' ∈ formSpan χ (q + 1) →
        Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (range seam)ᶜ R →
        (∀ y ∈ (range seam)ᶜ, Manifold.extDeriv (𝓡∂ (n + 1)) R y = R' y) →
        IsLeafRegular seam (V ∩ {y | |t y| < δ₁}) p t δ₁ R R' := by
  choose D hD using hχ
  set O : S → Set S := fun s₀ => (extChartAt (𝓡 n) s₀).source ∩ extChartAt (𝓡 n) s₀ ⁻¹' (D s₀).U
  have hO : ∀ s₀, IsOpen (O s₀) := fun s₀ =>
    (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀) (D s₀).isOpen
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ =>
    mem_iUnion.2 ⟨s, mem_extChartAt_source s, (D s).centre_mem⟩
  obtain ⟨δ₁, hpos, hle, hwidth⟩ : ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ i ∈ F, δ₁ ≤ (D i).width := by
    classical
    refine ⟨(insert δ (F.image fun i => (D i).width)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun x hx => ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _),
      fun i hi => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hC.pos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (D i).width_pos
  refine ⟨δ₁, hpos, hle, hC.restrict hpos hle, fun R R' hR hR' hRs hRd => ⟨hRs, hRd, fun s => ?_⟩⟩
  obtain ⟨i, hi, hs⟩ := mem_iUnion₂.1 (hF (mem_univ s))
  refine ⟨O i, hO i, hs, ?_⟩
  obtain ⟨L, hL, h1, h2, hseam⟩ := SeamCharts.isTwoSided_of_mem hδo (hD i) hR
  obtain ⟨L', hL', h1', h2', hseam'⟩ := SeamCharts.isTwoSided_of_mem hδo (hD i) hR'
  have hoff : ∀ y, t y ≠ 0 → y ∈ (range seam)ᶜ := fun y hy ⟨a, ha⟩ => hy (by
    have h := (hC.param_mem (a, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.2
    rwa [hC.param_zero, ha] at h)
  rw [inter_right_comm]
  exact isStrataReading_of_sides hC (D i).isSideChart₁ (D i).isSideChart₂
    (fun a ha s hs hs' => (D i).near a ha s hs (hs'.trans_le (hwidth i hi))) (D i).isOpen
    (D i).subset_target hle (hRs.mono fun y hy => hoff y hy.2) (fun y _ hy => hRd y (hoff y hy))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hL hL' hδo1
    h1 h2 h1' h2' hseam hseam'

end QuantisationTheory.BVBFV

end
