/-
Degrees of the limits of operators over a cylinder which is read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedPoints
import Canon.Lemmas.MonopoleFloer.Signs.PointOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermDegrees

/-!
# Degrees for the opposite orientation

If a cylinder is read backwards, its operators are the opposite ones, and their limits change
places.  So the limits have the same degrees as before.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.reversedTerms`: the terms of order zero which are read
  backwards.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.carriedClass_lines`: the operators over the
  cylinder with given limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.degree_eq`: **the degrees** of critical
  points.
-/

open scoped Manifold BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot
open FarTopology.InstantonClosed.Cylinder (completionCongr)

section Terms
variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')

/-- The opposite terms of order zero, on the other side of an isometry, at the opposite times. -/
def reversedTerms (c : ℝ →ᵇ Completion S →L[ℝ] Completion S) :
    ℝ →ᵇ Completion S' →L[ℝ] Completion S' :=
  (-termCongr U).compLeftContinuousBounded ℝ (c.compContinuous ⟨Neg.neg, continuous_neg⟩)

private theorem termCongr_symm_termCongr (β : Completion S →L[ℝ] Completion S) :
    termCongr U.symm (termCongr U β) = β :=
  (completionCongr U).toContinuousLinearEquiv.arrowCongr
    (completionCongr U).toContinuousLinearEquiv |>.symm_apply_apply β

private theorem reversedTerms_symm_reversedTerms (c : ℝ →ᵇ Completion S →L[ℝ] Completion S) :
    reversedTerms U.symm (reversedTerms U c) = c :=
  BoundedContinuousFunction.ext fun t => by
    show -termCongr U.symm (-termCongr U (c (- -t))) = c t
    rw [map_neg, neg_neg, neg_neg, termCongr_symm_termCongr]

private theorem tendsto_reversedTerms {c : ℝ →ᵇ Completion S →L[ℝ] Completion S} {ε : ℝ}
    {l l' : Filter ℝ} (hl : Tendsto Neg.neg l l') {β : Completion S →L[ℝ] Completion S}
    (h : Tendsto (fun t => c (ε * t)) l' (𝓝 β)) :
    Tendsto (fun t => reversedTerms U c (ε * t)) l (𝓝 (-termCongr U β)) :=
  (((-termCongr U).continuous.tendsto β).comp (h.comp hl)).congr fun t =>
    congrArg (fun t => -termCongr U (c t)) (mul_neg ε t)

private theorem tendsto_reversedTerms_symm {c : ℝ →ᵇ Completion S' →L[ℝ] Completion S'} {ε : ℝ}
    {l l' : Filter ℝ} (hl : Tendsto Neg.neg l l') {β : Completion S →L[ℝ] Completion S}
    (h : Tendsto (fun t => c (ε * t)) l' (𝓝 (-termCongr U β))) :
    Tendsto (fun t => reversedTerms U.symm c (ε * t)) l (𝓝 β) := by
  have h1 := tendsto_reversedTerms U.symm hl h
  rwa [map_neg, neg_neg, termCongr_symm_termCongr] at h1

end Terms

section Classes

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} {𝒟 : Set (E →L[ℝ] F)}

private theorem mem_carriedClass {T : E →L[ℝ] F} {T' : G →L[ℝ] H} (h : ∀ x, T' (a x) = b (T x))
    (hT : T ∈ 𝒟) : T' ∈ carriedClass a b 𝒟 := by
  show b.symm.toContinuousLinearMap ∘L T' ∘L a.toContinuousLinearMap ∈ 𝒟
  convert hT using 1
  exact ContinuousLinearMap.ext fun x => b.symm_apply_eq.2 (h x)

/-- Classes of operators which correspond under isomorphisms. -/
private theorem carriedClass_eq {𝒟' : Set (G →L[ℝ] H)}
    (h : ∀ T ∈ 𝒟, ∃ T' ∈ 𝒟', ∀ x, T' (a x) = b (T x))
    (h' : ∀ T' ∈ 𝒟', ∃ T ∈ 𝒟, ∀ x, T' (a x) = b (T x)) : carriedClass a b 𝒟 = 𝒟' := by
  ext T
  constructor
  · intro hT
    obtain ⟨T', hT', h1⟩ := h _ hT
    obtain rfl : T' = T := ContinuousLinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := a.surjective y
      exact (h1 x).trans (b.apply_symm_apply _)
    exact hT'
  · intro hT
    obtain ⟨T₀, hT₀, h1⟩ := h' T hT
    exact mem_carriedClass h1 hT₀

private theorem hasParity_carriedClass {e : ZMod 2} (h : HasParity 𝒟 e) :
    HasParity (carriedClass a b 𝒟) e :=
  fun _ _ _ hS i => h (corner_carried_symm_mem hS) (isInvertible_carried i)

end Classes

section General

variable {D D' : SliceDatum} {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D'.pairs} {ε : ℝ}
  {hε : ε * ε = 1} {β₀ β₁ : D.ZeroTerm} {c : ℝ →ᵇ D.ZeroTerm}

private theorem line_mem_lines (h₀ : Tendsto (fun t => c (ε * t)) atBot (𝓝 β₀))
    (h₁ : Tendsto (fun t => c (ε * t)) atTop (𝓝 β₁)) : D.line c ∈ D.lines ε hε β₀ β₁ :=
  ⟨c, h₀, h₁, rfl⟩

/-- The operators over the cylinder with given limits, read backwards. -/
private theorem carriedClass_lines {a : D.spinc.pairs.jets ≃L[ℝ] D'.spinc.pairs.jets}
    {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ] Lp PairSpace 2 D'.metric.cylinder.volume}
    (h : ∀ (c : ℝ →ᵇ D.ZeroTerm) K, D'.line (reversedTerms U c) (a K) = -b (D.line c K)) :
    carriedClass a (b.trans (.neg ℝ)) (D.lines ε hε β₀ β₁) =
      D'.lines ε hε (-termCongr U β₁) (-termCongr U β₀) := by
  refine carriedClass_eq ?_ ?_
  · rintro _ ⟨c, h0, h1, rfl⟩
    exact ⟨_, line_mem_lines (tendsto_reversedTerms U tendsto_neg_atBot_atTop h1)
      (tendsto_reversedTerms U tendsto_neg_atTop_atBot h0), h c⟩
  · rintro _ ⟨c, h0, h1, rfl⟩
    refine ⟨_, line_mem_lines (tendsto_reversedTerms_symm U tendsto_neg_atBot_atTop h1)
      (tendsto_reversedTerms_symm U tendsto_neg_atTop_atBot h0), fun K => ?_⟩
    exact (congrArg (fun c => D'.line c (a K))
      (reversedTerms_symm_reversedTerms U.symm c)).symm.trans (h _ K)


/-- An operator over the cylinder and its limits, read backwards. -/
private theorem line_reversedTerms_mem_lines {a : D.spinc.pairs.jets ≃L[ℝ] D'.spinc.pairs.jets}
    {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ] Lp PairSpace 2 D'.metric.cylinder.volume}
    (h : ∀ (c : ℝ →ᵇ D.ZeroTerm) K, D'.line (reversedTerms U c) (a K) = -b (D.line c K))
    (hc : D.line c ∈ D.lines ε hε β₀ β₁) {β₀' β₁' : D'.ZeroTerm} (h₀ : β₀' = -termCongr U β₀)
    (h₁ : β₁' = -termCongr U β₁) : D'.line (reversedTerms U c) ∈ D'.lines ε hε β₁' β₀' := by
  rw [h₀, h₁, ← carriedClass_lines h]
  exact mem_carriedClass (h c) hc

private theorem isInvertible_line_reversedTerms {a : D.spinc.pairs.jets ≃L[ℝ] D'.spinc.pairs.jets}
    {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ] Lp PairSpace 2 D'.metric.cylinder.volume}
    (h : ∀ (c : ℝ →ᵇ D.ZeroTerm) K, D'.line (reversedTerms U c) (a K) = -b (D.line c K))
    (hc : (D.line c).IsInvertible) : (D'.line (reversedTerms U c)).IsInvertible := by
  obtain ⟨i, hi⟩ := hc
  refine ⟨a.symm.trans (i.trans (b.trans (.neg ℝ))), ContinuousLinearMap.ext fun K => ?_⟩
  obtain ⟨K, rfl⟩ := a.surjective K
  refine Eq.trans ?_ (h c K).symm
  show -b (i (a.symm (a K))) = -b (D.line c K)
  rw [a.symm_apply_apply, ← hi]
  rfl

/-- Limits which are read backwards have the degrees which they had before. -/
private theorem degree_eq_of_forall {a : D.spinc.pairs.jets ≃L[ℝ] D'.spinc.pairs.jets}
    {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ] Lp PairSpace 2 D'.metric.cylinder.volume}
    (h : ∀ (c : ℝ →ᵇ D.ZeroTerm) K, D'.line (reversedTerms U c) (a K) = -b (D.line c K))
    (hJ : ∀ K, a (D.jetsI K) = D'.jetsI (a K)) (hI : ∀ f, b (D.lpI f) = D'.lpI (b f))
    {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d) {d' : D'.InvertibleTerm → ZMod 2}
    (hd' : D'.IsDegree d') {s : D.InvertibleTerm} {s' : D'.InvertibleTerm}
    (hs : s'.1 = -termCongr U s.1) : d' s' = d s := by
  obtain ⟨β⟩ : Nonempty D.ComplexTerm := inferInstance
  let t : D.InvertibleTerm := ⟨β.1, β.2.2⟩
  let t' : D'.InvertibleTerm :=
    ⟨-termCongr U β.1, isInvertible_line_reversedTerms (c := .const ℝ β.1) h β.2.2⟩
  have h1 := line_comp_jetsI β.2.1
  have h2 : d' t' = 0 := hd'.eq_zero t' <| ContinuousLinearMap.ext fun K => by
    obtain ⟨K, rfl⟩ := a.surjective K
    have h3 : D'.line (.const ℝ t'.1) (a K) = -b (D.line (.const ℝ β.1) K) := h (.const ℝ β.1) K
    have h4 : D'.line (.const ℝ t'.1) (a (D.jetsI K)) = -b (D.line (.const ℝ β.1) (D.jetsI K)) :=
      h (.const ℝ β.1) (D.jetsI K)
    show D'.line (.const ℝ t'.1) (D'.jetsI (a K)) = D'.lpI (D'.line (.const ℝ t'.1) (a K))
    rw [← hJ, h3, h4, map_neg, ← hI]
    exact congrArg (fun x => -b x) (DFunLike.congr_fun h1 K)
  have h3 : HasParity (D'.lines 1 (one_mul 1) t'.1 s'.1) (d s + d t) := by
    rw [hs]
    have h4 := hasParity_carriedClass (a := a) (b := b.trans (.neg ℝ)) (hd.hasParity s t)
    rwa [carriedClass_lines h] at h4
  have h6 : d' t' + d' s' = d s + d t := (hd'.hasParity t' s').unique h3
    (MetricBundle.isOperatorClass_lineOperators (Ψ := D'.metric.cylinderEnd 1 (one_mul 1))
      (F := D'.pairs) (F' := D'.spinc.pairs) (γ := pairSymbol)
        (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
          D'.isIdentification_pairs t'.2 s'.2)
  rwa [h2, zero_add, hd.eq_zero t h1, add_zero] at h6

end General

variable {D : SliceDatum} {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
  {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
  {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)
include h

/-- **The operators over the cylinder with given limits**, read backwards. -/
theorem IsReversal.carriedClass_lines (ε : ℝ) (hε : ε * ε = 1) (β₀ β₁ : D.ZeroTerm) :
    carriedClass a (b.trans (.neg ℝ)) (D.lines ε hε β₀ β₁) =
      D.opposite.lines ε hε (-termCongr U β₁) (-termCongr U β₀) :=
  SliceDatum.carriedClass_lines fun _ => h.line_apply fun _ => rfl

/-- An operator over the cylinder and its limits, read backwards. -/
theorem IsReversal.line_mem_lines {ε : ℝ} {hε : ε * ε = 1} {β₀ β₁ : D.ZeroTerm}
    {c : ℝ →ᵇ D.ZeroTerm} (hc : D.line c ∈ D.lines ε hε β₀ β₁) {β₀' β₁' : D.opposite.ZeroTerm}
    (h₀ : β₀' = -termCongr U β₀) (h₁ : β₁' = -termCongr U β₁) :
    D.opposite.line (reversedTerms U c) ∈ D.opposite.lines ε hε β₁' β₀' :=
  line_reversedTerms_mem_lines (fun _ => h.line_apply fun _ => rfl) hc h₀ h₁

/-- **Critical points have the same degrees** for the opposite orientation. -/
theorem IsReversal.degree_eq
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)
    {d' : D.opposite.InvertibleTerm → ZMod 2} (hd' : D.opposite.IsDegree d') (c : D.Point) :
    d' ⟨PointLabel.term (.inl c.opposite), isInvertible_line_point
      (D.areOpposite.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn hD) _⟩ =
      d ⟨PointLabel.term (.inl c), isInvertible_line_point hD _⟩ :=
  degree_eq_of_forall (fun _ => h.line_apply fun _ => rfl) h.jetsI h.lpI hd hd'
    ((isPointTerm_pointTerm c.opposite).eq (h.isPointTerm (isPointTerm_pointTerm c)))

end FurtherProofs.MonopoleKnot.SliceDatum
