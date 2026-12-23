/-
Signs in normal form for the opposite orientation of a slice.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedPoints
import Canon.Lemmas.MonopoleFloer.Signs.PointDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ReversedNormal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EitherSign

/-!
# Signs in normal form for the opposite orientation

The operators over the cylinder of a slice with the opposite orientation are those over the cylinder
of the slice which is read backwards, up to a sign.  If the cylinder is cut, the pieces change their
places.  So the signs in normal form for one orientation give those for the other one, after signs
which depend on the degrees of the critical points.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.isCarried_cuts`: the pieces of the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal.exists_isPointLine`: **the signs.**
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set Filter Module Manifold MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

section Terms

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')

/-- Terms of order zero are carried back. -/
private theorem termCongr_termCongr_symm (B : Completion S' →L[ℝ] Completion S') :
    termCongr U (termCongr U.symm B) = B := by
  have h1 (x : Completion S') : completionCongr U (completionCongr U.symm x) = x :=
    (completionCongr U).apply_symm_apply x
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← h1 x, termCongr_apply, termCongr_apply, h1, h1]

private theorem termCongr_injective : Function.Injective (termCongr U) :=
  Function.LeftInverse.injective (g := termCongr U.symm) (termCongr_termCongr_symm U.symm)

/-- Paths of terms of order zero are read backwards. -/
private theorem exists_reversed_terms (c' : ℝ →ᵇ Completion S' →L[ℝ] Completion S') :
    ∃ c : ℝ →ᵇ Completion S →L[ℝ] Completion S, (∀ t, c' t = -termCongr U (c (-t))) ∧
      ∀ {l l' : Filter ℝ} {β : Completion S →L[ℝ] Completion S}
        {β' : Completion S' →L[ℝ] Completion S'} (ε : ℝ), Tendsto Neg.neg l l' →
        β' = -termCongr U β → Tendsto (fun t => c' (ε * t)) l' (𝓝 β') →
        Tendsto (fun t => c (ε * t)) l (𝓝 β) := by
  refine ⟨-((termCongr U.symm).compLeftContinuousBounded ℝ c').compContinuous
    ⟨Neg.neg, continuous_neg⟩, fun t => ?_, fun {l l' β β'} ε hl hβ hc => ?_⟩
  · show c' t = -termCongr U (-termCongr U.symm (c' (- -t)))
    rw [neg_neg, map_neg, neg_neg, termCongr_termCongr_symm]
  · have h6 : β = -termCongr U.symm β' := by
      rw [hβ, map_neg, neg_neg]
      exact (termCongr_termCongr_symm U.symm β).symm
    rw [h6]
    refine (((termCongr U.symm).continuous.neg.tendsto _).comp (hc.comp hl)).congr fun t => ?_
    exact congrArg (fun t => -termCongr U.symm (c' t)) (mul_neg ε t)

/-- Isometries carry operators of order one with a term of order zero to their opposites. -/
private theorem carriesTerm_neg_termCongr_iff {A : End ℝ S} {A' : End ℝ S'} {K : S ≃ₗᵢ[ℝ] S}
    {K' : S' ≃ₗᵢ[ℝ] S'} (hA : ∀ v, A' (U v) = -U (A v)) (hK : ∀ v, K' (U v) = U (K v))
    {B C : Completion S →L[ℝ] Completion S} :
    CarriesTerm A' K' (-termCongr U B) (-termCongr U C) ↔ CarriesTerm A K B C := by
  have h1 (C : Completion S →L[ℝ] Completion S) (v : S) :
      (-termCongr U C) (U v) + (A' (U v) : Completion S') = -completionCongr U (C v + A v) := by
    rw [neg_apply, ← completionCongr_coe, termCongr_apply, hA, Completion.coe_neg,
      ← completionCongr_coe U (A v), map_add, neg_add]
  have h2 (x : Completion S) : completionCongr K' (completionCongr U x) =
      completionCongr U (completionCongr K x) := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v => simp only [completionCongr_coe, hK]
  refine U.surjective.forall.trans (forall_congr' fun v => ?_)
  rw [hK, h1, h1, map_neg, neg_inj, h2, (completionCongr U).injective.eq_iff]

end Terms

private theorem slicePairI_reverse (p : SlicePair) :
    slicePairI (slicePairReverse p) = slicePairReverse (slicePairI p) :=
  WithLp.ofLp_injective 2 (Prod.ext (map_neg (formI ℝ) p.fst) rfl)

private theorem turnTriple_reverse (z : ℂ) (p : SlicePair) :
    turnTriple z (slicePairReverse p) = slicePairReverse (turnTriple z p) :=
  WithLp.ofLp_injective 2 (Prod.ext rfl rfl)

variable {D : SliceDatum}

/-- The normal form for another slice, if its cylinder is read backwards. -/
private theorem isPointLine_reversedSigns {N : SliceDatum}
    {A : D.spinc.pairs.jets ≃L[ℝ] N.spinc.pairs.jets}
    {B : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ] Lp PairSpace 2 N.metric.cylinder.volume}
    {f : N.PointLabel → D.PointLabel} {θ : N.turns → D.turns} {d : N.PointLabel → ZMod 2}
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) (hε : (-1 : ℝ) * -1 = 1)
    (hc : ∀ s t : D.PointLabel, IsOperatorClass (D.lines (-1) hε s.term t.term))
    (hl : ∀ s t : N.PointLabel, N.lines (-1) hε s.term t.term ⊆
      carriedClass A B (D.lines (-1) hε (f t).term (f s).term))
    (hm : ∀ (c : ℝ) (r s t : N.PointLabel), Multiplies atTop (N.cuts (-1) hε c)
      ((-1) ^ ((d t + d s) * (d s + d r)).val)
      (carriedClass A B (D.lines (-1) hε (f t).term (f r).term)) ((ρ (f t) (f r)).carried A B)
      (carriedClass A B (D.lines (-1) hε (f s).term (f r).term)) ((ρ (f s) (f r)).carried A B)
      (carriedClass A B (D.lines (-1) hε (f t).term (f s).term)) ((ρ (f t) (f s)).carried A B))
    (hf : ∀ g s, f (g • s) = θ g • f s) (hd : ∀ (g : N.turns) s, d (g • s) = d s)
    (hA : ∀ g K, A (D.jetTurns (θ g) K) = N.jetTurns g (A K))
    (hB : ∀ g K, B (D.lpTurns (θ g) K) = N.lpTurns g (B K))
    (hC : ∀ β : N.ComplexTerm, (∃ β', f (.inr β) = .inr β') ∧ d (.inr β) = 0)
    (hI : ∀ K, A (D.jetsI K) = N.jetsI (A K)) (hI' : ∀ K, B (D.lpI K) = N.lpI (B K)) :
    N.IsPointLine (reversedSigns f A B d ρ) := by
  refine hρ.reversed hc hl (fun r s t => .of_forall fun c => hm c r s t) hf hA hB hd ?_ ?_ ?_
  · rintro _ ⟨β, rfl⟩
    obtain ⟨⟨β', h1⟩, -⟩ := hC β
    exact ⟨β', h1.symm⟩
  · rintro _ ⟨β, rfl⟩
    exact (hC β).2
  · rintro _ ⟨β, rfl⟩ _ ⟨β', rfl⟩
    obtain ⟨⟨γ, h1⟩, -⟩ := hC β
    obtain ⟨⟨γ', h2⟩, -⟩ := hC β'
    have h3 : A.toContinuousLinearMap ∘L D.jetsI ∘L A.symm.toContinuousLinearMap = N.jetsI :=
      ContinuousLinearMap.ext fun K => (hI _).trans (congrArg N.jetsI (A.apply_symm_apply K))
    have h4 : B.toContinuousLinearMap ∘L D.lpI ∘L B.symm.toContinuousLinearMap = N.lpI :=
      ContinuousLinearMap.ext fun K => (hI' _).trans (congrArg N.lpI (B.apply_symm_apply K))
    have h5 := complexSigns_carried A B D.jetsI_comp_jetsI D.lpI_comp_lpI
      (𝒟 := N.lines (-1) hε β.1 β'.1) fun T hT => by
        have h5 := hl (.inr β) (.inr β') hT
        rw [h1, h2] at h5
        exact MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := D.metric.cylinderEnd (-1) hε)
          (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol)
          (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
          D.isIdentification_pairs (Y := fun _ => pairI) (Y' := fun _ => pairI)
          coeFn_jetValue_jetsI coeFn_lpI jetsI_comp_jetsI lpI_comp_lpI (line_comp_jetsI γ'.2.1)
          (line_comp_jetsI γ.2.1) h5
    rwa [h3, h4] at h5

variable {U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs}
  {a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets}
  {b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.opposite.metric.cylinder.volume} (h : D.IsReversal U a b)

include h

/-- **The cuts of the cylinder** are those of the cylinder which is read backwards. -/
theorem IsReversal.isCarried_cuts {ε ε' : ℝ} (hε : ε * ε = 1) (hε' : ε' * ε' = 1) (hεε : ε' = -ε)
    (c : ℝ) (r : Ioi (0 : ℝ)) :
    (D.cuts ε hε c r).IsCarried (D.opposite.cuts ε' hε' c r) a (b.trans (.neg ℝ)) (a.prodCongr a)
      ((b.trans (.neg ℝ)).prodCongr (b.trans (.neg ℝ))) := by
  subst hεε
  have h1 : IsCarriedAlong (F := D.spinc.pairs) (F₁ := D.opposite.spinc.pairs) a
      (b.trans (.neg ℝ)) (fun p : ℝ × D.Slice => (-p.1, p.2))
      (fun _ => (pairReverse : PairSpace →L[ℝ] PairSpace))
      fun _ => -(pairReverse : PairSpace →L[ℝ] PairSpace) := by
    refine ⟨fun Q hQ => ae_reverse hQ, fun K => ?_, fun f => ?_⟩
    · rw [h.jetValue_jets]
      exact h.coeFn_lp _
    · filter_upwards [h.coeFn_lp f, Lp.coeFn_neg (b f)] with p h1 h2
      exact h2.trans (congrArg Neg.neg h1)
  refine LongNeck.isCarried_pieces h1 h1 h1 (fun x => congrArg PropertyP.neckLeft ?_)
    (fun x => congrArg PropertyP.neckLeft ?_) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      fun x _ => ⟨Prod.ext ?_ rfl, rfl, rfl⟩
  · show (-ε * x.1 + 2 * c) / r - 1 = (ε * -x.1 + 2 * c) / r - 1
    rw [neg_mul_comm]
  · show - -ε * x.1 / r - 1 = -ε * -x.1 / r - 1
    rw [neg_mul_comm]
  · show -(x.1 + -ε * (2 * r - 2 * c)) = -x.1 + ε * (2 * r - 2 * c)
    ring

/-- **The operators over the cylinder** come from those over the cylinder which is read
backwards. -/
private theorem IsReversal.lines_subset {ε : ℝ} (hε : ε * ε = 1) {β₀ β₁ : D.ZeroTerm}
    {β₀' β₁' : D.opposite.ZeroTerm} (h₀ : β₀' = -termCongr U β₁) (h₁ : β₁' = -termCongr U β₀) :
    D.opposite.lines ε hε β₀' β₁' ⊆ carriedClass a (b.trans (.neg ℝ)) (D.lines ε hε β₀ β₁) := by
  rintro _ ⟨c', h2, h3, rfl⟩
  obtain ⟨c, hc, h4⟩ := exists_reversed_terms U c'
  refine ⟨c, h4 ε tendsto_neg_atBot_atTop h₁ h3, h4 ε tendsto_neg_atTop_atBot h₀ h2, ?_⟩
  exact ContinuousLinearMap.ext fun K => (b.trans (.neg ℝ)).symm_apply_eq.2 (h.line_apply hc K)

/-- Complex structures on smooth sections. -/
private theorem IsReversal.sections_apply (v : SmoothSection D.pairs) :
    D.opposite.isComplexField.sections (U v) = U (D.isComplexField.sections v) :=
  DFunLike.ext _ _ fun y => (congrArg slicePairI (h.section_apply v y)).trans
    ((slicePairI_reverse _).trans (h.section_apply (D.isComplexField.sections v) y).symm)

/-- Gauge transformations of smooth sections. -/
private theorem IsReversal.turnSection_apply (g : D.turns) (v : SmoothSection D.pairs) :
    D.opposite.turnSection g (U v) = U (D.turnSection g v) :=
  DFunLike.ext _ _ fun y => (congrArg (turnTriple (g.1 y)) (h.section_apply v y)).trans
    ((turnTriple_reverse _ _).trans (h.section_apply (D.turnSection g v) y).symm)

omit h in
variable (D) in
/-- The critical point read in the opposite frame. -/
private def backPoint (c : D.opposite.Point) : D.Point :=
  ⟨oppositePoint c.1, D.areOpposite.symm.isCriticalPoint D.opposite.isLocalFrameOn D.isLocalFrameOn
    c.2⟩

private theorem isComplexTerm_back (β : D.opposite.ComplexTerm) :
    D.IsComplexTerm (-termCongr U.symm β.1) ∧
      (D.line (.const ℝ (-termCongr U.symm β.1))).IsInvertible := by
  have h1 : β.1 = -termCongr U (-termCongr U.symm β.1) := by
    rw [map_neg, neg_neg, termCongr_termCongr_symm]
  constructor
  · have h2 : CarriesTerm D.opposite.isParallelSymbol_slicePairSymbol.operator
        D.opposite.isComplexField.sections β.1 β.1 := β.2.1
    rw [h1] at h2
    exact (carriesTerm_neg_termCongr_iff U h.operator_apply h.sections_apply).1 h2
  · have h3 : D.opposite.line (.const ℝ β.1) ∘L a.toContinuousLinearMap =
        (b.trans (.neg ℝ)).toContinuousLinearMap ∘L D.line (.const ℝ (-termCongr U.symm β.1)) :=
      ContinuousLinearMap.ext fun K => h.line_apply (c := .const ℝ _) (c' := .const ℝ _)
        (fun _ => h1) K
    rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := b.trans (.neg ℝ)), ← h3,
      ContinuousLinearMap.isInvertible_comp_equiv]
    exact β.2.2

/-- The limits over the cylinder which is read backwards. -/
private def label : D.opposite.PointLabel → D.PointLabel :=
  Sum.map D.backPoint fun β => ⟨-termCongr U.symm β.1, isComplexTerm_back h β⟩

private theorem term_label (s : D.opposite.PointLabel) :
    s.term = -termCongr U (label h s).term := by
  match s with
  | .inl c =>
    have h1 := h.isPointTerm (isPointTerm_pointTerm (D.backPoint c))
    have h2 : oppositePoint (D.backPoint c).1 = c.1 := oppositePoint_oppositePoint c.1
    rw [h2] at h1
    exact (isPointTerm_pointTerm c).eq h1
  | .inr β =>
    show β.1 = -termCongr U (-termCongr U.symm β.1)
    rw [map_neg, neg_neg, termCongr_termCongr_symm]

omit h in
/-- The action of a gauge transformation on a limit. -/
private abbrev turned {N : SliceDatum} (g : N.turns) (s : N.PointLabel) : N.PointLabel := g • s

private theorem label_turned (g : D.turns) (s : D.opposite.PointLabel) :
    label h (turned (N := D.opposite) g s) = g • label h s := by
  match s with
  | .inl c =>
    have h1 := D.areOpposite.symm.gauge D.opposite.isLocalFrameOn D.isLocalFrameOn
      (fun y => (g.1 y : ℂ)) c.1
    have h2 (x y : D.Point) (h : x.1 = y.1) : (.inl x : D.PointLabel) = .inl y :=
      congrArg Sum.inl (Subtype.ext h)
    exact h2 _ _ h1.symm
  | .inr β =>
    have h1 (x y : D.ComplexTerm) (h : -termCongr U x.1 = -termCongr U y.1) :
        (.inr x : D.PointLabel) = .inr y :=
      congrArg Sum.inr (Subtype.ext (termCongr_injective U (neg_injective h)))
    have h2 := carriesTerm_smul_point g (label h (.inr β))
    have h3 := carriesTerm_smul_point (D := D.opposite) g (.inr β)
    rw [← carriesTerm_neg_termCongr_iff U h.operator_apply (h.turnSection_apply g),
      ← term_label h] at h2
    exact h1 _ _ ((term_label h (turned (N := D.opposite) g (.inr β))).symm.trans (h3.eq h2))

section Cuts

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hD
omit h

/-- **The operators over the cylinder are glued** from operators over two cylinders. -/
private theorem isGlueing_lines_point (ε : ℝ) (hε : ε * ε = 1) (c : ℝ) (r s t : D.PointLabel) :
    IsGlueing atTop (D.cuts ε hε c) (D.lines ε hε r.term t.term) (D.lines ε hε r.term s.term)
      (D.lines ε hε s.term t.term) :=
  MetricBundle.isGlueing_lineOperators (Ψ := D.metric.cylinderEnd ε hε) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs (β := PointLabel.term)
    (isInvertible_line_point hD) c r s t

/-- Translations keep the signs of the operators over the cylinder. -/
private theorem areKept_lines {ε : ℝ} (hε : ε * ε = 1) (s t : D.PointLabel)
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hσ : Orients (D.lines ε hε s.term t.term) σ) :
    AreKept (MetricFrame.translations D.isIdentification_pairs PairSpace)
      (D.lines ε hε s.term t.term) σ := by
  rintro _ ⟨c, rfl⟩
  exact MetricBundle.keepsSigns_lineOperators (Ψ := D.metric.cylinderEnd ε hε) (F := D.pairs)
    (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs
    (isGlueing_lines_point hD ε hε 0 s s t).second hσ c

/-- Signs in normal form also multiply if the cylinder is read backwards. -/
private theorem multiplies_cuts_one {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) {ε : ℝ} (hε : ε * ε = 1) (h : ε = - -1) (c : ℝ) (r s t : D.PointLabel) :
    Multiplies atTop (D.cuts ε hε c)
      ((-1) ^ ((d ⟨r.term, isInvertible_line_point hD r⟩ + d ⟨s.term, isInvertible_line_point hD s⟩)
        * (d ⟨s.term, isInvertible_line_point hD s⟩ +
          d ⟨t.term, isInvertible_line_point hD t⟩)).val)
      (D.lines (-1) (by norm_num) r.term t.term) (ρ r t)
      (D.lines (-1) (by norm_num) s.term t.term) (ρ s t)
      (D.lines (-1) (by norm_num) r.term s.term) (ρ r s) := by
  subst h
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  have hG := isGlueing_lines_point hD (-1) h0 c r s t
  have hp (s t : D.PointLabel) : HasParity (D.lines (-1) h0 s.term t.term)
      (d ⟨s.term, isInvertible_line_point hD s⟩ + d ⟨t.term, isInvertible_line_point hD t⟩) := by
    rw [lines_of_neg (one_mul 1) h0 rfl, add_comm (d ⟨s.term, isInvertible_line_point hD s⟩)]
    exact hd.hasParity ⟨t.term, isInvertible_line_point hD t⟩ ⟨s.term, isInvertible_line_point hD s⟩
  obtain ⟨i, h1⟩ := (hρ.multiplies r s t).exists
  have k (s t : D.PointLabel) := areKept_lines hD h0 s t (hρ.orients s t)
  have h2 := h1.of_areMoved (isGlueing_lines_point hD (-1) h0 i r s t).isExhausting
    (MetricFrame.areMoved_linePieces _ _ h0 i c) (k r t) (k r s) (k s t)
  have h3 := (hG.multiplies_swap (hρ.orients r t) (hp r s) (hp s t) h2).of_areMoved
    hG.isExhausting.swap (MetricFrame.areMoved_linePieces_neg _ _ h0 hε c) (k r t) (k s t) (k r s)
  rwa [mul_one] at h3

include h in
/-- The signs of the cylinder which is read backwards multiply. -/
private theorem multiplies_opposite {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) (hε : (-1 : ℝ) * -1 = 1) (c : ℝ) (r s t : D.PointLabel) :
    Multiplies atTop (D.opposite.cuts (-1) hε c)
      ((-1) ^ ((d ⟨r.term, isInvertible_line_point hD r⟩ + d ⟨s.term, isInvertible_line_point hD s⟩)
        * (d ⟨s.term, isInvertible_line_point hD s⟩ +
          d ⟨t.term, isInvertible_line_point hD t⟩)).val)
      (carriedClass a (b.trans (.neg ℝ)) (D.lines (-1) hε r.term t.term))
      ((ρ r t).carried a (b.trans (.neg ℝ)))
      (carriedClass a (b.trans (.neg ℝ)) (D.lines (-1) hε s.term t.term))
      ((ρ s t).carried a (b.trans (.neg ℝ)))
      (carriedClass a (b.trans (.neg ℝ)) (D.lines (-1) hε r.term s.term))
      ((ρ r s).carried a (b.trans (.neg ℝ))) :=
  (multiplies_cuts_one hD hd hρ (one_mul 1) (neg_neg 1).symm c r s t).carried
    (.of_forall fun i => h.isCarried_cuts (one_mul 1) hε rfl c i)

include h in
/-- **The signs in normal form for the opposite orientation** come from those for the given one. -/
theorem IsReversal.exists_isPointLine {d : D.InvertibleTerm → ZMod 2} (hd : D.IsDegree d)
    {ρ : D.PointLabel → D.PointLabel →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsPointLine ρ) :
    ∃ ρ', D.opposite.IsPointLine ρ' ∧ ∀ x y : D.Point,
      IsMultiple ((-1) ^ (d ⟨PointLabel.term (.inl y), isInvertible_line_point hD _⟩ *
          (d ⟨PointLabel.term (.inl x), isInvertible_line_point hD _⟩ +
            d ⟨PointLabel.term (.inl y), isInvertible_line_point hD _⟩)).val)
        (D.opposite.lines (-1) (by norm_num) (D.opposite.pointTerm x.opposite.1)
          (D.opposite.pointTerm y.opposite.1))
        ((ρ (.inl y) (.inl x)).carried a (b.trans (.neg ℝ)))
        (ρ' (.inl x.opposite) (.inl y.opposite)) := by
  let d' (s : D.PointLabel) : ZMod 2 := d ⟨s.term, isInvertible_line_point hD s⟩
  have h0 (β : D.ComplexTerm) : d' (.inr β) = 0 := hd.eq_zero _ (line_comp_jetsI β.2.1)
  have h1 (g : D.turns) (s : D.PointLabel) : d' (g • s) = d' s :=
    match s with
    | .inl c => hd.apply_smul_point hD g c
    | .inr β => (h0 _).trans (h0 β).symm
  have h2 (x : D.Point) : label h (.inl x.opposite) = .inl x :=
    congrArg Sum.inl (Subtype.ext (oppositePoint_oppositePoint x.1))
  refine ⟨reversedSigns (label h) a (b.trans (.neg ℝ)) (fun s => d' (label h s)) ρ, ?_,
    fun x y p q S hS i => ?_⟩
  · exact isPointLine_reversedSigns hρ (by norm_num)
      (fun s t => (isGlueing_lines_point hD (-1) _ 0 s s t).second)
      (fun s t => h.lines_subset _ (term_label h s) (term_label h t))
      (fun c r s t => multiplies_opposite h hD hd hρ _ c _ _ _) (label_turned h)
      (fun g s => (congrArg d' (label_turned h g s)).trans (h1 g _)) h.jetTurns
      (fun g f => (congrArg Neg.neg (h.lpTurns g f)).trans (map_neg (D.opposite.lpTurns g) _).symm)
      (fun β => ⟨⟨_, rfl⟩, h0 _⟩) h.jetsI
      fun f => (congrArg Neg.neg (h.lpI f)).trans (map_neg D.opposite.lpI _).symm
  · show (-1) ^ (d' (label h (.inl y.opposite)) * (d' (label h (.inl x.opposite)) +
      d' (label h (.inl y.opposite)))).val *
        (ρ (label h (.inl y.opposite)) (label h (.inl x.opposite))).carried a (b.trans (.neg ℝ)) S =
          _
    rw [h2, h2]

end Cuts

end FurtherProofs.MonopoleKnot.SliceDatum
